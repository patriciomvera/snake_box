import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32123 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3211609) (lf 141841429446666) (lf 141841429446666)) (node (lf 128105521160357) (lf 7822347307946563190800) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 9372081013107238862932) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 135253084520516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837769598330101906) (lf 9298113859841822457880) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119861130461395) (lf 82472767504396) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672183) (lf 130855440597066) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047979033067543) (lf 963857187447529502) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622745) (lf 9371909845535072895004) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8560199055398266290190) (lf 1794139) (lf 1794139)) (lf 14093884494345342271550)) (node (node (lf 120958896808090) (lf 1144027563506122787) (lf 120958896808090) (lf 120958896808090)) (node (lf 1548473) (lf 9371909852132142661672) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 115459056353306) (lf 14967038159) (lf 14967038159)) (lf 3522847))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 7895909108658213191704) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 7231799291609604079624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538449985582) (lf 137452510462026) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 113811198713999) (lf 927820693310562320) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995749) (lf 9297870667660967264284) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206611) (lf 129751768203276) (lf 134705007206611) (lf 134705007206611)) (node (lf 1121531563521933528) (lf 135255768875116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1677910025) (lf 918828887084392492) (lf 1677910025) (lf 1677910025)) (node (lf 138001260109979) (lf 9371729702649489375262) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356819) (lf 107762206408726) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 122608365592719) (lf 1135039055815114819) (lf 122608365592719) (lf 122608365592719)) (node (lf 13691846853) (lf 9371873826633658515502) (lf 13691846853) (lf 13691846853)) (node (lf 194620672196642) (lf 107763145932836) (lf 194620672196642) (lf 194620672196642)) (lf 3408175))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731410598) (lf 7600815246673852039192) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071978771065200782) (lf 7231871349203642138632) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507057856689) (lf 134156391448686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316511015053) (lf 954846689523687448) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633258007) (lf 7895990175650529263644) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856315822102) (lf 6051207674188580175886) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 13946306040904549089338)) (node (node (lf 50031738724379) (lf 837768491234181172) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9298239963929923944478) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 9076680872263355498518) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 11544101029) (lf 8855121781696298680336) (lf 11544101029) (lf 11544101029)) (node (lf 1044949476249731208) (lf 8855364996966898057270) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621361843598065704) (lf 137450094542886) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408193))) (node (node (node (lf 42334217674763) (lf 3187075) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686313) (lf 8855256894083166552088) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 111059801817096) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 8781560004074392862770) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161436819) (lf 954848888547205148) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 7896107269240841109532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 129751902421006) (lf 5973385289) (lf 5973385289)) (lf 139105067245805)) (node (node (lf 120409073868947) (lf 981886979388497978) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 7600959370658021179432) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 97866870046746) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 57727112241189) (lf 7822176171160722800656) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 8855392028460266979400) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449960523) (lf 1458226) (lf 7449960523) (lf 7449960523)) (lf 3260747)))) (node (node (node (node (lf 9799024774) (lf 3490139) (lf 9799024774) (lf 9799024774)) (node (lf 8560081976655523119240) (lf 7896161305839299887120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629963) (lf 76974940848136) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554371571884) (lf 1900648) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 43432789811215) (lf 684626310546522128) (lf 43432789811215) (lf 43432789811215)) (node (lf 102266796662930) (lf 9371909843336049639448) (lf 102266796662930) (lf 102266796662930)) (node (lf 119861130453138) (lf 84671790792716) (lf 119861130453138) (lf 119861130453138)) (node (lf 17114783927) (lf 127557442535506) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782161559) (lf 1144001175226966046) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 84672461881366) (lf 67626072694811) (lf 67626072694811)) (lf 140204578824415)) (node (node (lf 17044242358287) (lf 1080980466318344227) (lf 17044242358287) (lf 17044242358287)) (node (lf 565315) (lf 7600842279266732589100) (lf 565315) (lf 565315)) (node (lf 14966972575) (lf 134150754304026) (lf 14966972575) (lf 14966972575)) (lf 3260709))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763625100) (lf 6198817661073102192664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588720623630) (lf 9076473698983914684424) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114718415) (lf 134154512400466) (lf 17114718415) (lf 17114718415))) (node (node (lf 6420178585566483398790) (lf 1116971880478433296) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 7379454319987958022172) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 137448349712396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121530463204868280) (lf 137454926381166) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10330573028832560988168) (lf 1080958476085461027) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126003273486450842) (lf 7822239229252087496734) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003676356763) (lf 127553416003606) (lf 138003676356763) (lf 138003676356763)) (lf 3285391)) (node (node (lf 999903581552459918) (lf 1144050653250650147) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745221) (lf 9371900848231422787630) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023663) (lf 127554355527716) (lf 2023663) (lf 2023663)) (lf 3162419))) (node (node (node (lf 5033287691) (lf 3539313) (lf 5033287691) (lf 5033287691)) (node (lf 1450033) (lf 9371702677753190219800) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 111059801817096) (lf 5436465225) (lf 5436465225)) (node (lf 1085498367919390896) (lf 137455329034356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114908697043081) (lf 1080947480969109528) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 9150395794262824747036) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068499) (lf 7453160223793056235534) (lf 135804653068499) (lf 135804653068499)) (lf 140204578660539)) (node (node (lf 50031738707979) (lf 927841584031490102) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 7379481348182792060968) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 134150485868566) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 30239724216359) (lf 6420169578360718196752) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 8855392018564662329398) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016073) (lf 9002893904764476096550) (lf 16712016073) (lf 16712016073)) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 7600959361861928157208) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 130851011411976) (lf 14027399313) (lf 14027399313)) (node (lf 136355885252788) (lf 115461874925636) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 5704687645) (lf 1116978477548462108) (lf 5704687645) (lf 5704687645)) (node (lf 9076653869361651826838) (lf 7822338307344378200092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048106303450790821912) (lf 137448483930126) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 139105067180221)) (node (node (lf 8043618172539944263818) (lf 1144016568389754938) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 9298059825442386935848) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 115459056353306) (lf 8523604059) (lf 8523604059)) (lf 3424537)) (node (node (lf 57727112224777) (lf 7822194185559232315408) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593516682) (lf 7896161339924160348238) (lf 119860593516682) (lf 119860593516682)) (node (lf 68726792478765) (lf 129754318340146) (lf 68726792478765) (lf 68726792478765)) (lf 3391821)))) (node (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 9298239956233342550032) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 6124958618387998687240) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 2015350) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 711647910458277904) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074931) (lf 9372080980121890029592) (lf 4094074931) (lf 4094074931)) (node (lf 64327135158341) (lf 91268860657676) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 135254024044626) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 954855485616750627) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 7600815249972386922526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 7748326147769501958166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399822) (lf 1117010363385823267) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 7896161321232462676012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585318752055656528) (lf 91270471270436) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 7822131139562495524888) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491851) (lf 7231817306008113594376) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 130857453863016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842271574581174406) (lf 702645109250031640) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098981675319574692) (lf 9297915703657241051164) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364932) (lf 111060070252556) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727732002907)) (node (node (lf 118757524684936) (lf 837765192699297838) (lf 118757524684936) (lf 118757524684936)) (node (lf 8389107771) (lf 7822320294045380313118) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 135249997512726) (lf 138003407790235) (lf 138003407790235)) (lf 3350935)) (node (node (lf 417827) (lf 5829855753602429288464) (lf 417827) (lf 417827)) (node (lf 12101532535098593320968) (lf 9372026949020989390894) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 97867675353126) (lf 1908841) (lf 1908841)) (lf 3326259))) (node (node (node (lf 13624254603) (lf 3342709) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 7822203197156533583896) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 130851011411976) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 115460666966066) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936845489248256140) (lf 1143997876692082712) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015642841255) (lf 7896026204447548293148) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962176150) (lf 9076491716680959082510) (lf 999917878962176150) (lf 999917878962176150)) (lf 138555311210682)) (node (node (lf 120407194837147) (lf 1116992771199623222) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 9371729708147047514152) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 9002920917566147346454) (lf 14832853205) (lf 14832853205)) (lf 3522833)) (node (node (lf 100617059377319) (lf 7895909104260166680592) (lf 100617059377319) (lf 100617059377319)) (node (lf 99739700883462732043010058) (lf 9372080996614564446262) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803241) (lf 129753513033766) (lf 136905372803241) (lf 136905372803241)) (lf 3260741))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289668611578937106466) (lf 9298059816646293913624) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 12470404365078758056002) (lf 8560235080896750436360) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827109511223) (lf 134153572876356) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 151738242203676) (lf 783713199668355102) (lf 151738242203676) (lf 151738242203676)) (node (lf 3825655833) (lf 8855364982673246896156) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 111060204470286) (lf 14564384921) (lf 14564384921)) (lf 1139548161054572732)) (node (node (lf 1946378253) (lf 1080976068271767587) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 9298086847040151207976) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 134150754304026) (lf 6376054815) (lf 6376054815)) (lf 3277083)) (node (node (lf 101716168335525) (lf 7822239221555506102288) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 9298239990318203011150) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 137450899849266) (lf 62129722466349) (lf 62129722466349)) (lf 3162451)))) (node (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 6715317487938654404632) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 5682272789415183171592) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 129755928952906) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105864873598986) (lf 837748700024881168) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094074917) (lf 7600770212876601507868) (lf 4094074917) (lf 4094074917)) (node (lf 7852433477) (lf 1146892) (lf 7852433477) (lf 7852433477)) (node (lf 136905775554777) (lf 135255500439656) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7896026202252887867526) (lf 1116985074618228776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393243) (lf 9297915704756752678942) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 9076536757075279380502) (lf 121510733439131) (lf 121510733439131)) (lf 1148553160883421374)) (node (node (lf 105014032031887) (lf 1144034160575987779) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463857246274) (lf 7822320302841473335342) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1810649) (lf 129753378816036) (lf 1810649) (lf 1810649)) (lf 3326247))) (node (node (node (lf 900812294115631238) (lf 3285391) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131403519221903) (lf 9371657641756916432920) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065200842) (lf 7231862342004387381256) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507192107241) (lf 130857722298476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898505) (lf 837753098071392280) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638307680295) (lf 7895981168451274506268) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907539) (lf 130851279847436) (lf 65427317907539) (lf 65427317907539)) (lf 67627146502203)) (node (node (lf 1269787) (lf 1116988373153112110) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7896161313535881281566) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 107762206408726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 1315079681447600162) (lf 7379382255796850196496) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 128107668906181) (lf 9297996782744185028662) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 115459861659686) (lf 66527500509225) (lf 66527500509225)) (lf 3359035))) (node (node (node (lf 909811796654784651) (lf 3277175) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879702701) (lf 7379517368183718068248) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 97865662087176) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 134152364916786) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12013723795) (lf 810733699330375708) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7379535384781250838556) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 1163278) (lf 1777753) (lf 1777753)) (lf 14020088513050675347548)) (node (node (lf 120407194820755) (lf 918836583665786938) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341879) (lf 8855256902879259574312) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 90170288537626) (lf 14832804045) (lf 14832804045)) (lf 3293461)) (node (node (lf 819750800968704134) (lf 7822131135164449013776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416455883) (lf 7896134315027861192776) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 137450094542886) (lf 7449976939) (lf 7449976939)) (lf 3457353))) (node (node (node (lf 774704907479523466) (lf 3539325) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816619602099) (lf 9298086838244058185752) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 9076437672385918910476) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 9224480030123436720196) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 8855392004271011168284) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 130851414065166) (lf 16711885001) (lf 16711885001)) (lf 69827243729007)) (node (node (lf 121506572230797) (lf 1080977167783411747) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441185969646010416) (lf 9298113868637915480104) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 14967070935) (lf 97866870046746) (lf 14967070935) (lf 14967070935)) (lf 3490077)) (node (node (lf 101716168335497) (lf 7896107262643771342864) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 9371909876321398472788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845393964) (lf 127556503011396) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293523))))) (node (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 7896134284241535614992) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849541) (lf 9372081014206750490710) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554573168844) (lf 137452107808836) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 102266796671155) (lf 9371900836136794882072) (lf 102266796671155) (lf 102266796671155)) (node (lf 981902380739747986) (lf 7748308127873434304524) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130775) (lf 134153975529546) (lf 16712130775) (lf 16712130775))) (node (node (lf 1252047979033116695) (lf 1080950779504255006) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622837) (lf 9371927859933582409756) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 8560235084195285319694) (lf 52232909905947) (lf 52232909905947)) (lf 140204578889967)) (node (node (lf 990895282651873420) (lf 1144027563506122819) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548465) (lf 9298239969427482083368) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 127553684439066) (lf 17114587351) (lf 17114587351)) (lf 3178789))) (node (node (node (lf 1188972293469110281) (lf 3309923) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 846773498580074636) (lf 8855139800492854706200) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8707854109071898083468) (lf 82472499068936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 127557442535506) (lf 17114734831) (lf 17114734831))) (node (node (lf 96217938911371) (lf 954842291477438480) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460787) (lf 9371657643955939688476) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704470319301) (lf 130851279847436) (lf 134704470319301) (lf 134704470319301)) (node (lf 1121531563521933496) (lf 137454792163436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410071) (lf 927836086473351212) (lf 3825410071) (lf 3825410071)) (node (lf 855787295844221082) (lf 6863008537417445982238) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 1228822) (lf 122610245066907) (lf 122610245066907)) (lf 3227907)) (node (node (lf 855771350710796430) (lf 1144046255204073507) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14228717765) (lf 7896161322331974303790) (lf 14228717765) (lf 14228717765)) (node (lf 1958121) (lf 8560172045895129923620) (lf 1958121) (lf 1958121)) (lf 3457327))) (node (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 1071953480082833550) (lf 7895963151853741735960) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1071978770998050958) (lf 91268592222216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057660081) (lf 135255903092846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114908697059469) (lf 954846689523949592) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 8855220867485170778140) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 82472901722126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204713140443)) (node (node (lf 32437673615371) (lf 918833285130903604) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685058205) (lf 9372026940224896368670) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 111060741341206) (lf 6241869901) (lf 6241869901)) (lf 3244301)) (node (node (lf 12080971941) (lf 9297843639466133225488) (lf 12080971941) (lf 12080971941)) (node (lf 1044953874296242312) (lf 9298086854736732602422) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712081641) (lf 97867675353126) (lf 16712081641) (lf 16712081641)) (lf 3440961))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 9297978751853001097240) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 115457848393736) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 8560235103986494619698) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 945853788618670227) (lf 963856087936163868) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925158) (lf 8855337961075482624028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 130851414065166) (lf 5973385241) (lf 5973385241)) (lf 139105067245789)) (node (node (lf 6862900449933387776138) (lf 1080966172667043898) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 7822320299542938452008) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 107762474844186) (lf 16980353181) (lf 16980353181)) (lf 3293463)) (node (node (lf 26940786663433) (lf 7895963147455695224848) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 9150539933640156676168) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8255266891) (lf 111062620389426) (lf 8255266891) (lf 8255266891)) (lf 3293515)))) (node (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 8855391997673941401616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793849485) (lf 76974940848136) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399170220) (lf 1933420) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43433863553039) (lf 684626312694005776) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9298140881439586730008) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 90169349013516) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 129756465823826) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 774711499381112872) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 6420223629252828135454) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 6567734527049943171094) (lf 67626072629275) (lf 67626072629275)) (lf 140204578824383)) (node (node (lf 34636696870935) (lf 1117009263874179107) (lf 34636696870935) (lf 34636696870935)) (node (lf 614467) (lf 8043564137036567134252) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 135250265948186) (lf 17114587295) (lf 17114587295)) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3309929) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095822) (lf 6051225685288554807304) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140203773255855) (lf 135254024044626) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600770206283894702214) (lf 1116971880478695440) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 846777897163571364) (lf 7600815248872875294748) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 990910679573217476) (lf 97865930522636) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 135256305746036) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 1135001672419213347) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078618) (lf 8855256897381701435422) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407855819) (lf 129752439291926) (lf 138003407855819) (lf 138003407855819)) (lf 3293443)) (node (node (lf 999903581552427150) (lf 1144050653250650179) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958055) (lf 130852890460196) (lf 1958055) (lf 1958055)) (lf 3195187))) (node (node (node (lf 5033385995) (lf 3178869) (lf 5033385995) (lf 5033385995)) (node (lf 3288719405) (lf 7895981166252251250712) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 115457848393736) (lf 7583965263) (lf 7583965263)) (node (lf 1085498367650955440) (lf 137455463252086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114910844559501) (lf 1116976278524944408) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957911) (lf 6863008536317934354460) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 7748308128972945932302) (lf 122609976631447) (lf 122609976631447)) (lf 139654890217690)) (node (node (lf 10404368998033204142090) (lf 954863182198259747) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091037) (lf 7527055300772736909352) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 135249997512726) (lf 6241820701) (lf 6241820701)) (lf 3244303)) (node (node (lf 1324083581899038754) (lf 7379400270195359711248) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 50032947060747) (lf 9298113876334496874550) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712016041) (lf 111061815083046) (lf 16712016041) (lf 16712016041)) (lf 3178821))) (node (node (node (lf 9887797121270329483274) (lf 3342715) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 7822320290746845429784) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 134149546344456) (lf 16174948497) (lf 16174948497)) (node (lf 138554908508340) (lf 127556503011396) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 151736094523416) (lf 1134992876326379548) (lf 151736094523416) (lf 151736094523416)) (node (lf 9076653868811560468630) (lf 8043699236229295472668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 97866064740366) (lf 14564384981) (lf 14564384981)) (lf 139104664527037)) (node (node (lf 8043618171440365453450) (lf 1080973869248479299) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 7822347321140702724136) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 127553684439066) (lf 6376087583) (lf 6376087583)) (lf 3473689)) (node (node (lf 89464347826477860678582280) (lf 7822203192758487072784) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 8855392031758801862734) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 130853829984306) (lf 59930564993069) (lf 59930564993069)) (lf 3490125)))) (node (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 78074452492296) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 2048122) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448981879765196810) (lf 756683904920084496) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3557187621) (lf 6198817663272125448220) (lf 3557187621) (lf 3557187621)) (node (lf 5704933445) (lf 7748380185467472363532) (lf 5704933445) (lf 5704933445)) (node (lf 66528440393833) (lf 137453047332946) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6715326495144419672198) (lf 1080956277062172707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751533025091610) (lf 7822176178857304195102) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 104576584825608357357895706) (lf 8559982887014198624278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1148555360443678910)) (node (node (lf 10551960982613777367054) (lf 1144031961552699427) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953868503918762827842) (lf 9371909854331165917228) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1827037) (lf 107763145932836) (lf 1827037) (lf 1827037)) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002190) (lf 7895918115857467949080) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609439694991) (lf 84671522357256) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510795824) (lf 134155988795496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574514024582) (lf 711652308504789016) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675520925860) (lf 9371702679952213475356) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 115458116829196) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 68727732002875)) (node (node (lf 118759605084310) (lf 927837185984806947) (lf 118759605084310) (lf 118759605084310)) (node (lf 4094009373) (lf 7822347315643144585246) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 137449020801046) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3449251)) (node (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 107763280150566) (lf 66528037642313) (lf 66528037642313)) (lf 3359031))) (node (node (node (lf 10403045515) (lf 3162487) (lf 10403045515) (lf 10403045515)) (node (lf 3288670225) (lf 7895990173451506008088) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 134149546344456) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 127555295051826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 936845489248256136) (lf 711654507528044572) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642841239) (lf 8855256896282189807644) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068054) (lf 91268994875406) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139654822838458)) (node (node (lf 120407060603027) (lf 1144014369366392867) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341791) (lf 7379517376979811090472) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 9076707893861119770646) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 11745435815) (lf 8855139796094808195088) (lf 11745435815) (lf 11745435815)) (node (lf 99740291179273090748661770) (lf 8855337977568157040698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 130853024677926) (lf 132506789159081) (lf 132506789159081)) (lf 3293509))) (node (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378131176279400482) (lf 7822347312344609701912) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522263958689046594) (lf 78074720927756) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440148023) (lf 135253084520516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 783713201077731358) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9298086840443081441308) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 115458251046926) (lf 14564368585) (lf 14564368585)) (lf 1139548160517701820)) (node (node (lf 4093878285) (lf 1117004865827602499) (lf 4093878285) (lf 4093878285)) (node (lf 17114325151) (lf 9371873823335123632168) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 135250265948186) (lf 8523604047) (lf 8523604047)) (lf 3293467)) (node (node (lf 92919941079177) (lf 9297978747454954586128) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 9372081009808703979598) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1605700) (lf 68726792233005) (lf 68726792233005)) (lf 3195219)))) (node (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 7379400274593406222360) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 6051207670890045292552) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541573198) (lf 130855440597066) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 96216999387275) (lf 900799095143424016) (lf 96216999387275) (lf 96216999387275)) (node (lf 7852171301) (lf 7822131141761518780444) (lf 7852171301) (lf 7852171301)) (node (lf 119311307530437) (lf 111060070252556) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554745) (lf 137454523727976) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026205551489900678) (lf 783720897659125804) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911276699) (lf 6420241643651337650206) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003542139083) (lf 91269531746326) (lf 138003542139083) (lf 138003542139083)) (lf 3162371)) (node (node (lf 122606218076303) (lf 1117024657037197347) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 8855337970971087274030) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 135250937036836) (lf 1810641) (lf 1810641)) (lf 3424553))) (node (node (node (lf 900812294652502150) (lf 3309935) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015105872015) (lf 6420223625954293252120) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728590) (lf 90169080578056) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507192107217) (lf 134156257230956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389090457605750792) (lf 900803493190197272) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65425170161715) (lf 7379481341585722294300) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641470487) (lf 134149814779916) (lf 52232641470487) (lf 52232641470487)) (lf 13946306041455445885018)) (node (node (lf 50029859676187) (lf 1144009971319816227) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 8855392005370522796062) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 7748515298953851863062) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 99517413531813) (lf 7600743184681767469072) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502109321) (lf 9371783759039157452854) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098120) (lf 127554489745446) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391803))) (node (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 7600878297068635340824) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 8560090965708674318344) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 135251876560946) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14161207443) (lf 819740898585133084) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 7822257242551085383708) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 111060204470286) (lf 5973401685) (lf 5973401685)) (lf 14020088513050675347516)) (node (node (lf 102815008776331) (lf 927843783054745658) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 9297978760649094119464) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 7748371185964799000602) (lf 16980353237) (lf 16980353237)) (lf 3326229)) (node (node (lf 1384489) (lf 6420223621556246741008) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 8855365006862502707272) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 8781596026274342125606) (lf 8255283307) (lf 8255283307)) (lf 3490121))) (node (node (node (lf 918820095555379338) (lf 3359103) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 100617462112403) (lf 9371873814539030609944) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211795902611) (lf 82472767504396) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537855774774) (lf 115462277578826) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47832447049751) (lf 927828389891694622) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 9371900838335818137628) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 134149948997646) (lf 14564270233) (lf 14564270233)) (lf 14093884496544902529086)) (node (node (lf 121508719730843) (lf 1080977167783411779) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564861) (lf 9371900844932887904296) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 7748434236359582302234) (lf 14967070927) (lf 14967070927)) (lf 3359007)) (node (node (lf 97318121808009) (lf 8855337954478412857360) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 8855419056655101018196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 129755526299716) (lf 139104396091597) (lf 139104396091597)) (lf 3342675))))) (node (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 9150512881256066826256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 9372081028500401651824) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554573168812) (lf 1654858) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 25839664226315) (lf 3506559) (lf 25839664226315) (lf 25839664226315)) (node (lf 100067639189650) (lf 8855401009271242670104) (lf 100067639189650) (lf 100067639189650)) (node (lf 117661972979858) (lf 8559964867118130970636) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712130743) (lf 135253487173706) (lf 16712130743) (lf 16712130743))) (node (node (lf 118208171548823) (lf 1116979577060089886) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 9298239962830412316700) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 8707809036785230168078) (lf 67626072694859) (lf 67626072694859)) (lf 140204578889951)) (node (node (lf 120958896808076) (lf 963886874261880867) (lf 120958896808076) (lf 120958896808076)) (node (lf 1515697) (lf 9372026945722454507560) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 129752707727386) (lf 14967038111) (lf 14967038111)) (lf 3195173))) (node (node (node (lf 1188989886728896521) (lf 3342691) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1062946280693858444) (lf 9297861658262689251352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 7748308125674411048968) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 129756465823826) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124955783) (lf 1080943082922598416) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 6420223628153316507676) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 134149814779916) (lf 134704738771141) (lf 134704738771141)) (node (lf 1121531563521802424) (lf 134156391448686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972893719) (lf 954857684640227372) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 7379517371482252951582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356811) (lf 111060741341206) (lf 138003676356811) (lf 138003676356811)) (lf 3252619)) (node (node (lf 999886538786652302) (lf 1144046255204073539) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14228750533) (lf 8855392014166615818286) (lf 14228750533) (lf 14228750533)) (node (lf 2023657) (lf 111061680865316) (lf 2023657) (lf 2023657)) (lf 3506479))) (node (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731410574) (lf 8855193843688383250456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 107761266884616) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 137454926381166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 97316511015049) (lf 963853888912646168) (lf 97316511015049) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 9297942725255005323292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 7231799294908138962958) (lf 135804250415315) (lf 135804250415315)) (lf 140204713140411)) (node (node (lf 50029859659787) (lf 981883680853614644) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091061) (lf 9372080983420424912926) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 127553416003606) (lf 8389369947) (lf 8389369947)) (lf 3293453)) (node (node (lf 12081004709) (lf 5829873768000938803216) (lf 12081004709) (lf 12081004709)) (node (lf 1044953874766045320) (lf 9371873831031705026614) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175145161) (lf 107763280150566) (lf 16175145161) (lf 16175145161)) (lf 3506497))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9371765728147973521432) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 127552476479496) (lf 14027432081) (lf 14027432081)) (node (lf 138555110105300) (lf 8781695112063214223410) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 5704491033) (lf 981870486714081308) (lf 5704491033) (lf 5704491033)) (node (lf 9076653869361651925142) (lf 9298059818845317169180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 134149948997646) (lf 8120901705) (lf 8120901705)) (lf 139105067245757)) (node (node (lf 8043492070650799079562) (lf 1116994970222878778) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 7896107275837910876200) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1261594) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 57727112241161) (lf 8855193839290336739344) (lf 57727112241161) (lf 57727112241161)) (node (lf 113263389532298) (lf 9298113886230101524552) (lf 113263389532298) (lf 113263389532298)) (node (lf 1941613) (lf 115460666966066) (lf 1941613) (lf 1941613)) (lf 3342667)))) (node (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 9298113855443775946768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871693) (lf 8559919828922833928200) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1949806) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 702640711203520528) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 9298239960631389061144) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385299) (lf 91268860657676) (lf 5973385299) (lf 5973385299)) (node (lf 16577650871) (lf 130855977467986) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488007) (lf 810740296400142376) (lf 100615985488007) (lf 100615985488007)) (node (lf 67623924949019) (lf 6715371534432717832222) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357961290) (lf 7231817313704694988822) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140204578693311)) (node (node (lf 52228882915351) (lf 1144030862041055267) (lf 52228882915351) (lf 52228882915351)) (node (lf 680003) (lf 8855220876281263800364) (lf 680003) (lf 680003)) (node (lf 778333) (lf 137449289236506) (lf 778333) (lf 778333)) (lf 3326245))) (node (node (node (lf 92919001391241) (lf 3342697) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 7379409281792660979736) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967755) (lf 6125012661583527231496) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 137453047332946) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7600842263877932630150) (lf 1134986279256612880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925874) (lf 7822176177757792567324) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269854716114) (lf 7748434228663000907788) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979499) (lf 137455329034356) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 119309428007063) (lf 1135001672419401772) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124085) (lf 9297978755151535980574) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 130851950936086) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 303139) (lf 1144052852273938499) (lf 303139) (lf 303139)) (node (lf 12101532535098593321028) (lf 9371909855430677545006) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2023591) (lf 134151425392676) (lf 2023591) (lf 2023591)) (lf 3277107))) (node (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 7379481339386699038744) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 127552476479496) (lf 5436465169) (lf 5436465169)) (node (lf 1085497268139327664) (lf 107764085456946) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 792713258540826760) (lf 1116976278525206552) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669491) (lf 7379517370382741323804) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 84671925010446) (lf 135804116164759) (lf 135804116164759)) (lf 139654890217658)) (node (node (lf 10404369013426366930954) (lf 963870381587218467) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9298010295745849426076) (lf 7822203205952626606120) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 137449020801046) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 1324087979945549858) (lf 7600761199080276983824) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829040082955) (lf 9371900852629469298742) (lf 58829040082955) (lf 58829040082955)) (node (lf 15638012073) (lf 115459861659686) (lf 15638012073) (lf 15638012073)) (lf 3195205))) (node (node (node (lf 9887797121271134789642) (lf 3375485) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8855234388183685070992) (lf 7896107267041817853976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 135249057988616) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 129755526299716) (lf 2023543) (lf 2023543))) (node (node (lf 151738242007064) (lf 1144000075715338268) (lf 151738242007064) (lf 151738242007064)) (node (lf 1515577) (lf 7822347314543632957468) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 7453286324582622838798) (lf 14564384969) (lf 14564384969)) (lf 1139548161054703836)) (node (node (lf 8043618172539877081226) (lf 1117002666804314147) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 7896134297435675148328) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 129752707727386) (lf 6376054863) (lf 6376054863)) (lf 3490073)) (node (node (lf 89464347826477860678565896) (lf 8855220860888101011472) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710789) (lf 9298122896727891165262) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 134152364916786) (lf 68727060930637) (lf 68727060930637)) (lf 3359055)))) (node (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 6198808653873847435288) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 78074452492296) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 115462277578826) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593097067841052682) (lf 774698305241579536) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433491) (lf 97865930522636) (lf 7852433491) (lf 7852433491)) (node (lf 66528440393817) (lf 129757942218856) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7895918115861830975622) (lf 1080956277062393896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399648923) (lf 7895963155152276619294) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 90170020102166) (lf 121510733439179) (lf 121510733439179)) (lf 1148555360443547838)) (node (node (lf 87421577519247) (lf 1080983764853276739) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459208065542299714) (lf 7822239238048180518958) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827033) (lf 1343524) (lf 1827033) (lf 1827033)) (lf 3260711))) (node (node (node (lf 756688309946753158) (lf 3211631) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 91277957943850287122137102) (lf 8855148807692109463576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 8559982879317617229832) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488242360368) (lf 135255500439656) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1187857) (lf 774702703288090648) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 6420241642551826022428) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 127552744914956) (lf 1761367) (lf 1761367)) (lf 68727731871803)) (node (node (lf 972878684850667656) (lf 927837185984978990) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107757) (lf 9150512888952648220702) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 97866601611286) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3482023)) (node (node (lf 1315075283132653602) (lf 6420151563962208682000) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 128107132035269) (lf 9150539922645040398388) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1359910) (lf 66528037642281) (lf 66528037642281)) (lf 3424567))) (node (node (node (lf 13624270987) (lf 3211639) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 8855220865286147522584) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 135249057988616) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 129754318340146) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936845489248239752) (lf 774704902311346204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505322675) (lf 9297978754052024352796) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108007568621101206) (lf 97866064740366) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2072701)) (node (node (lf 120407060603019) (lf 1144014369366499382) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309039) (lf 7822239234749645635624) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 8560235088593331830806) (lf 16980353243) (lf 16980353243)) (lf 3195157)) (node (node (lf 12282306727) (lf 9297861653864642740240) (lf 12282306727) (lf 12282306727)) (node (lf 99740291233316286277107722) (lf 7896161328929044070458) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835670185) (lf 134151559610406) (lf 136904835670185) (lf 136904835670185)) (lf 3342661))) (node (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378133375302656034) (lf 7896134288639582126104) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1522266157712302146) (lf 6567680478356856487948) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69826975031351) (lf 137452107808836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 810734798842003486) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 7896161312436369653788) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 127552879132686) (lf 16711885013) (lf 16711885013)) (lf 1139544861982818492)) (node (node (lf 10478164998020038606860) (lf 1135019264605519907) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9371806279240076607646) (lf 7896161319033439420456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6375989279) (lf 137449289236506) (lf 6375989279) (lf 6375989279)) (lf 3326235)) (node (node (lf 128104447402149) (lf 7600959357463881646096) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458639373) (lf 8855401042256591503444) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408012) (lf 111063828348996) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227987)))) (node (node (node (node (lf 40133852274697) (lf 3195235) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884133) (lf 7600761203478323494936) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 6124994647185017716744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541573166) (lf 134153975529546) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 113809185431687) (lf 918813493921603600) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716973740197) (lf 7895918118056491204636) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 115458116829196) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641238745) (lf 130857722298476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7896026205551422750854) (lf 837764093187670060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 138001528610995) (lf 7822203200455068467230) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139035) (lf 91269531746326) (lf 138003542139035) (lf 138003542139035)) (lf 3187075)) (node (node (lf 105014031999119) (lf 1117024657037197379) (lf 105014031999119) (lf 105014031999119)) (node (lf 116561924391109) (lf 7822347324439237607470) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 137449960325156) (lf 1777873) (lf 1777873)) (lf 3522857))) (node (node (node (lf 900812294652559497) (lf 3375473) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131404458745999) (lf 6715371531134182948888) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656526) (lf 7748371176069194350600) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107185) (lf 135255768875116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090457605734408) (lf 918817891968114712) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 30239992635415) (lf 7600842270470639566876) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 135249326424076) (lf 65426781003799) (lf 65426781003799)) (lf 13946306041455445884986)) (node (node (lf 32437539397643) (lf 1144009971319988270) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107357) (lf 9298122870339612098590) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 8707745990788493377558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 98967590600869) (lf 7822104113566684741648) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595131529) (lf 9298059833138968330294) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098088) (lf 130853024677926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3350935))) (node (node (node (lf 15944059559947) (lf 3342711) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702673) (lf 7822239225953552613400) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 107761266884616) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 137450899849266) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013756563) (lf 837755297094647836) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 7600959364060951412764) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 115458251046926) (lf 5973401673) (lf 5973401673)) (lf 14020088513050138345532)) (node (node (lf 120407194820747) (lf 954865381221621818) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 91269800181786) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221707) (lf 9298086864632337252424) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 9002956955159259398182) (lf 7315742795) (lf 7315742795)) (lf 3162443))) (node (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816485367955) (lf 7896161310237346398232) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410819158163) (lf 6567716507153875517452) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114800375) (lf 127556905664586) (lf 17114800375) (lf 17114800375))) (node (node (lf 1252030385236410391) (lf 927828389891956766) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622839) (lf 8855401011470265925660) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 135249460641806) (lf 16711884953) (lf 16711884953)) (lf 14093884496544902398014)) (node (node (lf 103364630364300) (lf 1117005965339246659) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564857) (lf 8855401018067335692328) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 107762474844186) (lf 17114587355) (lf 17114587355)) (lf 3440927)) (node (node (lf 128104984289445) (lf 9298059812248247402512) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 9298239993616737894484) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 130855037943876) (lf 139104396091565) (lf 139104396091565)) (lf 3359063))))) (node (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9298086833846011674640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 5534653800828964536328) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957301805228) (lf 1720402) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 102266662445202) (lf 9298122867041077215256) (lf 102266662445202) (lf 102266662445202)) (node (lf 119860996235410) (lf 84671790792716) (lf 119860996235410) (lf 119860996235410)) (node (lf 17114783959) (lf 137452510462026) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879239) (lf 1134993975838007326) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622825) (lf 9372026939125384740892) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 8781596013080202592270) (lf 50033349713947) (lf 50033349713947)) (lf 140204578889919)) (node (node (lf 1302559) (lf 981901273039798307) (lf 1302559) (lf 1302559)) (node (lf 104466222612656) (lf 9372080988917983051816) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114587343) (lf 130852219371546) (lf 17114587343) (lf 17114587343)) (lf 3227941))) (node (node (node (lf 1188989886728962057) (lf 3178857) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1062952877965025420) (lf 9371648634557661675544) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556239) (lf 8559964864919107715080) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 130855977467986) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198828687) (lf 1080943082922860560) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025317) (lf 6715371533333206204444) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 135249326424076) (lf 134705007206597) (lf 134705007206597)) (node (lf 1121531562716496056) (lf 135255903092846) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972893705) (lf 981879282807103532) (lf 5972893705) (lf 5972893705)) (node (lf 1126004373065261210) (lf 7600878300367170224158) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 115458787917846) (lf 122610245001371) (lf 122610245001371)) (lf 3260675)) (node (node (lf 999903581552459926) (lf 1135043453861691459) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 9298113871936450363438) (lf 1646665) (lf 1646665)) (node (lf 1908903) (lf 115459727441956) (lf 1908903) (lf 1908903)) (lf 3522863))) (node (node (node (lf 1812062219) (lf 3506545) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176664227982) (lf 9297915701458217795608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 1114120) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367919587504) (lf 135256305746036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97316510998665) (lf 981868287690825752) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9371729701549977747484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 82472901722126) (lf 119311441748119) (lf 119311441748119)) (lf 139105067032763)) (node (node (lf 50031738740763) (lf 1116991671687995444) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 6715398561528040243240) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 130851950936086) (lf 6241869853) (lf 6241869853)) (lf 3326221)) (node (node (lf 1368103) (lf 6198808649475800924176) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7896161326730020814902) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 7748515307749944885286) (lf 16175145129) (lf 16175145129)) (lf 3522881))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 7379535382582227583000) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 129751499767816) (lf 16174948553) (lf 16174948553)) (node (lf 138555110105268) (lf 111063828348996) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 5704687641) (lf 1080949679992627228) (lf 5704687641) (lf 5704687641)) (node (lf 9076626847213796245654) (lf 9371846795140289593372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 135249460641806) (lf 5973286937) (lf 5973286937)) (lf 139105067180253)) (node (node (lf 8043618172539944263826) (lf 1135009369000796218) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 8855337967672552390696) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 111061009776666) (lf 6376087631) (lf 6376087631)) (lf 3375385)) (node (node (lf 26940786647049) (lf 9297915697060171284496) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860459298954) (lf 9298239987019668127816) (lf 119860459298954) (lf 119860459298954)) (node (lf 68726792478797) (lf 127555295051826) (lf 68726792478797) (lf 68726792478797)) (lf 3375437)))) (node (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 9371900831738748370960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323589) (lf 6051171642093026263048) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929839) (lf 1998964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 43433863536651) (lf 711647908310794256) (lf 43433863536651) (lf 43433863536651)) (node (lf 33538661834789) (lf 9372026936926361485336) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241820755) (lf 6567788564747913576460) (lf 6241820755) (lf 6241820755)) (node (lf 1144050661371592886) (lf 134154512400466) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118208171532423) (lf 900812289283219496) (lf 118208171532423) (lf 118208171532423)) (node (lf 11585104751533025091634) (lf 7379454321087469649950) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 104575551798932480008470554) (lf 84672461881366) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 140203773386943)) (node (node (lf 34636696870927) (lf 981902372551442467) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 7231871364596804927524) (lf 729169) (lf 729169)) (lf 3162407))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770711055) (lf 7600770210677578252312) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 84671522357256) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 129757942218856) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174410) (lf 1143993478645571600) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1098979476296319140) (lf 7895963154052764991516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070630109380) (lf 107761535320076) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827377979483) (lf 137455463252086) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101165338640520) (lf 1144008871808360492) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094124061) (lf 9371765731446508404766) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 134150485868566) (lf 138003407855771) (lf 138003407855771)) (lf 3326211)) (node (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 12101460473106039078920) (lf 9298239972726016966702) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135255904026790) (lf 135250937036836) (lf 135255904026790) (lf 135255904026790)) (lf 3309875))) (node (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 7583703087) (lf 7600842268271616311320) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 129751499767816) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 111062620389426) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 1134990677303123992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 7822239228152575868956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101266) (lf 84671925010446) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1144052860663316666)) (node (node (lf 10404369013426501148682) (lf 1116992771199516707) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564735) (lf 9297942731852075089960) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 8560199059796312801302) (lf 8389369885) (lf 8389369885)) (lf 3490065)) (node (node (lf 1324087980348203042) (lf 7822122127965194256400) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979607051) (lf 9372026953419035902006) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803273) (lf 127554489745446) (lf 136905372803273) (lf 136905372803273)) (lf 3227973))) (node (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 8855337958876459368472) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 137448081276936) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 130855037943876) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 151738242203672) (lf 774706001822973982) (lf 151738242203672) (lf 151738242203672)) (node (lf 3825655849) (lf 7896134290838605381660) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 107761669537806) (lf 16711885015) (lf 16711885015)) (lf 1139548161054703804)) (node (node (lf 1286173) (lf 1117002666804314179) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 8855364989270316662824) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 130852219371546) (lf 8523604055) (lf 8523604055)) (lf 3244315)) (node (node (lf 97318121824421) (lf 9297942718657935556624) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 9371909873022863589454) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 135251876560946) (lf 68727060930605) (lf 68727060930605)) (lf 3539279)))) (node (node (node (node (lf 747680011046158471) (lf 3514795) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304007577765) (lf 6420169582758764707864) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 8559928836122088685576) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 127556905664586) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961593105863934074890) (lf 783705503086960656) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7852171315) (lf 6715326497336932417564) (lf 7852171315) (lf 7852171315)) (node (lf 5973385285) (lf 107761535320076) (lf 5973385285) (lf 5973385285)) (node (lf 136905775554793) (lf 130857453863016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026205551489900690) (lf 1116985074618007587) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 138001394393267) (lf 8855193846986918133790) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 90170020102166) (lf 138003542139091) (lf 138003542139091)) (lf 1148555359906676926)) (node (node (lf 105014032031895) (lf 1117012562409111619) (lf 105014032031895) (lf 105014032031895)) (node (lf 1459212463588810818) (lf 8855256906177794457646) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1827025) (lf 111061680865316) (lf 1827025) (lf 1827025)) (lf 3309863))) (node (node (node (lf 900803498022609030) (lf 3244399) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318524477583) (lf 9297870665461944008728) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 90169080578056) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312604388730732592) (lf 137454523727976) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9346855575561) (lf 810731500307120152) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 7822194192156302082076) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254355) (lf 129751768203276) (lf 65426915254355) (lf 65426915254355)) (lf 69827243630651)) (node (node (lf 118759605084296) (lf 1080959575597105187) (lf 118759605084296) (lf 118759605084296)) (node (lf 8389107741) (lf 9371873817837565493278) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 8560090973405255712790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795)) (node (node (lf 1315079681179164706) (lf 6715299469142098378768) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 114912455598217) (lf 8043618185729653817398) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 111061815083046) (lf 62129453998121) (lf 62129453998121)) (lf 3522871))) (node (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 9297942723055982067736) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 137448081276936) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 130853829984306) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10403111059) (lf 783712101566103580) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 9371765730346996776988) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 107761669537806) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727732084845)) (node (node (lf 120409073885339) (lf 900822184887869498) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 7896026211044618059816) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 9076843001849941131286) (lf 14832853149) (lf 14832853149)) (lf 3277077)) (node (node (lf 12282355879) (lf 9371648630159615164432) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 7822347338732888768584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621220008) (lf 135251071254566) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3424585))) (node (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378133375436873762) (lf 8855364980474223640600) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1522266157846519874) (lf 78074720927756) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923154006) (lf 8560235113882099269700) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47830836387863) (lf 837756396606275614) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 8043735265026314502172) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 129751902421006) (lf 14564368537) (lf 14564368537)) (lf 2089087)) (node (node (lf 103914386186381) (lf 981897974504865859) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 8855392010868080934952) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 7231925402294775332890) (lf 8523603999) (lf 8523603999)) (lf 3391773)) (node (node (lf 97318121824393) (lf 7822320286348798918672) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 9298122900026426048596) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749316948012) (lf 115461874925636) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277139)))) (node (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 7822122132363240767512) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 82472499068936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666798638) (lf 135253487173706) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96217938927759) (lf 927820693310300176) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025331) (lf 8855148809891132719132) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330785989) (lf 127552744914956) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641107641) (lf 134156257230956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253401) (lf 918828887084204067) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 9297942726354516951070) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245066955) (lf 97866601611286) (lf 122610245066955) (lf 122610245066955)) (lf 3195139)) (node (node (lf 122606218043535) (lf 1135039055815114787) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924391109) (lf 9298086850338686091310) (lf 116561924391109) (lf 116561924391109)) (node (lf 122060556402896) (lf 97867541135396) (lf 122060556402896) (lf 122060556402896)) (lf 3359023))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 855780697969049742) (lf 7379454317788934766616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125297806) (lf 9076536749378697986056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 137454792163436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 927825091357073432) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 7822203199355556839452) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822162) (lf 137448349712396) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 13946297033705294348346)) (node (node (lf 50029725442059) (lf 819754092724666420) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091067) (lf 9371909846634584522782) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 8781532967083465801750) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 98967590600869) (lf 7895891089861657165840) (lf 98967590600869) (lf 98967590600869)) (node (lf 1044953874766045380) (lf 7822347328837284118582) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621357445551554600) (lf 134151559610406) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375425))) (node (node (node (lf 42332338626571) (lf 3449251) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174686383) (lf 7896026202248525037592) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 8560172030501967134728) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 8707773027779420438578) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 918820090991370268) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 7822320292945868685340) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 127552879132686) (lf 5973401625) (lf 5973401625)) (lf 14020088509751603462204)) (node (node (lf 120409073901723) (lf 963872580610580538) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 7822257249148155150376) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 91269800181786) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 22542605918217) (lf 7600815242275805528080) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 7896161336625625464904) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255299691) (lf 107764085456946) (lf 8255299691) (lf 8255299691)) (lf 3244363))) (node (node (node (lf 918828892453707914) (lf 3408255) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 102816619585683) (lf 8855392002071987912728) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 7231799293808627335180) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672215) (lf 129755928952906) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047977422454807) (lf 954849988058570782) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622761) (lf 9298122869240100470812) (lf 12416622761) (lf 12416622761)) (node (lf 9150562459341049888920) (lf 137448483930126) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 14093884496544365527102)) (node (node (lf 120956816408716) (lf 1135020364117164099) (lf 120956816408716) (lf 120956816408716)) (node (lf 1564849) (lf 9298122875837170237480) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 111061009776666) (lf 14967070879) (lf 14967070879)) (lf 3490079)) (node (node (lf 101716168319113) (lf 7822338300747308433424) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 9372026969911710318676) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 134153572876356) (lf 132507057627309) (lf 132507057627309)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209a2d0c8230b41164640c8590901b204c2c84801902216423e2c80f0b211cbe406859089d3200427443798f8a0de2000c72f000114362b486af0a8a1432239c38d08e511de1c684769dc706c47714275836209d20e6c1af0399072e0d781ca971b177c5c64fbd88a63ef27aec1ad1eb9081617f82049e8b11847a24f538aae3d4a40ac34710291e6e42f879a96bb1b5436847c786f216445ae87c68f7f1efc1bc4fd386f21f243e34fd1832a02aa7e7c04d017e01f27e6c0d7032a3d9a7e5c0bf01553bc60d78ef09d6f178c2ed8e18971b176471f483780a62e32221c5a11d6e20da21ec2311b69091e22185970879090e121837f048d3f260258fc187da3b82767c5df1d9d1e7e43e879e9deb06c477a4b35802a3f02432c5df0df221923c1c1ad0f05281659a808714091c8e02387229f8f003c0044fc58d2619e27b6c52d07d1216641c8858837306b40dc48679072219a13bc1b104ed1e0e0dc85a11eda1e0a420c1ad108120262ec8eea8a1b143437e8809102e22127e1c857106d1f3675a87cc9d771be436048658d823aec4324edb83623b6a7bec1b11ef93efe0088fbe8f4b08cc3bf88170f493f0616b811c9f7f035c0ca811c9043208423b4f159df20732767c6f90c412e360088195016520d64318834904b20942d04b89971a18445c4481f903e3b3a3a5c1af1e291c8e0c4809900021c8c3a54fbd84aa16dc31b4fbb868606127dcc26301a13ede2f0861f07a61f8c41d4fb58afa1c627d9c583099d3ec6169828906ca044a1e1c46b04d6034a1e0c3c10b3a0f0a7d7c4610aa6167a7d6c46901a13eae12786329f53198c7d3c55b0de1197e181865f0d493e9613182269f47047408b800d060204da7d0c0e109111b7619b86dc9f3f162c1b985a50e31042608482fb1f253e762c9859708413e6e27685811f33116c2cf4f97802202a23a6c5910e9a064a7cac05107c53e4e27881329ef300347bc4f91880e014403d478181be3e2a3a7c8170e9d1de643b88170ef10e4e1c481ad07251ce639c87809f1f03840044f8d81ae3e2e02780088ed3217c3b447c38f860de23dbc7390f6d1ece43e87b28eef1ddc0ba476d902e1db27c4c24f0c6d3e1e02a8f85802600227c1c10902691d363bd880c8e6b1cd43a64f81907a1dee43e877a9eff1eac42ac86310a93df61868eda9dbf07cc0e14273835e09ca421c3bd074121061cc8f6f036d1d4639c87509037206c2d047d98b423b7c1e947d78e6a210a399c8450fb10ec642087330fae0ec2014c02900111e7639c879c9ef7080c0e04f7981b200227bbc0d700113dd61cd84b29ee7015c0044f7184ae115c31b486f90e221ba1c9c3930faa1e340dc4f6f8f161f4e40587d2840f06ec10347cb8b421f2c7b6c86110353dae19080dd05113da61c5804907a53d9e029816c8fef11dc393c0010fee20e43934f658642058a7b1c78f0e77218439d4f6181be3d7e02980089ebb0a6c0dc4f5b8b0e167a0adc36502b606a2102c261037608127acc04f00f93d5e1a181809eab164437e887b10193d4e1a1815303013d4619e8f4f86c20e1a7a6c08b011228aa7a5c259044d05a627984ac82cf05a400381669e73116c2bd8f431e72167c1ec8f4989e60e927a3c4670c993d161cd8559083d3d0e2a8855307493d065178087149d1f063e083789e7f12f452f4f3d8c62187a79dc0fb14b53ce622d843a9e673ccc1bc4f37809e01e25aec73910311dde2c8877710e2203a5a3cb5d06ba2d1a40ac56100ee060a39bc737102a164279ac59508751fae40b87ea9e671efc43dc87d10f53cc61ec85348ebf218c3af4f2f89f21a9a796c7f50edf215c3b74f2b863a0b441444f2984c20d040dd82229e4f0d0413083869e4b157c37a4f1186c20c8a0d1c36503451e4678887909e471f7c3fa48698ee6202c4344f2181323c7e3c98f1d90ae1d2a78dc56f0e011ee643e87b89e33215c43247fd90fa1ff278bc83d0fdb21f43f6482f90c220ba38ec71d105e17d278acef90395207640e85a08f331e543b0c8390ec11cc639887988e93218c3a447ad801a00e2394c7ad0e523c4e39380009e23218c3f947df90ae1f7a787c0431e1b0e64785c7cb0e3a1c6e38d80009ddb06bc776478d8e621e32784c407074911d61c684749e0f3b443f84f0580863b12763c0011d8e06e23a9c8610ea53c0e021817102993c0630c86131781073e0d781ce9dff003400447f990161fe2410c8210b413bf62d084751043208477dc8390fed3be62d0879110c6207277bc4050c053bd61c6847704ee3bce3fc880b0f5d073e11881ce9de307840e64edb8b423b6c13b4eef82e203c2390ceb50f5509ce13987ab0e421e440e64eed857e09da775c8210b413ba63d48ee790c21e0a772cee31db61682771c29504e93b861c585dd0e493b7e75b87de9dbb0a5c2d082751db7208476cc8390f591c8e42b87229daf02fc005804d01593b4e76983d68fc7202c3f1472587aa1f7c3928ed58e460002769cebb0fbd1f763ee8ed190c21f2a767c38b0b413af675e87908e5b1684411872b8e5a1cac0004ecd81b23b2e00880089d930004763c78310c21c6a762c17100d93b0e0268ec18016002275fc04d00113af6390871f8e3e000275dc7251d73207c2d04eb790ae207a75ac8630f213ace0d781ce84e306c41384eb1836209ca238c38d08e1) (ReplayFast.packedGroup 6 0x451e1a38180a28b01541f3514389de1a9a8a0c0db099a121289fc40507c944f61a486010de544ee27e8309026d44e613580d4823713f40994117822e001408d51378a560f9c0038486a26b10641d051338b3616642c98003000a004c26891310656155c2ae8486a263154c2ac8486865701fc03d826301a50ca631c860685630ca41bd832a855f0ac41c082aea25f0104395512d8fa6213a895c65b08ea44a63fc884ea24f3f8423a5125872e3dbe7b781b6a01f16fc80785f6a247101c421512187121cb27aac57706be3d5213fc27f1e21447e24888628f8f15dc1af87c6a22f445c1cc5033903a204c819511d953a03d45104a97952e03dc50c511b88f214d288cc0bf006d445e0d687ca9e2b06bc78a511583ca072a889c38b1df944463fc8474a21f0cc43e3510d962a2db404489e2a2170af47584fd180a63f42871c04721c544260c08080a20f141c23a4ecf80960f5a221c4431d9d44162488396a2073bac880ced91d6143fe1f5807ea1fb16dc0da50fb830e08ac05950f9835e3be40e74821897a208287bc00b1ec143d602b852d07cd43ce028840707c93ede1608fb68eef003c3bb5041866a1f1a3bbc1f300750cce19980690eed17e682085f8a1e307840e550ef83e60702876c29b036d435686a8274a1d71cc4416472587161c92874c2b505160a12873c1db20e1439676883968cef1a4c33b50e383120262870c39521bf3dbc0dc50dd8462072a085c10b034d436e43787c4a1b3141423b50a9871a42a286bc1af1d7101ae020806aa1ab3bcc23a50d3836a1e163c28eb50399434640985c0a19f3af40e64b8f878a0e825c4cb89171d4336028840d07c918ae3158718a1970bf435350c98006034406782670075431e2ae833d030543162a88538a187015400450c1868e089a85fc36f035100ce0198305026d42f631890410bed42ee06d8484a17314bc06f8486a16f1a4c2de50b5816602ac859c25d01a942c606c8286a15f0bdc17250ad8b0e10e2855c199047602ca854c4bd2005429e3a387e4a14b13c409b47c190de1f02851c4bd08e5412e1f6904aa143122c2808486a13f022c05d509d857e073284bd05106da425c37a509b8586073284cc4b50916121284bc5930e31425629780df0911424e2ad84b2a01f0844807509186461b4a847c383070a0ab2846c261044d422e1608276a11312641cc5087834e02ca842c30105ee06a40895083868209641c350818da61b342aa904ca0ff198c368507d8922196a83dc2bf1d6141e67a382690742118c326507785423ff283ac4f7026541ce1328648a0e30a2c0e1506f857e41b60e6903783b640da835c8590f2940de81b81c2a0d30ad40e650679a6a40ae25e902a9e673ccc37f50658fbe0f52831c2ff0419418615282849e8f3d1c13482650381417e100905d854e070a82dc4651f71416624c8f26a0af0fac1d250558d221992829c0e105113b2676481b4a0a31b44366836d1f69413e36986cb067e1bd2826c3450de90bae070828685cf0bac1be82e6a0970f5428084872093122c1cc504783ca0732822c5170a42167a821c6d10dea0dec38c5041905e206a81fc55b0da140f625183a4a077030403c50399e160e5281bc28b1d61207e1e987df103d1d163a2806c9e473c8c23a50358dee19ea819c6310b7d40c624a84729fc7141c7f1501585824052817c3bd074540b62458474a0570b0c08150298e8e1f52813c1df0369409634985baa0470b0c75943798efe0de2810c5011f9921f643e885aa03f0fac80847d987160fb43ec501d87460e84275901b8ab2167a80cc4ef0d49405e3fc8844a02b0a547585013868a3c92808c48b0749403e0ed81c0a01b141c805c49508e940261d58c32a00f1a4c32c500590fa1682801c12102021d8478950018e563ffe3d78eb09ffb0c5c1434ff386323fca7fdc6d30da21c2c37283869ff30a9c0f881c29fef0a5c7584ff588ca034a7f9c31f070d3fc62b1834b03093fbe32c88110f51105e20b83a49fdb0dac0d54feb89163fa614586689a2f12f468b4fe787da124c1cc4fe583d206d27f1c3d71e4621123e1c24f0f853f863fc878a9fbf0d2437a4ee985263ba27eec495052e3f6e2398ef31d613f66249886280d702dc76a874300d53ba67588ee903713f5e06c82d705113f5616b8f6a9f6f207442a86789f630cec1134f6d892211ca7a6c2a51db93d061c680009e4f0fb41cc4edd86420374143487d8ff211ca438c05301ae3b2a431c4731e0e0e62430c3f107a5217e3d887e490af0fb41ca484d81b20a22425c28b037121162838476907318cc418c7d7101920a60d88edc904f0e2c7db48179e9a3d02405c0571ed91f6e06c8fb08f930bfc793439987120e621cbc389072d0e561c48394836b06b40da41b7835a06da1e9c38b07a50f561c583d487a30e2c1e843d787160f5a3d3c7c90f4d1ef640b87da8eff205c3bf40018f7a00023d8c7bd0f611dd63de87748ecb1ef43b2475b8f7a1d6a3a3c7bd0e8d1d063de87408ee7202c3b9476390161d8a3acc80b0eb11d1640587448e7f202c39f47a3908a1e8a3ffc85f0ffd1ed642f87b4900b21c440247e990e21fa23ddc8710f75200e43e8802904720e4426477190721dc23abc8390ead206642b88308e87215c3a144e990c613a2409c86310511cf6431873c90232184425480f90c2)) (q (ReplayFast.packedGroup 6 0x49f6295915124f345541f4510b8fca0f52258c295221512be2588599095d17ae2ee83ed222d17a693e85eb07321f543e8878d104617a40dc45eb8bd6179c0dc92790cb549f60d683891dd6209488b88230f1a196c2f981b8a4f70f241e68726a4f3208c3c452778a0a178c77e51658a021f4c8b283e6a4eb102c2cf5129a2521962939c30d0a124352937c05124dd49c667485db19c149be2959151245a102c827526d8b2a14da935c3e507d20fac2808f06a4d31fec8d852678a0249961f583e6a20706c488151d98bb247627dbc1b11f6d40161c69004a0730e2481c47f783621fda772c1ad1dc940ce2ec90328667153419947d98bba1f62931c1b1241d227e0f9889ea33346641f25261835a1caa420c389108148c622c92528c6b093c31a51bf85f246fa8eec40523b944ce00a91328417115c918420984160e14104524d877247928f5c05123d5232602888c88dbb153c36e521581b24932120c367048104461b58110868f0d1c90a521389ea484a8dcc373237144e62359138a4bf0384242411b8612046a4c0c367130144f62af913ca4bb0eac1cb525b801200dc06b9259860a04ca92bc34924ab156c379525388b60e82928c4a3074514f606c82848a7714f42c9853aa49f125477e524d85b60a12925c5550de1492618082aca48f09a42e391faa48b087c0e046358c2a18d2921c1c902520b1c3d98766a4830ff41d0845b07c90906364857d0e2d07460e882408dbf153c36f523f8e2e16a438a45458a8a1b62418c45710623dc291ec5a90c9548ee77787530e3548e622083e0a46f204432d523580a20f9a919c43507d148c612b86329073095c22b8838a45f1be433d522d80a210341f3461d906a1872915c6f90dae26b22fcc5db0bf148a632492278b461932912c2f705d1488e2ab8180a443155c8a347278e4e11d290fc0dd062a0a1a73bc38d071239da90ec00b1ebd052e3b7814aa4370c0490cc4f7026d485e2d18718822304442c281a6a42b01dc8c7521386061984354521184c60352907c0470001483625284a70b3d482e20283e6a41306bc0004fe380963f8a769c5e100923b4a2f4c5e90cb5481e1a082aaa40b3ee422f846b0c59480e1f3845907d1480637086d0a3ff1bc419f82a105d547f62a98420a3f7189422e864aa3f3087c88d841922c7181c8b18608a3ef3c4c3ab8ed901e247d60a082749da70e2c2138ed2a3e71f4477d91e2a3e3124480351ef8cca0c0c33551ed850e0bdc14451eb880e0f8a8f4c7d50ff6124c8f183cb0731479e1ec83df233145b61b081c522da070a8aac459226212248aa8486a3cb126c1d151e3892611d28f0c5d91035477e18e82d520a5445e1c49116a3bb44fc2bd83e6a3b70b3414f8282a3b33ae479ecfc31e793bf61c68efc9ecb03747b251d7892643528eac2a5038542f62ec90bca3a712f47ec51d1897a3bd28e7c29304e9473634b8666a3970a9433545f98dae17e28e4c57706be0642394c72904ed028622f80a0a38f12642e0c3ab0d260e5c8d385c0a237087c0e240b18aa215e488d40af815e000c05851c58a1211da8e1c053032a3f3406b91c182c6155c0c24229806a00ec2348fb8844b08941c18228a37f0bdc0e144d7807600d427684690b3d134e26b859509a546f627684cea377021c1ad8192a373162c0d551b7801a04728dac0e1236a0a248d9c1a306ca06a426591b2a36b03841b5916b035246ce2bf8488a363142423a51af880e0e828d6c21d042e0e1a8d5c21504360e1a8d4c36d0b061a2c38c4fa9868a3ea28d3c7d3105545c621a83e4934713bc35049798e760092499c499072e03bc489c75b0fa923ee0d88de091e3117c2bd84409193103410f807c914b169c1e2489f801e227c18081c2913f00d47d6877691370dcc2c581a8912f003c01a4893816e45c445288c91225222605b888911360084449488f912e23ec478888e912f24cc44b8091113d24ce04388f1126524ee379866a8143097405080d0926f24ec4d189370c3225e24d1c6130c2224ca4c0c57d0d921c5249dc9811346185449d51a589f213d41d1462b86e218aa8d1c36d0e2946861b38714a33f15e42cf919d89da13ac1d1519b9f3616041d184eb0b3d46661d283e7074213cc2bd85511f3145de2bc9176a32f119406a51958b0a42fa478c08b011223c28c9c6d70cb546462828474a31f15840c2518d8aba06128c5c1c505fe07028c4c475230f44a4803518583fe070a8c1c3ab0729460627584d48eeb1dd43f2499f88ce192a4bac34522bd25c60f9892892571a4c4a7492983820d040e1491f925225c448f85ef12e924a649485f10bda24aa494c9290be6267a4d4c4ef0d511d063a087d48c57161c315494f929e264433a89a8a2ff003c0fc81d8a2fb0484013403389f600ca8bdc263070d45e62958488a2ef13b47d743d7884e0f5a8bac18502cd45ce2a9841e9193006c4645171912616d4454516f867a055c0c0516d85f245a28b5c36b022216140d5516984c20cec1c346c18a161b028b3c499072d3c1e7838398a2cb0fac1cc4f079e0e11d28b1c3450bf63ea41d2516184be192a8afc6090c0a4576231864aa2b7119c32251598b0a06928abc00d1f19455627591538b02167a8a8c52b07cd453e1b2857f02be069a8a6c38b1da5452e1528282a19f06bc15e90cea293013405f8fcf00f6) (ReplayFast.packedGroup 6 0x220c3d18232a01f17648074fe98d223fa29edc761020521667758859245d4f662ac855d06554d9e248936692274f64489925c9de712f4779908aa79b124c9e653d982424b9c87380eea01f18c480751f39fce14148f953d78bb639129eac70103261ce444353d39a4a03646f153d19bde03746b953cf82420a2c077517d874e45f23a0c3ab03ca49743a0917ca79b0a5c95a53cb8a160f529e4c697038a495e33492570ccd4f1e33486670dc612aa8c9c29723254f160d88ef99df24eea9e1c6cb27830d9c38c53bf8abe108a9dec2a90389415636a9054a7770af488190e703994ee63358665276f0c0c8a15317835e4c5a9dac5dd1c414ece36a828b0cd54eae9d580d701b636029d5d3ab1a1d4ec614b8daca75f1ea44089006a75b141c02585dd07da1f3a6aac49324ba3d043ea4497835a078424b4d379a6e03846aa53ab81be349a9d4ce2301b634a23c3c38907ee084c3c353a7871206bc7864f0f87123c3a800c2bd20013cf619c82ac8f274d6c11885d91e7a1e4a394c2bd0e514e9619e817ca0730eac81c53a3852e440a96dc41325b54bd61f792f4a59b126414d81ad07124b329d0c4991ddd4e7e2f08824a73b0484077539b81be35fa9ccc04b1bc54e5e1d5917ca72b17847205393809638729c8d3831c314d3e2ee934ea71f167c82284a109014e360f49320a7170fac94f44979d7a43721d4c3a9092e0e5a9c4c53124594e1e1f5937ca70b0fbc1cc525ba4b600e23e7c7cf07314e0e2f08e38a70306b4890537f8bc216829bec53107cd110e2ef8442a53b0a6c94e406d842601b29bdccd9086a4ba2036c04300d94de66f0937781ba35929bac7fb1e1a4dce93391e280db0fdc0b8806d07314dc63cb81cca6df0e241fb80411e19209e2138826a6db0e247864fc98a0e3f229b5c14f01f609da9b4c771029d4ad67ec83990faa1d6c3d892b4a6cf12f4160887d90fa3f129b2c7f910b54d8e34984bd1f6d4d8625e9004a6bf001c3e987f926bb0e649338474a6b70af40e75359861a384a0a2c14508ed4a6e2cc859d083a4522731c04b253534de69b80db1cc54d5e0708e228ea30d940d345918ea21642764c1e11d914cd60d89334a6ab035c6b653539a5e036c71453519a42036c6fb534f8bb2386a0d1d2ab034646e4369413d8eb61ec4078813d04e94bd697a8eee9aab398c06c8d54a053126494e406da05201b29a6c0d91a4d4d2e2c481a6a693010c6b15347a61607843c78ee726414d1606c8d20a6871c0c369523b808606b414d923aa6834d0406c80dd1a114d0668f80d71ac14cfe0a9817e9e1f0fdc787533d8086000299dc2131eb94ce63a987a8a66f00d47d6803aa66b011c8fb533384ca1932998c50107cd1d260f5879d10911c86021872a896312c4390930a812b1d2404a532f9ad203746f2511989e613dc88c532d8f5e09d2976c00725da0fa2995c1df0f0b1e149905329841a06f2993c5d90e594c9624c829b0bd14c8e29883e8a6430a4c0db531f85264c7615e931b83be4c663c281b6a62f011c39653159aea176c6b640938126076c05a80389efb176c7be4b5d96ba196a989c1e1036d43f687e8dfaa61707849855311817e01e2987c1db21394c360ed930b857a0732984c28b036d4c1e08f80eea60b078487650fd8bb237f23c3c5a11d72206c3e988191dce43f41ca45f78f0e17da981c49305262102980c29701dd21ae3d8886a873f0eec1cf51f7800247dc3fd8474a5df02fc003923525de452297fc1e9251b49849464fe19fc243b297ec78d21d94bee2788130a5f302fc00292f88e4f141c0258726a5f3446492cd25900714bde2c9859b08714bd64898398a5e74b8401a52ed800a001c97652f18bb23892977c55700f53c9679286d0a5db02fc971857f01554bae70592e98bb23832973c121075649743a08026a5c7001400392e2a1fb43f42fb52e59a5a1764695413f827e03c2785cf0b24b945962d091651df94b8e05f8ed7015641961b781a68f9f41943e744718a0e4a243fd8470a5c304bc09984fb00714b7e27584aaa5bb01e403e856103014b6e20d859ea5b3012c66652d787d6445a3e5c5dd0f954b568968658a5a70994135807c9feb01e47fa807ea5a30c0c3544135860213c409a5125875607a489252bb86860d0495d838306860d040698078a59f13ac25952cda53a206a965c1db036d4b2636b86be8f0f20643c352c786d2414a962c0e1055d4b0e16d8f6a9de73bcc23950dfa1be0e627a9cf5300fd032620980c900f94b067bf8fc4a57f3ed436652bd8b3a135295dc07f08ca01e293ac40124e94ae68a3807ca56f1b1c19f86f0a2a70fa49019152a56b3ac4959c0f901dd4ac62c9859509654abe2cd859d09654ab638186caa55715fc0d252a985f604ca953c485254e1222899c00f22654a9e2a884b2a54b1d6c07752a38786175a880d1010f111c5e1b88716a5431554376529f82de01fa110c22104320e1a94cc0e125314a767738ed1102206dc1cb85b90cb14a0e1f59282a537141c1ea529985b20a1294bc3890bba1f2c7f35295860e1aa2949c2d70a794a461c481ad00961cb2947c0e10509444e2d088250fa6444c1cc83cb1e814a363c581b6a51715442ac83e6a513012c0005287856a14f2835c2c3039a41ac7e25285852a41ea941c50124694a06028842d08020f9293fc4c70909))) (q (q (ReplayFast.packedGroup 6 0x6c48388389066641b42d08efd05161f4c1cc844f0b5a372c6c884bb07de446c64844bb9b964a5c6e8444f8362207475a93bb0e5a0f2c6d24333892606c41c4829320d904962498293256a185c3ac87d30ff203bc078839708e6049422784bb01f20ccc7745071a0e2185c9bc50718a7e03cc003846d04de41c48f8849301c64d7c29883e707d64f3495a8fd9051612f47088797000e0e3c2d485ad253a1d8437092eaa53b36b46ea930d038547c60d893dca0e309bc29f80f3000e11b4249829301c64e1c95a4fc985164b2a489ce051f92382a2fac6310bea16ea30bc4930c2e16ac23680f30c2e16b426992b3071e384425e907111f626146ca85a7095e38248ea891303e6311a838c6170b5a384425e900525d2185c2d384730fe220449598e0d1c12365494e89131c1e311c8f881f320e14ace24986170b56185c2d681ad0712384425e84730fe23bec2d38eeb25d247a4706929d871212f423987f10ea614fc003846d071e4fd47058e0521ca1b8464c876105163bba8f4ce09253a383a30bc6171b693dfe335866505161a447588f7f0cf1185e2498616a1cb433420686e10c06182413291fa90c707846ca47a38f2e216c70694051d651c9e8f48e108c2f1c9c0258e050c2e4d7c3cb885b0f46384425e82c30cf211cc0e687f10b7243923d1c1af0c2e1e8c3938043008e04e42d48cd919324ba4705922d081a140423a87f11da249749778c468c2f1c9c0258e050e4e011c0d7800723d21e8c959879710b6384466c84bd058619ec81188630c2e0fac8b88e0ca567001c1c487d30ff20e641f592b28e4f0e240d780010ff64e9c1f580070e4e11d428083e71c094ace0d7872708e611d425e850107ce3a121e6c493079e0f34783453f8a7e384a836c81b200a440c3a992b2930f0af4836453f8a7e261ca1ccd6501ae348aa1bc1c3038a07c48d5529f98c2244c73e46b79c0a179e0228c988a7f179c29f8de08bcf14fc24988fb0bce384416084bd26c21adc2394ef9858238422f3c53f285623ec1c480610b52179c77c51e98b4a3822030c2bd0926001c1c482931dd24ad4758821107d61ebc3d887590e564d7c8f480f100c24a7c65847178b061c5a35bc7f30ff621543d8867b0d6e422a8fbc2690c9104f62498389052650dc09e91f6a86f1f543fd800726b91fde02585070fed261e4c38e1285230af4148533d87124cf2a1ac43527fd3be677c8d94a8671a5c33252c98bb64b229d9ced910ce09d49d986bea3a30b048e8542f8bb6382a4c3c50923c63bec29f88fb0712261ca175431892638149d68e0a930f14fc28491e31df623ec1c489870a7e001c9ff84351bc2500c66c542f97aa3baaa16c28b2859261e4c78eea8a7f14fc9bb46b3884a4ffa29fc49301ba11b429f853b0d66478c3f88ed107322f5477e849308da0e3c0d689871b2a381425793ad07de0a94705942da23632625eace130bc6381229fc53f17aa06bca15c5ad1b692f565ea898f09263bf42848e12931f384c2f3c5df1c1914fe5ea80d908da134c29f8e131a4638447068509097a1be44c789930afa1c4229fc46d01b2134c5ea83c709260374003838927fe4f74a158d23097a3f6423983eb0fe23bec1f38ed10af614dc1cb853f251615542ab844f0bcd2f562d58bd526eb06bc6da4bd5800e4ffc21a849307124dd466c46b38a12141c74346ad8a123a1a2f3c98517ee2bd477581710bce0fec3f588770dba1ab43598bf913022f52a15cea70bbe3abaa14c79721b9509e3708602a84b12f48354145828a1caa35dc6f90d75508e24983890ff61f5441291e307920e62a10c2a523aa07140ff91ab063a0b548a5541f87d61822a0ec59b22913b3e2838ecea7eb17849fa541b808a321a7a9d22d081a087c7a9911aa833099c06954178a0a478a9bac04700024dd2a0ac6e124021b348af941386fe3ed2a08c5e11a59503e152911aa81b17846f5540b8bc634ca9fbc6e10ec14726333918527ed40de24c90068e434ebc7fb437987121c821a9d11b248a09ce14581db04e50a460d88389206e3c4a091c5e11c4d023615e81b1097a11cc3f987fb0ebe3ad442a87b1000240ac0809023039a19ec83d908b06a6048c046824d23920a441bc54099a62035c6b94145897a0512a03c3730e3105163b187f90289501630b867aa0ab141c2f08efc8ec319ac333928b20a9040e25e82c103623c4c3fb87611db2040c0a3908a9d77177c75d4fdb858212f47ed48598bbe2162a01c49303620e24003804724c64dd2998d33123c53cb67968f02a8030f643048603042e47ea9e1c6e1278648029ffc49324d54ff6370866aa7f70afc0e74ebd9d7a073a9fcc04118f54fde27a86a6a6ab4d5469553f58a0e208281bced9206e433a9f9c12102014fc60fa81c09b7b37042ef8dbca7df177c62b478f8ea61e3a9f6ce2d0bbe389a9f5c189029d4fa671085df1c353c8e75b8e3e9cc7141c7918e628e5306c439453e7861a38fa9b5c76f1db24daa9f2c007043e4914018807ca7c7076c92253e18ffa13029efc7d324b9415627a84aa8bef17dc0da45f5a0aa17d29eec4930f4544068809320828b05148155369808e06249ed8f12a2cb011c0c493691e253b6e25e82c103623bac76d87611df640ac0a384768f47001c1c49164831b12f481590230586471433d818b031206340e686ff049a) (ReplayFast.packedGroup 6 0xd143785477874212baa1fd43f28eb069c0d48011023151ce33282aca15f09e48575147801a044a402c55d228d1ab64028d7f0d5a39ea402c8051d26142c6c048058a0e14146c645138f8a2014289547180a20022a37c465083d0556131822282a705540a98008a8db0d84174407388ca01cc2b08420a6e344bc9b850c184c24302a35c16702d6014c8b5546986864632a33c3432859519625084869f070bec7c1419186b606427a7c2f71e9d518e1c6872aa8c3001c001828928bf0764a2ec36321054e5e37092010d9a15f42a885349ec7411c0f28f63272d471e0f291c6a79f03848018f13056a1d5c9e78284a7d7011c9f551f5a3ea11d2a2dc5ad09a5516600a8112a8af038424492cf28a5515616881d8a8a70384243537fa5164dfaa28d44f23ce43141d2544f8aa60f6429c544d853a0b34947544b854a06faa24c0e12282133416d9215288f46dca21d21b022d254e16480d9002a510c29e494f929e19bc3398952a88b169c8af4b3581b22cd2912d053244a0baa936c17101d537762a8926d095937266ee8dc7092a37226eec49909263772a21c2cb28830c04089543f81ba03640d3543da44e18b20b1c0dd02c650ee1b58288a697166426a47bb8f760c3a196c0a9269602b2179c32d05e550c600981d8910f11ac32541838ac6060a3dbc7b7110d50b62ae818085e70bcc3df5423802a0b5c0ec5405870606023d3c7a7110d2406462894d01ea2402a01c00528030a9414293f5a2da0a1a9eec00510af215c24253cd89f21a829ddc66b0cca13e418186a6a75b01ec22f809d06554e7e0b78162a71718e49c3c6070c063e9e1a48fa6a707128c2425279a4f20f9a9bfc4eb22a54df62a884eb26f715e42cf485790ae0e8a9b5c04507de0f529afd2031eb60fa296cd17708063e6c1f44857874a45dc24347cb8f96215a7b7cf6f072941f66fe82311b653af60d780411d79073e1188dea811b0e249af907d039e040c2d4808d1c21073e01f935f07124b6415e8061035e383400481cf19b2002c62381e50756411c81987971c161cfc3e98353004a0e5402f8c98839f383415e81af039e010475a8c99103a0d4c9755367892621aa9afd2d9268e36529aec6d7246d4c8e0ed81bea61b02940b652ef886a49aa96cc1031c12244c046c389092602326aac1af1aa94b2e1c5939ea56b0e2c9bf528987164a2244fc385113d3d060d78f40a56717749c1529f80924b6231ac44b0c694a7602b937ca4cb015c99151e9817e002c01c504b8bba412a82ac04119c9244e2d28e108fef011c66f444f807e4992139c1c504e607020d8c2610692089a0a4c33b0645040e0818149071241548f487f706160c3470481b11c22384c25e82c126ce21144898e0f0fe61b8422751f18dc21b2a8f4c1031c091fde283804b03621fdc76a936b1e25051682387cd24b9040e1c48145008e040c8f4414599b205140308f86a3d34154708511382e243963ab80eca1a7011c66c50558b5a05166da90550712051470850c383c2434a82acdb520aa0e246ca85a920fa010c64c835325d64f1283ecfdd21ce433a838c5d919c141b60238cd2a0ab36d40a49001a68e38221a9c2bd06a53b6e23390728f47002c86141498b4e1e8a0a2c4bd0362051408187af211640040a4875f0fe611da3d1c5a50712168c7088db5058212f40d881450f463b6a81ac03f10d54006815814302053f760d890009ea7080c0e14ef38daa44aa435c7fb0faa4d7235fc86b0d7d04f6370860880c304f403094389dd3001c7a9413d827a01846d7cde10a7f0364691413d827a14fc24981b11c0a41543b0c5ab1c1904f629f8493027a4eb470246178c06188c365413d827a36d429f84930362382c702850720aa508c8f18e0d0f621fc42d48ed11c220e6483d83ef285914fe0d8853f0c2e4f7433dc5ab25d1185e29f85ad0926384470585a71c124d7c42786170cf6383a30bc4930a7e169c9af87af0c2d19ee14b90368a7f14fc2498007071e4d7c3d7867b0ec211b46da8e0b057e41ec7fb828b27ee383a33dc7270cf61d8600393ff0362500c9bd93dc8cf716c4249853f26be213c3d7800727fe04f470586171c1e0a5c83e82750daa0c2ca0086d08c2f14fc249800708da0e3c37090e50ec2326414582751dde0c2c3a992010fe214048f1413d9b2a36bc2d88617052619ec0dc8211027a124c29f85ad1c0a141c8f190d528621fc418591e90b565052750c5ad1c3d36be30b8dab8b4e382230bc2930cf64c846da861703c21c9a33dc4930f161e243ac87f91db203c48fa91e28c2f04f414984930362001c15f907b1dd21ebc3d882110eb21f4ca118eef01e20e649c58cb0827b06c409e42918daa0a421e6c37f06450cce3fd87d509224d72148c2110c11018630b806126f104961c4911280c341c429f833300c2124c09282911b6a384425e82c11de63f74239830b0fe61fec42a87b10cf63ac437b828b079a17842ee8e0f0d9a16ac3708e9c879b36942d38edf253d0a46092849300c20ccc8388617071202347428daf079a0a42092c061052604943d78ef91d61018619981b120e216a42d684bb00c236ac14883cd1c0936ae6d585e11b4912ee6e985e11b95113e366885520690cce2278493036241c41c4833320da1684802828b0fa612f41cc8e851b5e0fb41f781c51d42087c65e444f8926)) (q (ReplayFast.packedGroup 6 0x3c3a770c13526dd3b5609a92b49d9304d47644787826a1e1a769c135241d3b1e09a8ec69d7304d47864d9b826a3c2a238c13508e1345609a9288986f04d494b4c13826a493a2fcc1350bf1266e09a927a8e5b04d43964993826a3b4a4c8c1351df9263609a91e0931704d48ec4989826a4532404c1351011261609a903292db04d48024443826a110a392c1350e49253609a90a8929704d485e4865826a219240fc135103d1f6609a87d8922304d4801471f826a1c7a38dc1350e35240609a8ed491ff04d47894825826a209247dc1351dd5206e09a881a919704d475c45a1826a168240ec1351039000609a80008e4704d439148c5826a3b82452c13522c901ae09a806a911300844de472b826a1caa1a4c13526d906b6130820c826b4dd409a846d11f606b41a4948510fa0a948a581c32526169c0e2916906ce16b4a2d88a5129e2222452c13508da23ec1a49485054a4a4c0d6914b10fa070c14281c522d2516c2d6836500c23b7c0978d21118a3802339c3051f2504c627b813086930d24a4243df8ab212b21a4c349026a23ec43e88a507be19cc460c4951c1d19ce47d81ad10fa252c4c58673001e07cc87785ad03b2420c1b8823b28c20dbc4c680091ef223fc33880dd119519ce4c588fb054206b443e8673002a169c460838703de24440ec825f131216d470448c191f6036400a81ad05121f6c1b2813709e22cd2339c8fb035a21f409788c11316252c09a846d0b5a240433984d313092406698812118a90f7e47d81ad038607cc43e88a5026a11b49498283025e0f7c2d684d3120122962d6896c869323ec43e834909ea16b4352487d83e20a740e14349835a23ec1a488a509d613dc2d6887d120338444a683731a46231609a84bd120122961a4813508da06b425685930b361564a3b88a5001e07cc2d681d9099e0dc4444c94d1c2121f600a80d902310d260d688fb0692223c1414349826a11b40d688fb05420e1c0f781c1210646ac13182650b5a508c0ec94310b4e41d4007888902d213cc2cd83c4835b23ec16b8d23290a06b447d82d9056a04d41a482a51dbe24cc245887d08e61fcc3af81010242311a43ec87d02690d2647d82d9026a0d2443ec4bd1c210d26a4288fb05a20b2415a81350692003c0f98e0f092a11cc3f9875f0202047c01a897122f643ba1a4c5a711f60b6416b82c9056a04d4236812f10fa0d24629487d826a125423987f30ebe04040908c55189a04d424a887c8693048446241ad91f60b6416b82c9056a04d40d686910692366c68a84bd0cf2216c3b187f9020211cc090848b092630dc6c983a3205e3cba1a4c8fb05b20b441648991054a264c0fa81ef0d4e0e1c27a866b069207124c9c8fb23aa264647d82d9059225b62d386a2929f4694353494d929e253249bc1d5050924ce152866892570fbc3e7489781c20d94a1d4893a1020a1a0d7d487026504d60d781351b69223e0e183dfa2d2071209ac5a71c0e04d4a42888f03de24ac131889711f6223c0f7892b04b216b4a11826504c60dfca4591ab135204d41ef801328062224a4885ab11f6224ca468937122e479c123489398a238c4651889319c50f7e44781ef11f624ac12c942304ca098c1bf948b235a26a409a85ab0b5a07641ef81c29113222460943df91f6523415290af21020f7c49b8e4318a238c44998e4087bf23ec0708009122e0f7c2bd824725ee3d8429c492b911e07bc0e049179f42514c275858109a922a62969278911324ac4548693189a337c4448c9e9153266c4b68917115216dc626494d9322253433889929827339c62a8889194d24ce34988a892573294672888918a5232e6738d73031234c2454c8cb1152006c48b46ef8dde1bd428b855b28a5247e26a92a6911f223c47d928f05d6522c1b08387067606fc44788fb03aa4a3a447d48b026a23ec070828b054a0a841c382d11e56414c18d836506c6516448f85990b3a165449584eb09da514c3bb83a30a72514494c80d3111e330c66f8c1319ae33941d58121126524ae48f85950b3a1664a4588fb05420e1c168905306c60d9418d836701c23cac15289a90b5a04d47d084850a7213cc3bb892b28a30f7c00480130b561102495c92b2533004c83cc055016524ae069888f19be339c4958ce4923f522c47d82a1070e0b44829836306ca0c6c0708f2b054a525c7d08485254e154448f800320f2165c9208538a0f3167c2bd9298923f23ec07082a5292e4a9ca4582a1070e3cac7d0924b090a1544168905306c60c6c1b381d9001216ac0dd944520f2247c2bd9494923f14e4a2883dd126e247c71c5497826a23eca4582a1070e0b44070905306ca51641b183670b5a13542cb85810b56192ca4ac9371c194a66007801301a6223c66c49a981c2450c94c9213054a26a492f51438d4e450ca49c4f50909524600783c0a91f156c365548d8e323ed42c18fa0a91723ec164928f11f60a74a42413591f604d4164948986024a3a09ac8fb01c2521c09b8135035a07cc6ca548789e213dc2425485835a365209ac8fb026a0b5c83a810924bd04d647d81ad251e04d4a429083290e43bc6ca548791f6486c852925ea90b508c0ec800f025d04d6829928f01c20d8ca2a9423001e04d490d8484918b516c4625483874a0efaa40c26701a951fe0dd866aa8fb13ac2ad859ea8f70dac08c81a4a8f3) (q (ReplayFast.packedGroup 6 0x549aabdc1e1263155e627a921321960a12120d0530d1e16a41205577871a206aabac231131555ce28f94eeaae3128c243543ba8760154906842f227d55be83090cb12654fbe9f78c50aadb015493e556b893e167aa7ed4fd200d55a624a829b2255559e02191d8a44301ec910807caacb087c209813c9f5f128c1d283a30cca13e47d7556385b23daaab0d48d0d9551ae85c848b0a5e425406f8edd06423dac14580f102de51aaaafc5a507894f662cd93d8aabb10bc1f2555b81b655660288efeaaaf037c2968486aaab0a2c94353dd80a24f7242ec0111d7d1d963b2885caaa731242ee8c4eaaa3142c7e0554f810218247ac8180aa9b1194303503b809a40eaaa5d44d235555260709400aa8f4334206821f119210d41e18606aa8b0e1c8d5954383fa0702aa0c2e903de0e1aa9fc37f05a20832172c2e506f60ab285fc29d21053cd62ce8f34814f15fc85f85370a760154053855307c90f5e02485e107ad42fe2bf90beaa7b010405b80950e3d061e0c384b5023954ee2ef85a0aa7313ec27b859d0b3254de1d1841e92eb0e1c8d6897503893d3e19c8f4eaa6b09f40a455338af611642cf5531871a1c7aa97c581203954b6028927ca29b4534239552b8a0e11d4025838d229954a61cd9148a75f0a5c9d7907aaa4f48341cd852507cd45f61608eb126721eac245873d22fa0e8a99cceb126724e72a44c23703b14aa60d784f725525222a92c419108508fe1bd8383047d4b262ed88fb10ce4b22a91c487090a1454262859eaa4314b420383fd0806015c24d859f067a1624405433d82da059419e918eaa3f015c454551d85fa1a14797c5c91e5d546e91690cd0af610348bd9231074a13cc7a1859eaa33096c11f837d0419434634990d11039545e21385e107de3da2a8ac27920a1544e2f1850b0e4953d6a7a81caaa2300ec83a83a2aa1f015c1f3550d8ffe2202644cd7f00a23222804d0091b05542e01d803508d20efaa84c165299e05aa96ad2d50731541e28087cea0931f4c82455058bc639227b7c3ab03d23dbaa81c3ab18c55406061807aa9ff1964a7ec811103553ee74294f9899a350aa7bced10fc6412aa7ac08b004953ce2958486a9e30e3402188fea9df3e849bf9452a8930364a5091b5289153361b994cc961b15bc58653d584d20be41c34f17801a307606b8f728ba309a42e8923c805711a401580d28f4f0bbc0e482c68e933ef400f85b70e911c062bb80910c324f5211ac7010f4e08d231ac63501220d6c60e442b8896185431a8f17085553b618e86d306da0a220bac54f066e05d2a75c00300fd53a61ab85750325139e00e82f109ce04a2a73cf4b04b20dec12254e584ba034221fc57b087d538e24f83a4a9c3012c0218c9aa9bf077ca6ec2bf0f09536e2d4866b0cca0a9c3534eb9808a3ae236fc3370dbd53662b984490e6d535e2a790db0db9174e13485d3133d0ee61dc83a2876716dc1d954d58d3a167a858c2e321620ba2a69c0f505e204a2a68c44d01121d362ba874ca99f0d940d554cd8b16069aa65c46528c52d5e27e83090d492c3633a86fc945328a45868a4301f628f2586c0f501ee2d5a514cb15145203e458654c988a218caa63cd951c16084c64c54c59c12382c3188e0ca987132424454c186720d8c1c354bf8a0a1c92a5ed13f24163ce48bd54bb8936167aa5cc00307ca3ce41f353dd880e46627c0c4a327b930767c081929837309c60d81e1183952de1868c56a96b0eac72650ad9a7235141d58c228c4f189c22e90aca96710641d254b18a0205aaa57c38b0e5951eea3d81a8a95b146c1f354ab9bbe380c1868d62a953126424a8df6a94f124c6ff54a5803e02f2a51c301025d3c8681181891e410bee08a811d09ee0beaa50d449099a51dc0af8fa0a1f315fc2c28fa08c3b177c87c45638c62187440e41f983ee07e41c341818ac60d2c0c0549f876a0e82a4ec4a310ad526e1d093b588224072791c4eb099d3ade75b93b51e45526600380050159525e940851b0b3d525619c83868b8307942e0549180920002a45c3fd07415216132899ea1f740ac87d9022a8ef0b6c144523380aa48caa31c075242151860e081c307420e8c2ff85d70b4a13d433083030d49516e10b945184d20702a1dc05523b94f3e1c4939187324dd6768881aa6e3141c392536f822a0bee17d8136a6db44745685369a2f214ac00383e8a6c34d3c9c843d3884e4acc1e940eb824223fc3ab80eaa67b0e241f58eb8a64f176c2d052cb842204f2885c50522154ad61c48000a2e301548b851e1897a47820a5c18902962402953c78d10494a660b8888ca52f00841cb4f5f81ba3d7a430c0450bba2182944cee721d949ee021872aa4ef0fac1d0473b8e761c6a927c1df036d3b3e21385e11d9d28ee5a489db003a28ea907cb4f16e2024458c4ab7a1521e5a4f4cab700ca27a28f0c38d229a11da8eccf030ede24027ffc72b1ffd44061499100a2f710141d0516583be4a322fac5d90be9453600087faa25f0fb4890510b8002442a462c3f1118944861c484991d7104d609a9370a17b04d489750a9826a518a81cc135279d3f0609a8fc08f9704d43e54125826a0492819c1352679216609a885886f304d41bc5005826a4482801c13524ed3c4e09a90389e1f04d49b04f0d826a4b2a410c13510413c2e09a93689dfb04d49934eeb826a) (ReplayFast.packedGroup 6 0x123c38080e50f8e2a1c53a87c1137d1f1e51c87c701f63d544db844d14b51f1e4d88a37145e1f0622694d68e034db454b80fb01f2284a27ec7c12b2e28c407d8a5c86bb18948f881610dc219949fe83030d9a0ce41ae82aa879b2bcc5848aa1158a2b541ac870082c304f431291f127fa1b84366833904e211b430284630cca0c0c27e84ef0f8e09f40b083cd0c7a3d3c1c38365145b045c07147c78dc2199427784f909fa13642ca813d0c4a47c42a985010d9a0c2c138846d071a18149fe85e50c9e1aac3e3827906420c74a3a916f157214d414f8117081a10141ee824904d2097c51693ff1a1a559c63f4a2d945a4db451587c090430e3441047c78dc2199434c813d0c4a47c49fe86cd04e2193c3e34a43808631ea3e3c4ef09f216542a9850106720c2c236838d0c0a0c0c14585e50d560e8c8b782ab0382290c0ed924704d216ac7a78ff3070e083429a8365236e10343e38aff1a16559c63e4aff84ea43543d58eb51a3642742498d408f8f13bc27c84fd09b22bbc3e38ef521aa4474515d41529491f1e6f784770fe63ad484d8dc28c4b04f4370860508c619949fe86250aa615f42cf869d0d323102320cc291a32355c7b78d408c4b04f4370860508c60c0c900833906ce0e1c320863d0c4a19f49e146258b2a5262178d4130c9509c637086050cca170c13886d10d9a19f46204271a7fa0ce437086650c0a170c17884b5027a118c18185e50d5656b42a9916f04e2497c13c827d06420c741c3826904be09ac52c943f022e2ae43128d27096a28a457780fb01f21a9c51585ad0f8d189625a943f0dc219942f286ab0c4a2a5c577859f0aca2bd452e89b714b6298c22684db29ad2bd6072959695df136427c8a2c9573154c2bd8f3094b344ec27e811b236e15fc2cf4625a4be50fc08b8d2684e304f49fe86e10cca1814ad6855322de0ce418585c305e212d4181828b0bca1aac155835d09b213f427c8699234a290c31e86250b560e1c7a78365022e07040ed8a2d1a3629640e687951db209c469a4a599a960afc69a4a4b94961d9ca698a27142e19d43804a4b8ae221ec3bd8b0d032602445634a2d949603ec07c8a2f145a284c54e8a3694972a5c55c857101ee296452d8a4b14c52ae65938b25165a2a762b68a4b8892535a521c55308c6192c1349245083e14c41e6435d827a154c9fe83390dc2199430285c308c6167ca6d852907990bc609e86e10c0a118c33293fd06061794ad6855305e254cc822859f0a5215f42bf85790d9a0ce48b785c30d4e19b42d685a9247a1744342824904be0f34355827d1f4604cc3e08a4301ca2c045608aef15a22a741ae911d0e01290e5298a5f14861f1e0e48db885e304f4370860508c619949fe869d05e20e0c19c864b066b188c36642f1a7fa1b8433286052b5a1b84332869909de13e427e869d09b204f42a9860527fa0c0c2f2864f0d563104366916f14960e1c8fd8f4f29820d9419a8bf717f22e445d18bdf14fa2bd45f48bc716720cdc125854f05e10cd6a0a94a515fe2c045708a2115722b045778ad1153a0cd412582f188920bc43e354a581ca29b45448a8714ea1b64a6c887694970924134825f04d61f04a0a8a4b150e039457f4a4b8db221d443c87351496288455c8aaf15820cd417a8fd306ba2c02525c0e514da292c4df8a4300c61154a5247c197ee2fe45c88b75174629f457a833505ea0d743e086dcab5b0c0c8f8920106ce0ce41c386410c7a19f4353859527853cce1778f32a82b152c2a48afe879b0f343254c418dc218144c08623282930e60108c3918be078462042db85b613349478fa124be09042d29212ab5715e426a85990a710a7e14f82a3070d41fe29790b91dba0c8483f543f8afe50fa790c2311e4155a629583e09e9310147a4917aa24f0e2c1f8894a8e3b17644c686310e393cb62848f2d23610a46ab48291224e3d72a33d1350832446c10f9245076e0eeca41803128ce0202ad4c843205e0ef47bd8f53040601d4ad3c03d2b4b0c0483a55a387d64dc60259370a7cb44d420c93e4805301449228ee9005223220dec387235607ec0de55a1a1d206da7b1c2bd1ec5567e23483a083a3096c1b481d0ab3b0c14097559ba17e508aa42c52723d5518610183bd28c149de37086e3084142b637083a1027a52143015065874e49da78dc6e10c0902b6055906501592996003949c9473299407d8a3896c742b45b142c78cea0d6417880f91e361edc1634f1b8cea3c6aaccc4550f89565e07b80f9165156565418a7d0cea2972567cacf15ea19d457d559387c20f9402b8536a9331c1438486a7070a192a84fc6810d8a0a226d4c35b0e0130ee61c8c3b075636a26d1c0d1001600ea6c7c24d0036427a61ccc391b4607946c7456f8ada15bc5b9430989fa0c243534b518c461c625a3cb4706b20d545a84a0f9f7e5264a3a488993e222244fb49f1803e006c53549d9941e27644de89f106ba03d4380559183be078462654a9a11e06fa4c4c5e1084e2622a53d4a9294e38a278dc3591e3508d60e48234ab1f15bc5b6558d86be1bf2ac5c46b04d648a2ac4c0dd28014ed68bb85792769561e2cb859d09a156162c191f0ab07011439252fd9f360e82428c29b200e078497e8850ab033bbc32d957f8eb62142abec045295d4f361fe859ea3cb4f348f286a0aa4f43cc8d78f0908b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd42db8c26879b136457787011456275caca4379846a4ff43708665060602e43018193276e1a9c36691f12776093c4d881570a020c2c18483eb06821a4414585e50d560e1c7a78365063a045c1d18a3926d20f74071800906f22bbc38084c1079a174423b87f30fea21543b7867927d60b0c7818c750026323a2e8c17119590f361e68d7a89830b047bf43cda3a23f646bb437986f2342c68691d71a210de652183790f5e09d468f4379a15234ec1bc8c82846b4ff43708665060602e43018193276e1a9c2cc85950d9a47c49dd824f02ae0c241f58341046a0f341c38f4f06ca045c69843cd85160dfc10b826104c6052401e925f04f250fc29a81171dee1902127d1f10dc21b349fe80b90cca0c0c2988ff30746086451c415782ae205211ac6e10d9a47c4079914f0cca4ff418181930d4e16742cc93bb276e0c2430180b9049e0dfc10c825904c642bc38082350a6254da11ac0af0469093e37086cd23e203cc8a7859d27fa02e41a0866506060e1c7f98f4f063a1c041d189b11472093c9b4946301a2038c3d1424f8dc21b349fe8665060653048f8914f015e3d3c7f98235960231e40b88cd083271b8430193fd01720d0433283030cda1a644e28817070e1c1c36691f1063e3d3ca6083650aa654cc40a81930a6a4b6c2cf914108ca1a0c08d808683274ff43708665060602e42d686030d32271440b820706820e1c38386cd063e20548f885532a660d94a608f4f069e19b42f2864f0d5615942bc82350efe1ed40c9824f110a136c1e6854b0ba213045a28bb3180a0244225874c89831bf444087ff098117465e18bf3173e1bf43db87a6849f136c54b886d10f61ff437e85d1049e03ec260424f95462d0c1278b368ba32f1456b824f179d064e1a08303070e0d3c327811b01e6174454b886d10f61dec37e8bef167e2eb404881928ba32eac59e8c031b522fb212bc2570ba11ed61a08303070e0d3c44289f905de21fc37e8afb175230045ff83370f4e1ed43e1487f90fe220443787b50f4e2afc36e8ba693f32f345948b951b522efa442c0f302351dfe3bf8b7516aa2c4c07d877c8eff27d437e887f110a21bc3bf8a9716fe2d6c58c920f16e203eca7449f597022e1c5b98b851566136c127c44b29ad08d69fe86e10cca02e41a083030c061a644e28817070e1c1c8f886cd063e15e42b285970b5a081c40a85532a660d94a608f4f069e19b42f2864f0d5608d4127877d13921bf45c08a49170e2dcc5c284df1579272643f886f152e0f343e3c0e5148d1df65bd8b13169a36a45b5424f8cda1aac4e4877d0032008400d955f299627e44fa89fd13f6093c3e3477d85ea1df450981290ece21ec37e8b2f24862c82509c4df09c62ce23bec2f50efa284cac688810ed204a426f84e317d1284e17a8bef17422f1426f92428efb0bd45098a170122064c3be87690f6a04a43d384df09c62f1a50bcac701ca2ea2509d58d1b5222043b4812909be138c5d149c99392284c50b8a1d1b52289a4e4ca35139229445418da9146127262a589c9146628bc26d8a891b52294a51aca7914f6293c52d8a77066e184c1268f329467112c5478da914a928be43b8f55152127265178a32846b4ff4370866501720d0418186030d32271440b83870e0e47c4366831f0af215942cb94c1102a154ca9983651e9e0d3c33685e50c9e1aac38089c900ea034479480831452296452e823515ea28be51b8a35145e093e2258af2846b2a245428a5f14a629d4127861504692bd607d84db14b6298c5308abd889621da52eca5d14fa03ec5184a5981ca565c4ebcb3901ea2f1a4e4d1f10aa654cc9fe86e10cca0c0c36694c101720d041c38365063e20547a781171362021a4e2c3ff0812167c292870523e1205e05c825904c608641bf86e10cca1a64336860327fa275c20a840f0b3e1c1436691f10a5254cc138857f102a052413c827d1f462964043c0af157a330c3e08817010e03944e289c8957b02bc3808b011533333c0b88c72952b1c0454a8a751e7628ba54acaf501ca2fa2043c7c1102e039454c89cd010e2af24e4ca9501122722580c7c101ca205a4e2c7c1102e024404580e51389275e370866513ae2bfe33e86cc95e7136c43b49d78172085c37086650c064ff41a083030d06275a550c4e129ad275e4eb832105552a5e2a486d890ef152443b49d7817208641bf86e10cca052492f89d70cfa47c251cc5990b3a107a4f5c6d10d9a15f429a85990b36154c35386030e062766132864a93af154c29a8597083d26c61a0821f04420c7415548778f8a21bc36c474989ba566239bc5930aa64f0a342c0fb0c6918961b890828ba30bbc27ec1c90e91123e37082651fe60e1c36886cd0e161c34383851d091e167431f86a6891f5354325448d8a921b642b6844921b50d7637086cd23e2154c2bf815f0a6909c62a9937a82c347c4900870d292902e637086050cca170c09e862523e2154c9fe86e10d9a09c430284630cca0c0c2f2864f0d56058435395330b3e19b491e85d10d0a1a0c2b2857f0492097c13580af06ba09f48b78a591f4613f466187c1102e123424780e5079a1b64436887310ee21ec3b4873701722714ac689d6817302e4226812905ea2aaa40bc7c7102e2ccc0438b9c902f02240458b1c8f8f28044ec89ea8f83205c4dd89b1012226d227ec4fd091a) (ReplayFast.packedGroup 6 0x15d41274221844215b42b88b10844308845798b7117062d3c907842a84432d545898b4d16d61a145bb416182aa11140b080f70b4608d437093fd0cca0c0ca1985a70416180c05c85e50c9e1aac366945d02ae2d1c12c856f0efe08841718675154e2d4c5508b5485c727d45bd425996da2e045b28b7516fe15cc127c4e110ed055607b85a3046a05540b086e10c0650cc39b93fd0cca0c0c34e80b90b3e15f436689b1083d08865c3867516b5055637093fd0cca0c0c07b94330b4e168c1058603017240bca65815482c303dc2d182350dc2180ca19873727fa199418185a7041602e48f8920127860d9c2cb81610442098c20f902f02ab44ec5148154846b03dc37086031f3e1b348f8835d2176453a105d51520a20d84171415581ee169c3708603017219949fe83030bca1aac08b820b0d9a47c40ab945d02aa02bc66141559a3a193c0aa420ba7fa1b84332830301721894057811701ee169c30185e50c9e1aac68e834702aa330a0c9c0f70b46169c37086650d3a50cc30183eb27fa02e41a083030516179432786ab1dee0ffc204936924ca167c40a852523e248040b083e91f3e1894386821704c6000c003805506460454a8a8a291a3a05546608ccb198a124c42041558f82443426f848d066203941188b4c81ef1b8430193fd01720d0433283030bca193c35581930d4e0c249db93bb0b3a165426c82350c4a093c0aa83a304b210349b49265102a082c07b8f29091a0cc430694070e320db408b8a2918f605c46844129983205c460340f7902a076c01e80f7062204a41a88393076211241d743b181ca2bc21d7c56d10ee0394582439381ca2bf21a8ca0b15f22ff45fa8beb08aa0d42094c02105ea16dc7de8c71186a316c62f884702061db40944311879a11541888a1f150229f453983518ada535a188c45506222a34542839314ed0c4600f84550b6e0ec47de40f7902a03dc1e68a6b14e229b453783af14d1082e131946301a20e1c005805506e602ca07bc81504160ecc07b85ab280d082e40a83b301ee0dcca66889b05c6283a07bc0e513ee2f7c5eb8be517322cc42a7835b01ee53420aac24f27fa1b843328303017208d431281930d4e13642ca93bb276e0c2430183410bca193c355925f23960d1c18883670d9209e413e832113621f2438c947502aa18342d5803d06620d4410583b393962b8c56e8ae115ca2b7c1d7c457072715b45794351822e0d4401083930e02306a1c9c02101ca0ebc2db839317ea30fc68b8c3c875f30340b88c34872716dc0f08bfb167604ec6164351815e0f343e0801f1822305c0f08c0e86231b8430180b927fa0d1c8e5866503264edc92f826f049e0c0c11a86250d4e13642ca859d0b324eec18483eb0682084414585e50c9e1aac36883af081a3bdc29882231e5205541bf8249007a3ed430685ab06220cc41a88c3b072605c46058021003e0f321c9c393079a28745108a1f08aa15b45798a24872700840dc8c0b0f16010c3a243518416286c4e58ae315ba2b845728adf15762b6417a84570ada15241a8910e84170de436f820b0e9226e21bcca7101ca2f92105c8750fae082c53780e517c10cc6246833113ba2da45b28b6716c2153c23b433186621d9c22a86df29ae21d43eb820b16fa15b45b7433193c6277c54e89e6862300f41988379062213f21bcc37901ca0f341d99009092643846ad4379911230c4615900907250cc601e848d06f21dac36d8a9706622b6a3b5ca250ed62b921bcc86d10ea1ee43eb837904163ef44e5437994460de43b5d00918710ebe1a3925f04de18941a085e50d5614d409c8f6b06da54543e48221070e18342d5841f02aa0924174838f01e60ebc27e8311091b2aac5548aad155e123455843118ece0cdc36f886d10ea1ee43eb831104160394522431196be2d341a883108ecf2de45bf8b711706152c23b44fd938e26cc07289e0875f13f41d78749139a272c4ea89cf13a217462b685d08e9303945048a01141a2a744fb464193a6039450543af85ea006c09487670ed61ee439987d704160de422a83ae8c671b740728bfc86f32f4c5cd837915c513f61e683b3876627c400f8a7114da29bc534854908ef15b441c43cd937e26bc4dd89b9153a270a1d9c3b3150a2a345118a7f14ee29bc2a486dd0ada21bc3a443b388ae18cc41e88470f721ef41d98a67149a286c1bcc351065e0c42127c2350dc2064c9dd93fd0cca4edc18186a70c0602e412786d107b2096492f89eb0c5241447b54259a7fa02e41a086e10cca0c0c1d18a39043e0aaa127c2350dc219949fe830303261a9c2ca83670c521c6211ac6e10cca4ff418181930d4e16742cc93bb0c0602e436691f1049e26c411a83d91572494420f4235a7fa1b8433283030172180c0c993b70d4e16642ca86cd23e24eec12789b102ae140418584d906120fac2f2864f0d5608d41bc837f049209641308263029200f492f8279287e14d408b80af1dee0f741e6847709fa19043d387b501ca1f0466593ff19891ed64448c251e0e30823d3c7a716aa19d45bd47a78ade03944fa86751479190656787a70c822d1c55589c7154e2a4c50a801d14951e9e566867515cd19062db8a9f15e22c142ba85d188922bca27ece771a2632143fb91d888ef11dc5158a21155e2b044e88ad115fa2b8417a84fc88ef00f45ba888917be)) (q (ReplayFast.packedGroup 6 0x123c2f2864f0d56021c31c870b0d9a47c418585a90b561a9c18493b70b32136408b89b122de02ec44480f715de28ac00f40f781ee0e2469c40f78a02346c0f28c852ace344a05dc6e10cca006c04386390b52076c184803d188d021e0ed80b900364ff41a086e10cca0c0c1328387091e170c325859b0b3a1a9c33687070d061b348f889b122de06a408b8086803f45bc380401ba7fa02e41a086e10cca0c0c2f2864f0d56180c07b85b128661a740b081570b9605542d185a70b92082c00d86d10d9a08847cf86251f6a167c0d0834f088a02ec7d984d5217203cc40a8257066203940d487c1020e05cc36e837705de21d400f89b6820f093c51b8a8d020e295a05dc6e127fa199418180f72866169c2d1820b0c06058434e801b0442167c36884450d9a3ed41a780b90682055c31281a11f3e17242e581550b62179435581a9015e193c01e8117002e054c05d82f502be05cc072847682e70cdc36e887510f21f5c7e9835d049a094c4f6415f8e02095a05dc7c10176057a0a9c153102902ee05d8253003e21d454b86df143d057e1278a37151a298c5438a5701f6041e2ba863481770f344df84db1379006e37093fd0cca0c0c07b94330b4e168c10585c90c061a740b081570172172c0aa85b10682179432786ab28ba06841a3810700363e7c1b386c9242e46b41c38565240e092413e8fa3023600f40b9815f0f8202ec3eb801f06ba270205dc875100e0c445458477144a28dc543854108de04ec288401f8e6a1f5c05d835d003e29ba0afc17302be064c0e4824f062221d43eb835d07622faa0e4cc4303d60d7416281c9058d07ae423883f0e9e21bc05d8d8f0622022458f41938c820d7441f886f062208d412741738b1e064c1e6874902e6273a0c9c45508ae11345ed401b820e4ff43708665060602e44d88603068e0d0407b869d286605840ab945d0342169c2d1820b0b92172c0aa85b10bca193c35591f1035200f400d84450b1e167c12c8529015e045c04381930f820f34661844d1529064e08b815f02e62b3c52c812882e703941d9845308920ec20afc889004203941d9401b868e0c0ca2e83410bca1aac0f5825506ba064c424883f01061e74437815f0f820bd40b982ab036607b4444802100362a5c4fe41739ed60c7435585e5060651741a381eb04aa064c041815f0f8226c48d6920704de05cc52c870083d707ac129824d0c8226d20d4c11b0f5a44ea0afc57f06ca057c0d441eb858a07ac163c35f158507ae17781c903d62bf45788b071446186416341eb86a221cc3cd81eb111203945428a8d14ee15b417142c594c22f240728ad2820f4ff43708665060602e44d88603068e0d0407b869d286605840ab945d0342169c2d1820b0b92172c0aa85b10bca193c35584e723e209c42bc844507fe133c26a90b908fe03cc08391ad070e481c124826f02e604148d9808303260d5c1a8886d0f660d7c1628a6101ca2f22162c2ef06b20724162435f974a039452a435986aa0d645d8435795e22c145838ae313a62be45618a230a9215cc27085911b1d0d4631986df1519064e1d7835d108e20fc43786df049e11dc1bc84df01ca152ca6c8a9082e702bc12b833101ca152c1ab824f153210ac3e08193227620f4423884900321ecc3a7835f06a20bbc16281c91fa627bc0b980bc86bf2ef45e884e129b10d5e19b86dd10da21d443c887b0fae0d741ab8fd305de2f3c5e08b970ae63c0437f435786a22f3c1af8b2a86a30d541ab83591641041e079945d0d560d9405780590012041c12b84fd066311dc36e886d10ea1dec3eb835d0661095e1a8839315ca27545828ac504ae2b5227ec0af01ca1f0454c44e78b064f02271d1f10b064f0a26fc4e309c229c223bcbe517fa2f2c5068257174d10ae5a08be714222ebc1ad808909c21d32198cbeb16762f241988a0a875f18dc41e8847107e21ec3a7886f08562a5c1d7824e8857273c44480ba875f2c2456a83590ae6184437f43938db22a5c2c68af915da2afc31a8a9a86a321b443a877b0fae0d441aec2550c6d0d465788ad3153e274c198c08929d10c462a28a970dbe2bda171d4d715e613745f042598b463e7c2bf91f083431194131946300ea03442cf8387205e107c0d0800b20f1093e5ee8bc3173e281c12b8bf0846b27cc4f781c90c2a374a110c6d10afa1b320c9c44b0c6d05862d1873682af1164a998f5b23e10556370866501ee1a74a1985b10c064ff405c83410606179432786ab02aa168c2d385c904161cdc0c986cd23e251740ab82710af2111423284d501e605840828365070e0924110823516f21f1c5584235952e1b7c556422190e621d43b487d70c6e2d9c52289e509ce2d620c9c5b10bca1aac7cf86250b063ecc2cf84d52172111423280f3102a05860b0858d032620fc43786d916e215d458c4193832615d44ef8f7116dd064e58b8f89161505860b08aab16c2277c5b78b6b16e2153c270883082c3064c0b08b83169e18d458c419396262d3431a8b7682c32a5c43b886d09c21dec5878b49237627720aac0f70dc219942e486e10cca03dc34e94330c064ff418185a70b46082c39b815507fe064c2cf852523e20fa47cf8003000e047408d41558dc24ff4332830301ee50cc2d385a3041616c405c85e50c9e1aac11a8155088a0584312822116da2c545b28b7516fe) (q (ReplayFast.packedGroup 6 0x150c1c58389071a12d42b3844707f21f9c3f487ed10061f14214850f0d2a53ec0c480fe875b2334443865508f2231c245838b1d060e2473384b5081e0e6c80e952f1176159426485831d0a132c45f84e511a21a4c6a184490ce20eb408087330eba20343a9854701d919561c58e830712399c46186510caa233c45b83a50abe1064a3c8cb11fe242e445881711afd221e1c4838b1cce128c33283a507120e2c73388850832103c6588ff104e222c4ab881712735221627684eb11030e8c43fc3891be521ee34988e8839348b41c483e907c2000c02a8057102e0ffc20281c909da13c401b817f10f632bc6be8cef016e4a6243dc38918b921e6245828b01d2039c334866b22763fc450a4877a30e428a3dac7b50d4121d6251801a90e70edc1d0486f882a538a436d24d10922156207949e9093167c82284cb091120fe8a084cd0916541c244483d8bba52ba41cc62f0c0d20c62ac84aa904f0a2419c82848a23147c288481788120ffc2cf480791de241c2f988f88ffb124c1a4439587124dd41ca47f789324f3a3fac7f5008e41b466a8cdd011a330a3facd611a1235a40468d5c8b7f07942df47cbaa860e1a3e3c1ef03e20e1a3e1c1ef03e250dc3dec2a9070d1de602a84051e92482c1d28f43287612b236ec5fb202505d636e877902e91ede2088f588f6b2d5c27781188f671b9433343df87460f7c1d0473b8e76273c0338ae88e77018c03489fe833f01548b89233086a154c41b873b033e14da3d6c0e12ad91e9e24984991d1d158e37c85628f3b12448948f6c8f370a2c15a928e883f116420f477f8bc62092129c491097a094a3becf6d26ca3f122a0c38b0a810a7e68a87d484bb0a7c37d409b800600ec01a809b04ba3eb2198c0e10dde0d147fe41f783ee0cc23bdd45301be0baca34816a8edb3fc40b5476b80ae037c93e476984624d6c78f90e2847f08fc7a547678a0e3c1a3a7c05710d51d360bf855728c91d2625e911e8e8b13c4138473b802202ca016c02d228d1cde03a905a8e5f0c0484142f985f20bfc94744d189da1342380c40d22e11bfe37486048df73ff414282c9070d1b7e14486d1050e0d1417b83868db70b2c14246d9a4060f9c204859e8d93001c78491af21e61aee94584f30d0b10cc2cf4683893a1314240467f892a19fa238c38d08e119fe1c693348c8310c42cf40278e76009a31bc04724c1158e2ec85628c670e2c3194635a9223c322b6c0430ad918ce9308ed48c4b0e34703459183c2164230cc04111fd16462c893208bff0e3477e45f18a0e304a2e8d2a72641172e7f0900a8b8712544b64591a4c21e2a2c7c04b295d16361c5872b1da915f68068df48aef4d146ef4575857e4c6a2b9c38b0bba20922b7d1f501e115b61098ec68a9b125499c454b91fe1d5c9ce454982f210722a2c38b00961caa2a0c0490e5514ce83e8cd68a2314542cf44fd8916006ca53448d852a123227ac6670cd613d486544e1809208c4413410b86d6042a26fc5531f3a14e226dcc87192a0c3465443fb88a215342f880692992211c3f583fb078e016226cc55722dd12a62cf84ab081e18ec301448f808a0fbc789448d83d206da0a5c047029511fe9cb801a88ef0e2c3e5446f871a4d8a12ac255251d11ae028952688af5494a334455808e3c82229c04b2a25113617c954085cb0bdc172442b8bc652fa1e6d4b518b10ece00193ac87630e246cd43afa2c607121c9c4f31ee90de62ef86ba86ef012c9e5437186fa54fa1afc0df2a3d0d661b1953486af037ca9043518a4a525a0b1c31b02c50d3e43e89a8866f15dcac6433180265222188c0d929410bd62a9953285df155495b42e381b251da163c58b280d0b161c5899a84d744d420c821f248a174c303425988d200c4a0c4257924623bc0448091112a539448d4255801a004492f91b52885094e1c6914c849f1e8c004803700a24322126d58726f90926277859e846b084c8134207871a176c1f88045221506862a9857b07b214cc06f944e81630684058937c83db11acaa641eb84ce0e1a0e4c59f09e20344067826709ad06a633f84d4816313ac23c80b1291612a20d0c47902d104a60948e590536367a0c9c26b110d05ce21a926482c30af4880415f98d232e405b8cf882ab34746eb84bd1b99054e25e8d2282530a4c9d84107a08a122207bc363047e0c8a05dc32306fa0aaa05cd3e10e5d007e294859e80371b8433280b90036099400f85c323f5007e9fe80b900360994370866506060d041c380f71e9e0d9405d801f08d6170c91e864b061216ac10389b11b46484205dc0b90dc2199400d82650b9e4eec2d4899e803f02e400d85ff073a4ff41a086e10cca0c0c132838701ee0d9c8f88087091e179432786ab003e02bc08380bb0b5216ac3538309276e081c2cc84d9145200f408b8b63136245bc24681291476054c663910d241e022c2e889dc82a72d844ef801d148102ee37093fd01720d043328303003609941c38087003e041c07b836723e20d3c2ff85e50c9e1aac32580bb0b36111433685ad040e1a0c4d8916f035228a408b877d139231ec0a981550df61bf430c958e82ab2e045c3856f15e5054e5a58aa500ca276a083c6e10cca170c00d40f78dc21b34383870b0b8602ee325859d0d4d021e1b883630d99007e05c801b0bfe0e749fe83410dc219941818265070e) (ReplayFast.packedGroup 6 0xc00385ab0b46215ca8c839b0ce6093a32cc0ff031621fc260825108061bb431284090996160c26483fd04e2076c25a86590ea226544d089a50b56168c3578dd91d363abc756906b1a991d4613492268cb347dc4ca89a1134a0fee3578e1284a3130443f87510c4901961fd806504a2229a1fdc38b196e31dc64486591901094644a889d1142223445782510c220fea399c6110e651d461f084790c4d1c5e0c586110c2a24bc38b891a8e8b09847d847338c2a24f2338c38b0ce2350a32ac65511451a869dc855f207915ae0c4856a8ce30e2c6308e7f1d0e3a0c36b83891cce127c09886ed0ce11a561c18261221119e620b859e8cef0e2c73e8e8501fe39fc1c48e6703163a1c4d18e830dae1a4c4d386ed0ab6157c1ce46718242233a20bc49f082d16de42d876327e516d687585be8b6716cc4ce896f0b6e24622d9c5b5121e16cc48a45b58b7216d44b546598312201a32ac8ab0ca222b2315c18911fa224404588f28ac30c0c80c4445a09e139c82142ed8b06413a0c5c2ed0c4a111428b818b0d96157c2ad91368317111431285170b32164c176838b07120e34733849f2172121c6bf80db082e0e946a184d51962157c2b0866d02e21b3c47688e511d61d44286818b11a51116176844501fe413c312852b0981189e1d291770745150e1db859e85db160c34382ed1e4646f41c68389074639a2176c6870b060bb406d847b09aa13b444042ed8d0e0e2c2a18e85088a3a0c07f8e7f0712399c2c186f7096a0bb485c852f091613ac24f859f0ce2189c73e85a309ce1c64163837b22e9189e85c848b07161a4c33b885b10a61d64408946b0cb20a5c72742ed8a860e2c1c48e670d0e3a142228e8301fe39fc2c186f7096a35fc313848b09d611e424f859f0ce232c40bf865502e20bb431582c68ce30e2c7428e830712399c20883a108ce0ed473e86a10d2619dc4b9899d10a617b432bc8110cad19561c58d7f0d0e3a142228e83196205fc0b888e5028e2374273862b8b4639f4350887a8c4f150c1c5838910ae399a176c38b1d0a3a0c1c48e6709d6127c2cf862708220e841da82ed1cf9189e1c58d7f196205fc2b5c17111a5150e2c1844529e613ac2b484b30ab2150c31495688ad3102424f95691f320e822b3c1470276247486388d485db1a8417645479a6a33ac0c48d788a8711141c4838d1cd253ccab692cf255e1564287c4412ad113a64ae89670ca22592222c44509830e2c702444786ce0522222c62510fe1056532903d25b2494206ac0ad01aa42cc1bf90868813100c9e643ff83c253721fcd47d0da10bb6349890480cf10241ff827122a50196033806300ca2482033c8df00ce235207fc0ff0c490aee2bc858107c1079e4ac889900ca2372082c0552ab903fe07f810510fd07268d687c70c12046e1a281c4820b221420281050a220f842c094e30b3d0416202859b0b2e0e9423c81c91f3645ea07fc88507160e2473380ff0236111420784e51f060e941c58c61023e0e24733848b08f2128c098921b24323a0c89d80f3020a4a3c176830529f6393c0e19301052e36943ab8759128a24fc48688f5128e250c3c4884f0576079c2b586950a863d74820865a823703fc1c4838b1cce221425a811b08f6127c251859f09923a1426592a902621304727411b87160e2473383a501fe0e241c58e67110a12d420a87450b3e514c2648e850996393c7c9811b25f60c0433484c081ff111c1c4838b1cce03fc1fc840f20790fe61c583891cce128c44283f8824f1be40b888ec81ff111c1c4838b1cce221407f812707f3167c20a83a4824f0e241c58e67081e0e9207fc38b088e03fc1c48e67110a127c23c859f088a103c2728c610242049ca7d94f9293e0e2c74188850bca0e2473e86930d42265c4b9854307f21fac3f488470f8a15a42b58567135624144be862b0c4e0b1c49c899d0c1a3eaa272c40f10e5111e07f83890716399c25a85930b2e13242bc85830b0a3a142658d43088e11ec2518e83024231842608e4f09ca03d416189091b9619c42d39579120913961c5848b09ca39f4abc86931f8a254442988110cb20a2c14d828722da3692272c3890716399c1de88432a4a168c2d3946119623a046e58da505364c640ed803d0076000c005833d19e253946bf817f046205c446b44c187163a0c6a183891cce09bc1608297020239f42d3946105ce0abc49f444787120e2c73394531c9e0b040908c61205e39f40808e8310ea121c26080df074a0e2c7438e4f1afe0c341c48e67083232c47f883ad856205c446e4101a5823fda07fc3890716399c44284b501fe1a441d68415081e167c13884c91d0a132c6a1810105860b046e58e4f28a603842d39578820304043b28678875b0e241c58e67074a22f407f869107160e24733849f09ca111c2f2838b07120e3425a848b08f6127c23c88c70a86159c1fc87e70fd21fb440187c50852143c0418139075a03b4458875502fe13a41d39134875b04e409d8141116646cc45c40ff87160e2473385e5071a23344438e830caa122c24f8479118e0eb445e85430a8e1ccc45f8567088e03fc1fc875d0fce1d4c3f68803260210a42878e4f010604e409d91b511651cce1c4838b1cce22147cd8581226a167c658845f00ca222a2a3c8bd08f2231c24f848b0bca03b43aa875f01fe139697e88be81ff)))) (q (q (ReplayFast.packedGroup 6 0x4c409088bf0116222a2a7c0910c1a21fc031850d8ba60e82048c09110fd130e27984ed24bd024626084c31c1a02441d6c063074902460488063075a18940c5849b27164e1c31d8b8e89f70144a5e44e98b26165425643ad871a0eb2048c38d01220eb62518e0681230e34274809100c60e3427d8e8f1d5a396487a849b093e362423d830d00a232ec0bf83ac89f70244031862521ea126c24f847b0dda01440bf824f0562259c46e85b30dae36140b88cb681230e3404884e98316381a048ce0f0122384c36b8e0a81230e34703806322e243d424d849f236a11ec3768147120e0144216817f12fe024432c418b80c6062c8a884dd800e45e2261ce0d0982018c312839f09860edc28883e129c61902261c063074112fe7038147893e14442cf83e70576051a1cfc49b073d11ee1f283e7085a1442224d36f023910a66a98d4f0d2635421eec55929750bf6822848084cb057c3538381060624ea0afc66902be199212bc0111fa1018e1c580631c0905067d0925f0a4652ea08dc59f09de524a031c06310fd039e24d8510811325ec4818089114d033e89e811b0de501be68286311a05018e03780e70c4a202c201840702fe018c9b48405071a033c7d0862b09020ac4376849b073610242b280e507b208940e18261044e0e04127895b12be23744b389570282153c26e84490d4a200433687ff097d093e1328de0828323744b3894112ca194c6c481711975039649388d5123a24b40a086b51b19033e03780e70c4a202c201840702fe018c9b483fd080a0f7428f85110936497c17e800501b60e8c92684f9077613ec06a80cf044a0392067c17f019e3ebc334815f868a1bca067d2ab019e4a8432c825707b2070c130822706f60e0410685ad0b56074c38a824f0cde057c32a43d9a11e063a17ec06f0c4a0ff4288849b0909063e1a0822680c7101c20280e700de18949b483fd0806202c031851107d2051e003848880c705fca638211231607040e2849b234a493492f83a31e8e0eeca4080630de651ca031d4c7068a0aa40a3818f00c623ac47088e911ce17bc3288e9e831f22b432a88a70bde3a7a0a3c2b109b613a465d41278b1648fa073c87f080e0f6c30891dd086616242c384310b2a15942c983d900de0e34093833d02fe15ac3388cb319e636040b888d311da238c4728189031e051c46e84290d561b2c19f86f5098619b423d86750cbe197446d88d911c2432c17e80e7205e04dc45844c3871a130a214c17111a623940a388dd11da0e3474986f908521432338c06f07b2049c244456b82fe0e347468cb91b0e18ac8bc81710dda1d54475412790fe101c30884330b1210c42c983d9071a049c7468cb919f2112c06d817f1b0e15ac6a34127871a049c70344c38986543437e412790fe101c1ed861123ba10cc2c485870b260f64212806f1f42112c06d817f0c56413c37681270cb219bc2d285ad0ce214346bc8d0f1b0a360c3c98d5e8a1b05c42864671996e32d46558c810f263242286c38b071a234c47688e511d6063c286465999fe33dc63b8ccf19f605c436b88ea824f196467f8c77024e333a337c659197a362c2b58d4a8cb319643378d8d1b0a48ac6c4466f831232040938d4c8cb3242446986f90b6518ae25184808c2321fc1c6806f07b21024703849b090116ce65f81711b19159e0e2918b1e7911ee47188ed0cde23a207ac461077d01be43f80f501fe101c03782110382531a037c3fd00de45dc27684090b0a1894225839b28a6062c1588d651bc24d6448e896111ee205409d88dc8897101c02b80df067909969ac8d64849f35246c4862b19f501be1d184eb0ab2167c037824f080e0e2c1c68e7b24a2132433b424f80de0e8c2ac84eb0b3e16142c1952f26fa03d40c580ff0842189492883570992132c37691e5049e24a40e08f4b26663e9405785b319ea35143158d8280e7003401d406f87461564275859f0b0a54bc9be80f5031603fc1c5838d04ca101c73d8e871cfe494423d84cb0ce21bb47418d4323d21b5c678897f120e02240c488ad1afe01cc037816484cb0e8c2ac84eb0b3e4df407f838d084209947034429867e1bca132c5850b06156407a818b01fe49441ab84c90dda093c49481c10386089c2b0825184ca175a127c225298e249c477892d125e159c3578d8c81cb249445a80e511a903d6260887f0c4a03d42c0824f04e20944201839d9f360e8a128c87f0c4a03d42c0824f04e20944a718f9a84e313acab54251873a21fa127c0f510fe116c22c839d0982093c312847926fd093e07a84c110fe18941ed94e325f903d643f919d0c4a21fc26084150c4a21fc26082510812132c2c285830aca0ff41388403031603fc1c586ed0cb218bc12786731c1a1d4438b80830c22260c48488d108961ccc21481d10fde255439c80f529d1184630986110eca24d447e88bf1a9a074407a89488ea326b4308897e8e2f03fc0c584c110fe189412883fd04e21024264858308061bb432c862f049e1d442c284070eaa1c5c4c186130eca24d47518cff29ce17bc12b47558eba3aa238bc0ff0e66090ca7381f5298e1c5a3a8d2950ea21d543ae87651306266439986b504b609141b189688ecb1abc30889768ebb3a7436b8ea48eab26b44bf89a70c223a9c75286931d2d1d467518ea90c623a6a127c4cb0b060ff491983e90c5a) (ReplayFast.packedGroup 6 0x234e3ef87ee91a31cac9964073877a01ca467c2930ca9233677d902d2765232e77d87ec918f469c2df48c39da21f9a45fc72b0f2d22f610988728eff17846b7406380c61dfa45dc06329f9009e03180268ac7018c2b1463780c618da2c8c0630b21186603186189173018c94648b780c655d22e8c0630ba115b6031856c916b018c97f454b80c6152a31ac0630c691c76031871c9167018cab340eb80c603aa458c0632a7522be03192c8915b018ca9e48ab80c64342453c0631d711876031861c914b018c7ff48a380c64c9a0a5c06302952286031927a826b018c09a489d80c640e244dc0632179226603188a4912b018c7ee489180c63af242cc06310b11ca60318728911b018c9e2449780c6125a445c0631e1522260319316910f018c77e488580c64e8a440c0631d9121fe0318ed290f7018c7be487380c63b1a432c0632475214e0319262908f018c4c6482980c6262a412c063219d20260318808903b018c4c2481b80c63eda221c0630885205603190d6901b018c4a5480780c62192401c06324c1200603192088fff018c488471f80c61c7a38dc0630e351fbe03189008fdb018c47f47eb80c620923f4c06311f51f9e031881a8fb3018c46545a180c616823e6c06310390006031800080d7018c035472380c61c8a3c1c0630f051f1603188288f330fbc9d3479389162642215c42b203e400a3b2c48b10ad1d762f1866e8eab0794339475180c645923a5c49302491cae031872a8e73018c7724733904e0c9c1be82b28e2f140438b43cf87de560c8509116858b122c2809452824b04941628349079e3c1a396c5dd1ad91c861f592ca8e2f12d47d04715858619ca388c1e10ce51bf61f783488ddb077c15f86728d6b0a2c98d46a7892a0a5c39046a58226465408c45b7897a16da342c87d235a512a2dbc5b7245d0976795825c8bf306747cb43df80c617e436b83eb2022196a039c07302560f7a33bc4bd05864fcc3cc909a846b018c95382348ceb018c15f8fff0e560a2c3cb930f038519ce0318f148ce3018c1fb93908cdf018c0ef881d10363ad477381cd21d2493a32fc57f05f51966834928e8cab018c881465383e6003ca2f90ee83ef0acc1be838522fe07dc12246519f0229947c7464980c653fa322d25d0f9a4452320d2b121891896947916d05d50dc6152906109ea0dc416b844d067e0a1a032c49d00c9185628b94648c27109c3ec4477875611da28dc5250a360e8c2a1c3bb0a851846439827083ef004c75f81f703f23f1c1c394310602026a2f7c3e724064efa2f6c4230842128c24d935f209d174e22c901a8b67496401b456b857e0af46a942498af209222b2d42f1c25153e0ca80a88a1b018c3a544f38b3a04ca268d1c102d913062c3871088cf10648a44115a8f604521d6c48b2a550e2e6f493e71ad90d2e8f8858727850ca6031872c847f018c4a590651309079e031849129fd062e10f832883071bb4950849f28a5018e03184c081cf4b1c85f408b8696060a044c4a51e11018e312887f00c60eb2032d5230a3e121a031c87f0716479c031887f0716039c082838b08f211f443f80e70a5a062c045849f09461bb424d80630742119c23483b5076e0fec0bf81e7236a1344001844909e602242d485ab1302019411f862c89e70e2c43f84d10a5a062c045849f09461bb407380630742119c23483fb02fe079c8da849b076e11e423e800308920ed428f9053011216a42d591a3244a0da431644d1871614b40c5808b10fe127c25186ed01ce018c1d0846708d20fec0bf81e7236a0ed424d847b01131964a62808883cf018c12782b112b2259c0f389630bda32da1fdc05124410e2e03183e110fe0e2c268887f093e126c031818b0116128c37683a108b63d6c87a82b112ce25841fd896889a321fc031818b071643d4127438b893e018c97e8fa087130f84216864081ff0cfc92a408b871237cc03183a50316018c87a80ff09a2022c12782b1207a0e2c24f849b270e10f4073859f241648b41f089610b1205fc05088f703ce237409d8c8889a340f492f8fa101ce12fe9c3843d88ce45ea045c08b0562093c49843c3861a09d2048c051093e02441e180e72b3e48821e1c49b093e454c7d040918a5a3e8497e91ea81170e2c702887f00c60e94312903d0116062c9c38090871b10bc34240918c4a21fc031903d074a127c0c586ed074213cc04580910c1a383c7058e130dae268430a8613298a25fc4d683b51eb5022e031887f01221834286808a864b02a42c4843881cb45ec323408b90fe018c1d0838b1c0a018c048887f074a119c045813101ca0f0a098c055087a3362072c593026221fc03180910c1a0e94233808b23ba456c76d8649108607041bf838325a600241c680e101be11f40c58185064a1bcca6380e48263018c048860d10fe0e94233808b0006001409883c323ba456c76d864910860704969838d01ce12221c6c38d1b9a3a2c6598c631b4e084c0ef890a878713cc43f838d0b3e127c703413180064df41f18581088209c400884d08117022c43f8063071a0e8423383a509e612fa045c87f00c60e84031887f0a9e0e2c1c68e7b207a0e94233838b04563a0c048860d011607642d385ad2a3a39f432586451d0a0e0c1c2945b0d260acc6d2829b128d022e1c580910c1a004c007801519e2091c63083c31a86)) (q (ReplayFast.packedGroup 6 0x105464c8cd911220ad4142828b09fa3bba27bc92d0b4a0c8a0bfc5d90f0d03de021804718ed019e01d80f702fe055c6f9803b00ce03dc030833f034b434c70481e1215222e43cb828b039a0ad414240f7807603dc0d28df301ee019c0308ec3034a014462381df0cde1764705922d0a0211b427e85cb10d6383c3c6930927ed03de07b83228177351405d8cc681ef055c6f9806721a6183403080f7245a10348668525088218fc303860304221b1c143828b10e503de705892719b1019e07b806702ff06946f98051286a3832033c0f7034a05fc6f084f7081a43340338df300c23b0c7048c471c1e0a54248912489ef37cc0308ec3188e077c7058e0907270eac40e417f81ee16946f0817f245a1404a8d8df300c23b0c62381df07261fe423a84b189161244211c01b1c1d0e4e3cb839282ff03dc2d28de102fe311c3068e0b1c224ba43764415910e382a07bc0f7067e378470685a921a60fee85487971c1207841c9d09d1c210cfe2d18e0c81ef03dc191ce090176336207bc60d02ae169407b922d081a4334292844108be04e41fd4157a35e101c8798f39246903de30680f702ae311c191863719ed0c8e974888919b1055e030846d038e04e4a38800d0fea1c7c3af81570206348a0d2c051235e3c2487992410d7505fe761912300c239347368e730bb20afc46741579cb6151c83340f799de249c73640bb808e125a01dc03b1c0d019e370813d0c0608648fd403b925e14ac01d806d00ce54b4028923501b60fac205815701ee02ec72b8d47268e3a5a05dc52b007601b4033923500a20fa409c862908621b4c3659275067e127424084ef017619a207bc3e9084a01b40e3860d0b5e1a0c8a9838d090203dc245813119ea33ac9a38cc682af14ac01d806d00ce48d420583eb00a2480c1f4952d01b648b42d1817f24ea454c1c68157090239bc67c848b026105fe24e869d090219943348f9b0dca0aac1c282ff2452175a0abc42508661604240848b01ee0e647688131108e33da098c047069103de7268d390ed233ba036c4150c55019e01d852b038e019c003915107d2480c03680f70b5e18a436591f10bdd03de34180f70b261b8c9c786870d9503de0ab842280db480c1f485a50b460d2c2f784230da21b2c2c98367242d019e295803b038e04e4ab6917929e6122c27580670262383427b80f7102e37cc705806d193104c630681a50b5d019e29581390e9a49f4ab681c70b4a168c1218e0d0262019cab4834b12360b1c8d986d280cf14ac8aa956d048645e4a7984eb02721d3430a927d0262019c26588492786118c48d8225298e0b1c5c440678272456426a9585123500ee29581c702fe019ca96926f00a248d400280db07d2101c09486290b0e12c42d7803b0645019e2958067000e454490183932416100c2f683a325b212021c9c067000e25048a8406780ce14ac8bc94f309d6383427b91310726101449d856889ef14acab483890c52523a1c9d17929e644c496740f78b26165c15d84310e12108c36986cb0bf603dc316406782fe14ac0e3860d0b5e0694003800501b64544901812900ce482c20185ed209e0c8e343848080cf14ac1f49151064612c401d84810d0e131436580670bdd00ee1f5848b25160e4c2e984f71082076c0f081df00763192258ce6b1c9a39c42588d38864713249588480834b183429581392ada45e493e94f329861a1c26684c50262090c0d286d30d96431c19f832328fa246c1bf8817044655a422e860682ff14ac2d285a302fe49bc028922d246a0fa42c3893d8e320dec1b38f2482ff168c70685a30a56071c49e817f000e45441f49203241649342018f5b209d05fe29581392ada45e493e94f3026213ac24f82430ad205fc15d8585080a246a49ec52b127a45144a0c9411287010c64c494187d6383c6f98499274e37ca49fc5d309aa0bf249ec5a5125b378466c8c99125a3842287d1310a1d24e615a8935917e0732497c92f0a563e84a2984eb091653bc01f80e1126a18543288e0d07120fac1a48df2926b24bc70685a9126a24e42958fa128a613ac2b4893112771c2482749358a560384a96892f126a3e84a2984eb038e16bc25989398a56514c07091310ab655a431486ca926b514c24585a319722194752492f8a563e84a2984eb29de0384a9694ed0f5a04e48da81c70c1a090c098892f0b4a523436986cb218e156c48d91f1096624c62958fa128a613ac20282bb0ad1246e112891a925f071c295860d1f42514c27580e10b5e530c34686870ad24a3c3658663212524b615f8890924f011c44349258932219231bc63703be50a2491c1df124322fc86e491da892384248dd4c7156a2e2c09d8b1a92330b0c4454915a70237ca488c49f0711243e0308d62921b08441f5880c921735742d58d6e921308ac9498fc92845241e1a282b2920b0a2c15a957a8203040484c93ae9207036c42e484981b62122480c2c1119d23fe2f188e491fb0b0432a48fb88323f3a47cc0131d7d23de14d854a91eb12f486c48f38aa21b3a477c2950ca923b677d87e891d714144c946138092184a474c24f239d239e2ee88e580920ca2425c30b10960baa471c8030f5d238616088a491bf3c9c896865a91bb00fc194481390261f32246c48d0f1a1faa46dc78d1e19236619c86ce91af0ad433946b5856a1ad246ac4110741) (q (ReplayFast.packedGroup 6 0x3dac19086d105ee0acc3748330812f4d843f5409381760264049803b0296036c070809708aa012c66f81e1104a331a04bc0470646164402386c90d56025c1d68e30829702ec04c80930076038466a80db01c2011c39587971bc60cdc72981e1039e16a41e9409999b200ec05d80930132012c0a587f50096164402580010fca3b3c71885a900961b244a3414b9c0e02ec049803b01320cdc02585410f2e1aac2838daf23c2052c44c832f06ba43c4778822f045a0adc18787b90f7d0d76049835d075b16a474c435d81263a5a19bc04b00021f947678497084e08c43918d36813302646788323808e24c204cccdb008e1c7c3af809927a6062470d85a91cf640ac7424099808e24b2049c3ad0176024c2d1809919f202f6025858c8133012c2d180db0b621aac1e88097101a34b204bc04b0fde3c7400087e50a8220ec3cb8231084e1784491832327f615bc04c80970c3e18840ee833708a2220c39a87d7017a21841ae43d18b46036c0708e5700961fbc78e8231084e438c69a43ad807602ec0498cdb0b46036c07080470e561e5c7278e1b26b6350a049c0bb0076024c1e8873d075a077c025872b0f2e33ac84e894a875b0cfc6798c15075a33ba39ec0bb0b4603641e8803b01260cfc39e81df19e6331c33b894b8b4a33f239eccf3182a33bc67c88430bc2568a1e8c0bb0076024c4a5804b0e3e1cf400087e510061e5c0ef833f1be6381c283952b09160e8c1d283a707d653d41e8494b817600ec049833f1be6381ca95848b205e311a2b7c4270bc23da21d6c3ad205d0cfe0308e06812733c4023833f1296024c023872b00021c6c3d787fb0ea6399c73d8c611c9e40bc245856e812709bc2d18047000a1cac3f787971e3a399c63093d31d020ef40c48231012643724a5c0611cf52526272886f128b215c24d884888ab3324680934719d90bee45f909a817702ec66c41a585f6121205dc1a501761154023894503be1cac3c59320928b011c2c88c4c88ab069422a43d39bde426c68f433f9246168c74041a58b4602ec0238e0d1246311a05dc3d3034a0cfc02386c9128a252405d85910b523a5a05dc0470e3e3ad49ad80ba9293011c4a34945801a011c3f68757027225144a384cd22821224245852105264c1c08a49478b2238d24a2c0470d910cfe2d2833f008e1c7c75a93fb1c2124c64968e1b0b52011c3648e1e922b00ec702486da08a530a0e7c1cf21e239921e9c3d308ab011c6f087931c110f4e0d2803b122a168c421913107d6011c70280010fca11541e98e0c88ab21b42d2833f08aa348a48ac03b1c0a011c19f85e112291156708842708a9249e3c8909a903f178440f47038e064d0c37ac6cd0aaa1bd23c9c72b0f2506960d28e068f271e5c49841a5834a33621fdc7930035069601d89271c0a011c00087e51d9e38340d28de10b520fea493c03b124d24c60f08930924f011c00087e5124e38124a0c1e11c2d24c60e6892fa1d222e2496c4971c2d249e767833e8adf0a4c2b745ed8b2e27621cec52b000e45441f485ed08060e7424048cf8b02110201dc03b1b29220641585be885f25e438d406b8b4a388a01dc06b007614c4932929d085e381a406c2bd0b0f0a4c452442f81be455201dc03b1ac901ae6ca806b125a4a74203842f1be621c435a8586885f01ac496929d080e37cc217892d021a161a217c06b125a043494e840707d6455c6f98c471bc2077c98140a59e7246ba035cd9500d60294496929d080a531c1f59265085e10cc35a81731932383470585d9046a1fac4068c470f1a382481781b9241a04a235ac0dd0a62499402a8321261a3d7a19ecedd0d6a3daa052cdf3125a4a7403592650a620154030833d014a3dca2c3cd23011a3782086c0570a62499406e810d0b0d01ae467892f124e359464c929d080a0fac02b94c700d6250466c8d2300820af444088911261250606b8efe80d733640358c46924f24b4932853100ae249c2c38de0927b24f4827492780ae035c493458781ba0c844a085870da525067b583211fda05b2497c92f1be524ee249829321bd24be496929d07d624ba498ce0d0b463822497ccd9193201043fe492d919e3592493cde1021b14c47b58321001204340b649218dce05a248dc171052e125407848cf80763652465c05111960f941f4852524e9232e0288433071a49d4a5647f58b22388a3b4c0db24f9034e195940501a51d369768ec28ddb176465146c985261b1e15f88a48d77327c2d28ca6871314941c4469d8b52329a31fc5a91c0117b61fe8559080a14ac31f80070bd918de29580e1126255c431b463f8a5655c48bc82ed04e118de19894ed2ac112c65ab85d6884701d40564323808e2482082c493256a21aa033c407020a1b2201dc03b0646019ca6389431c1a168c31b403b89620c8c033803b067e015470685a9000e108a258c03b064618fc2588df3227e10d470644b19c1a10d4258926a8c7f00ec0338323067e38342d494bd0846174e0308df28847250c0d283fb1bc110562a183a08647108c19180670076174c20a46379102382220ac9430829174e23685d28bdf04f470745d38ef237ca2a3c8cb08e913de3c6886a8847019c4a1803b064601540008415066621ac24584228647019c01d84f7064603dc20a8df319b210144918843188d13de27b80f70fda1d5c030838f08da) (ReplayFast.packedGroup 6 0x205c1f249cd871a0f8a4e5d1910a0a122c4e4d05707a916de16085b6938f178c62b49c5858225324e1c0451811270614988b491b7236c9c649bf9bbe01846f249b9892a26e24dec21f248a07ec8af49bb8926400a4dcc297117526de09a90e7114926d62498eee9367142440349b19fde09d240fc427103d01e600380bf043e446c7e7807908363d5a270c63109c126be2ee8e24935b1cac3c58fe49357011464640eb82e203aa4d4d3db0fd905ee0bd816a934f0a2c97a49a583ca14324d1c0431acd268616086551fd2206a4cfc84729ee16823ebc7d71c2d24164828d96933b541470e499ba12a14bc85c92cf0dce0f42360c6f90d812666134915e932f07ec0e049958b1e359247bc49911ed26369b590330fc9262e9cc832888a70fbc22949858c1a17849f4498390021faa4c0c043065125fe1a182ac92fb0104643497ba12a14bc271497980820ca24bbc39d22f125ce296805729dd25be62481451c2d25ae11885df0a1925a614983c292cf3b643f4496590a61faa4b1c2bd0c39258643f87ea92bf011c66d495d851245ac0b347338e660a12320cfa10c82497a4adc5dd1bf5256615f867321ce19524abc2bf04e506b60e181ad038925566fd88a31c052546461839692971b1c873909c904b20940ed81c3051622524a4c1c3218207124a3d411065124c62f18e02925b0fb422949238bc2178c72249158bc6392a483d3df0b4124162f18d9c85930b2416886b5070e0d14a8a48dfa48a446c15087c6916f01140248c72914f14bc84a83211ed646a436943318662026244ec28b0c49222e070831290f70a5445d48458582222a3ebc5e31c6d1eee2f18df08f43178c6e043319e9a14bc19083310da10dc624584b5113907d60fa83708ad3126c2b441478936051a34ac2670d291e4620293868d43128c35046dfa9da1b7a39ec29b20510a362c9828c8df7036c4a441838662060a0d4c4ef0351039e07382ea86e70ff41d2412786e6049a072c99f01c9033e2af80ce889714b422546b59e561bea120c2411f41161e025941a8aaf101430444718806538a126c47904990dde2f1837688a300a4aa343d38aae4cfa086c6b50219024e0d9809285231254148420b85ee082a058c55101610d561f788a6864b4ecc3f642b98dae237a14cc2c10b0d0a3e160887a851b1554a3e94528497013c06f859302f21464a84422f884e22da0eec005045d03d607a941d077d073e26691410232122c983409381261cf207dc1232af9024e049828e817b35944388d22812703ec04980bd0076073c70a80db03b9073e0e78093275603ec0258590839f4d1c07dc28d017a379c146845101f600ec12580df1aca4e640f080f30e561e5c6f183d30b52073a125c28d0495008e0908022851b00ec22880dd1aca038407d8093017a4d5c0f08e1500961cac3cb909b1c5616a476a8e268497024c6f240fb81261f5c2284093812603ec05e9000829b48c419240fb85722454049873d26f20784079846d0272012c28380e3117254c43f6828b1d6a1dc477882b505060c2c0a6814f01d203ec2384233897a426c3c888448127245415c8093010608cc39e81e10496012c146424b9aca035c2e894dd282216a4a044233812602f415c89151c12020c35581e10f321cac3f688b90f161e5c76a8771053206d487881cd2682092c1aa85072a5608cc07487a10f7605323dfc5070f3f264480f872485731cf4147c45101260a3c42e93471a450a3e48a873d08a2024c04185e7051b078445c872b051a0a3c3c587971daa06d487881cd04960ae4119879f0f7d220e149849322492186022858c8f274dc480f952a88a3378448a873d0f26012c228473d817a38222bac0bf25e511466b28edd120a3daa19ece8d01b6351a117d11925f102f619e80bd1aca037c703833d0e7a00ec05e8d6501ae037c11789150126348c22882930aea076c44a83bd008a47a464c473d867a02f46b280df0e7a381a41dd361065120362f08dfc8feb0ef48f4422f845e378419e87dd81c2381a3ebc7d701c24d323ebce5101b634d23dcc4bd108a3f8c3f984250ebe3ad487d422f867a24546d780f3045e4de23ccc04b26811cf62e9833c862701141894735808a1e622bace071a46381462381df08a30af40e687970f2a1cc43fc8ed9122615cc94282f321450cf619e809308a2014c76085748e47011463d4575988e0a4c2ba8912867b114404980531d82311c19e8de08d9340ec1c3419b80a614a40cd81648c3f14048f8449786423b74029819523860d0c7b2445581e21d5c3f444519aca02f648a85a3017a38321e8c6cb09ce1b42189c0010fca0fbc9b590a106910bce245835c847308e41c3422f8a0e012c69191e11225077670b93471a4902ee0208cb08127336448a80bb012601242a087970f5e077470886350b5238320eec6ab057e1b1c84e8eed1d660a3c0ee822f06261ee417943ad894642e21aece0f0036382a19bc493270902ee05d8de0865f2adc81140bb8176024c6b28f6b056a3b74145957b1c110c8ea8a86e10dd20aca187c7dd073108b600d86e11e8a180a05dc9150176168c1168cd4856f1b84043422d8092073ea068328829720443f340bb922a336401d814b0b4602ea0a5c5a3012635942d28edd1ed60c840a582f7120e41420a5c6e10b4a414205dd36111c90266297907f1dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c72042138fd61ec472489691ae103562d580550b4e49e428085150a3e273c24e8485096a4ee426386d5131e1f644d08f191a660de4696409780ce0354109809701be35942d58da509b6397c3508e6089b7019c2d580db09de386204bc5ab01aa084c6d280970f1a386499d89ee8427193c03380550b56084c295956d22a20fa490180db1185084e2d580670426378406f82651b2a1ce406f82650fd61e3499d84da8427084c6f480670b56084c13287d91e3237c46f78deb0dae0de4280805524f1084e0338d950b56099410985ab04ca0d7c39cc38b0e71084e14a87eb0f1a06e4109835f09b71f1499284db27ba52aa06ac0d51c3a019c02a85ab105e036c403852b22a20fa490188c3886624fc2cc893c900f019c2d58dad1bda0994403482f9b5a37b42d580672ada0994033956d100f1fac3d8829304ea0d7c724830d1ae11a862ec898a89df387c9a789011a49035606a8e0500ce14ac3b5956d00aa45442d583e92406036c219893f093a12041e884ef0dca19a4155837d0e324242147d24d0cf103562d58d9501aa38142d3806706be09941478de104ca1fac3d8838d144a35ca1c6c0db071a25a46b2438d920234ca147c05524f21454147848b093a0e3496b83e4851f0a3c2424265971a288a06ac06701aa169c6fa84a30d42121424083a501be154c29c859504c91a8625186a1051f282c13240d580ce11b402a835f0b4e0354a558d631bf6377c7018dfd1c020a3c40393510a0249e206ac35f00aa128c9ee8a0908e2057c06a82650d3e450a2fac8c323050f4e06092dc82f714747f9817a83bb28ec0ee417da0a20a0a045c08b274a0f4c36840679c0e019c137817d00c216ac2fa85ad26f236bc7068df31c2212f43bc8e05202e3b522fac06702fa383470587130bb201846f9826f1b5e12f44238f0f0b86203c417848b1c1e0e8c1d285a7074e0fac2fa8e089477129ca944a37901a37d24f7c8f919350a46280829080cf381c2d58de113de019c7068e050bc201846f987931b2a27bc0338e0d1c0a1784a1c829311fa1c4a033cd9513de01847068df30ef2019c70594c7108e3b9c14981b89467006c3708221241927be0be8e0687f741440ec417d8b5605f44ec8d651466141c4f78e0d0bc20fec51acc131c1d0fee70685e10a0e0fea519cf871c0917b600d848b0dc2264488b850107d64f0c09e85ed0c0527be2d58f871c0a38342d38e0911f227ba510cc371be527be70594c7224e32624ecc0531f09272629289ee8ddb064c04046ad8aae276477b44f7a5e2389a260c293092613dc0dc42a38dda3282112cd6f0bb235b20bece0702fa01846f9817d054603741128d6513921ab45ea84c09393089470244c180961e7a151c17d00c237cc2d58d95044a05f44348e131c0a378428282a300960c3414984c08547381428282a328712086282879e898309d486a87af09161f8c4e4422582fa01846f98e1302fa08943bc85ab098209bc9bb85091b5e0a8e4108712844b05f40308df3044a019c0be422582fa16ac6ca82a3044a3594706824f0a12201c389c5ad1c2113062ef8a22854701847018e45195237c43bc8b8d1c7e084c15142258b5a05f42d58061000e384c2608df301ae134c3bc8e111c1a035c37c8225298e348c25e8b92898313045108712946338444038e0c945f311c515d1831c11271625e88588f771eec6f1448f9c9a31646558e53091e393a434c92327d11d8e3b180fc85470a4c3c1417d8b5a381c7c38bd51c0a27145158d650a7616ac70985051c22383437c8c131c1e23e464c817110d20c2c143828905460b440be8713160527167098f871c0a14146ca8de1138a359412789690f5e1dcc78188f9193127166f08e111f0e381447c921d1932311c4388045138a348a515c0131ebd28a605f8034944f124c8d84a2592d2392a4d9c9b31c25288e9eb8e389443004c8554a1f855219aa50ed1ad0c0d285e0b68f5102c914de29b80550b2e10cc85a44498b26166426784488f9350b4a29437181c212241b89452841f0bfc10787c9056609a478d494d83ca19da43fc87f24d11ace161894c88871acc2214a1589263c3a509c00f28e1267e2f0899e93eb036c4fa49cdaada019c1ce47758a164dac3ba8f0290d33c0c4348eba8857012c2154837939a20da508c30d11424cb2507c0db13fd2836208949e9153037c45440d5800a128c81e806d08e20e8c1b981a10a3e150c06a4a0b89de057a504c0db094655c49c1847106e6147c263859e8b1316542c085890891266e4bd899a940f127493f44e38912121c27183d10ab64b3a500d45323023e824ffc0551d95254e00a82d706be46d459a89530226131c09b49fda98649d24fdc46505ea095a4fcc0131ec127de264814083ef194494982d7104e07da4fac4cd091127ce264859e830f0ad40c349f1808a322a0a3c405226e051c2cb856893df01541c683e893db1294253920d071a14941f449d3861a274a4f5c5091e05279e24a91928e671ccc14449e5886652124f1cd9d1ab2228445149e1800e277e3bc94bc93bb101481e41078936041a4edc0430fd911ee40b847a93af10142728147074927562848c1293a71424459439f873e11ea032c051250249e4032851093a310141d249cda166095a2dac5b5208d0d5e29694531f4213ac02b849f06ae27324e7c055071a) (ReplayFast.packedGroup 6 0x1cf6a068de28e7341c46714721a2f63d2420294830a222442378c0df1ee503960a389dd22f63d2420286ad2906156c37887910706039207bc0f719990a56272917b1e92101435682951242520a360c0f712f91afe02b94bc853316ac14c46a18b4637e21a5c53124ca16ac2d6834a80d701ac715467b9c96176c71e46358b52387a319c0411179111e900844723e117be24589d081a7034c95c832a8bdb21a4194456f8006001493e40a5814a51c2283c5a91c9513be2858f02807336546f0803919b1053e3b88ed9029d136e707949d1be513065ea832881df0964aa74039807203bc5ea88e51c090c3e3958541017503be01c830f01de01444548293049e359413a804711c510be2518f0881df0c3c0778a13085e0fc2077c30f0072130402884db245a14046f98e070526124c8f1886b0fe21d6c3c68ed101de4c8494b8c4689b70a4c0288e071c2637cc2499273285e01846b284db285e1faa26dc2930eb61ec407891cf02de0c2ca5889908983101c1d28e131c0e122c8d7829324e6359405294b91ee5123616089c488fb55fc0784467880e43d2217c0a514250fc619f8df2871b1afc77143798c72110219ed0372afe4e82187c039193216ac4c78978830f25e464c414f9df6053a02fc3ab0e7e1f4c012805f2305053e1868509238a053c13b40b7875607a405b414f830e053a05bc041016d0abe00a8f8c853316b44bd429589ca1b8435640b7816e10ba0abc405253900e66f08d95007233640ab8df300c2381c06f80db1aca348c02382990e25055e66c81571c0a16ac109c6351c19055e66c8007297a055c70540a5800e43cc20380a507cd055e2d585ad1c224ba44b289012871042625e88448073365401c8cd91c0a0a4c02481091be6055c00a800f0002348c62387e50faa152c47b848b09260d748258e0682af169c01c8cd91c0a04240ab85ad1be601242d58e0d1326267c28084e31c15055e2d68e07021237cc02482931c22238461b8d231c160abc2d58e0d0bc217b2084c0490526042400a800f0002348c62387e50532152c708848b074a16a41f58294821304246238fc702ae381c3898109188e527470785a71c12012414988e11a461bec70585dd0eca21ea0abc5a700920a4c0ab84e50b5638342f0881f0ba21e0c32a83eb03b6084415a860722c207620abc2931c1617743c194c70f3e013c2838d648213012414988b51b5500e666c829302ae37cc01c8003002a003c93e8d23188e381c0908493254a21aa01cc5a71be60a4c1e38e09061e311ca388c99067a53cc8bc8213091613ac77787570f121f440db8399072e076c1f583a72a1655a401c81090142076219ec5ad1be651c4703833d0926326402082931c220a6469185ab055e0de402b8d651dde1d5c3c487d103721c841cc4379a7fe13041a582110a622ae409e42af9c2237cc70384931c120abc70784af0d261a9c5da82b50f690cf664c8e0b298e0fdc49d430f85263dbc892888307d6122c89b8e0682af0a4c66c830f000652f40ab8c99298e0104439430f9b5651c464c8041052622d46238fc700ae3594149871319320c3c20283a509163bbc3ab87590f12213c0dc9007042217ba187ce0b298e19ec3c142958ade3832109ce050ed6359208cc3ef061e545a06ac5ad012f019c1098d9501aa025c06f8d65009616ac3198e5681ab16ac70680670232084c2d5833d0b4e03546ca8295012e037c6b280130bc20de474c8e7305260e349668eaa871b001c00d86e1091611f436592f506964f0c2c58fcb19790de604b85e11b2a24041f8433d84260e3404b429580ce084c2d58d95012e037c6b2804b0b4e0a5463489c11d2d0a560338213012e037c6b2804b0b5636542d3833d06f2178448040d5812e019c10980df1aca04642d582950b4e0e34437887508ce4b1409491e5011612347538e971d4a32e434980d4891b0fc403381190426025c1c688750252178447e8e1087e3019c10980db1a450e3603385ab1b2a036c959838c852b019c08c82130b56365404b80df1aca012c14a85a710ea04a419e88e106f331b44e08e98867b036c236833d1846236c6a24295812e084c03385ab078e4d8406f8994842737842d580670232025c1098ec313f235946ca8e0d193217841bc85e11c2252741f88e0f0df60a5447e8d228427019c08c80971b2a136c6b28e0d188e17842468df3079e32642d382131c1112362f0806711f20fc42d388751c12123470743f19932012ca638e0b0ae60fc43a38ec489b727e403341199bc2365404b83c700ce046406d8bd5071b38444808d22823316ac04b89231b2a169c3f488671c22384c70681191aca093c3604119823238221bcc3cf1be5046690e811884273b0c08cc8db188d03560b88ac8812f025c702806700aa16ac6ca80d50a561dac4e6956d0b4e48b41f4834b0232383c6ef8d61124a325208cc0db1c1e38446918df31c12405439e87a881ab378403383791bc2019c06a8d9502320d7c2d5838d1c96084c14a87eb0f620f0c6b9438d871a136c76c898f0fd1136e14a9015078634221c6c98f0fd61ec480a8d328233365406a80670b56015400992790a2a147c4e79487098e046415a898f11dd03566f0806701aa0de66ca85ab1c22263c06f87eb0f620e3206acde11b2a019c06a8e108427177c72140d586be16ac06a82131c92)) (q (ReplayFast.packedGroup 6 0x2443480df08c922066f9886b007e0114322486b8cea244a3a7c0df0b0d19164ef8e0480bf311c6f0805f0e9d183e64e874b1935017e1c78c99135e381402f8e11057e183c70389210926051470485a31c1a224466c805510d61ec48198eed1aca0c2c2988fcc8c1f0afc64c852b0ed6359402188a10d8e1e5c3d78297208e3bb47078e090616168c90088d680bf26bc702838f0b5216947068e0903ca3d8c1d583931a46382c4d98e0709fa35544a8864500be183c44049b38a5627d24d7c04507de0004890857306ba122c37e4831947220c23a7cc990e9e2f54abe8e048fff0af43ff48a99c0e384ca0b8e048e9f1d3c6f088a90e561e5c4d089ad929638424d0c329133f16a44c748a9807e010c4548d648e9f37844cf80011c0e384c4e984930e9e35924cfc041007e267c7038cd9286a263a4cfc5a10fa6267c3fc803f07d64cc4703405f83ca017a4cfc399132b124c70344658b0e0ca212bc83708ca095a4c9cc9d1c5a37945088d6893171d5c777438b871635b46508f2d1c7d0cee1c1833b2651261e0e089291f4a00d24bec52d246524c64988df492f713348a092130d1d25e607b832892ef16a46a5496581760ca24b0d1110f2d257e10681c0924f38bc2ed8e3691e31dc422885de919339242ed8e3a8f6700fc0b580f684c3249c47a422784c2089c0d8874515fe1eca04ec8f11dd251c4866809d1191256e130822703620e048e6820c92b323bc6f049539c160fb451746f58e161bd249fccf910e2351a3dcce011a421ee46b1493da7f2330a49dd1ab038123c622888f0925746b40e048f1a19a2324478922c9247065400881129243381c6f9808d1a4524760308d2686e7383c66c8e0b1be60dcc64c49159932226c66c49119c2e177471746f58dea1b4a286c1c70a1a16a42994909847a0674054490192023812477ccd91c22326415f88ee920333647068e0b0c2637ca47bc419043e49148c5860728b60832477c041136d062e0c5826a91d7223446d48e39c16177470248e192b2384246dce071c0a1e4c05e422f9c16383466c822f1c11235e70588871c1923162ca89c89187013420895008a4b20946984441a53a0ff4292844124c922f6134820c831710640c545258b261494382904e8f9746b43e541cb839a072c15a822b06e9217e1bb885f078522de4468d22846b176c11a4231994608c463948b5850a51b4143489f9a46383c7048e07284a38422c3d4e10b0e359a05dc8b70176336a449c1c5038625243a2816a9107080c1de800b2a2101ce10180728503235c14048098f2e1ebc4c343df901225ac41181db03860704145821107bd21ee2d594448c6f037431b4867808a23120d5c467035505ee1c0817a8aeb002c2ba484f80aa27b2422c045125507d60f981f481ef202c07b421384264a3a41fc59d13f520e64d58db68123101c048482f801628a2405c04712f91cbe025895e851b166c14646c1801644620d4c58303511ab644f803881ab035401c4097812e00e2033c0670071073e06d81ce8d4b036c41f46378642224a27ccf410ff6402a225c0612ab10dce2488ee080db2774251806d06e611c4288815f09f249421f1c40527160e92080c2bf020109062828c128073365401c8cd88427497c9098240807316ac01c41f7809e4aec90f4187a85e0ca201cc2130072061c22581f707c638122adc91d1a450f8e1af91b501c2348c7068e131aca0b5c4a99559252651644588c990516047c3ac926c83ef1c4c22581f70072061c702898f0cda03cc31b852d00ae514c48b848b25ae0f8a225c1f70072061c22586a51d4216b42ad46a5889619b4702855b871e038429594f322f20f44691855b2526198c967444b9c0a16b407080f30a5649f4a799179140200fc2458443a67a0aea0fbc4431c0a061c01c80e11be6348c0fb895288871c4c01c81870886381433680f30c6e14b402b8a01122e0f8c87c844b1be518de4c786ac8887110c2d68e730c6e3a12221c66d1c0a18dc6f9418799b216ac36081871c0d097e1f58a2e830f16ac2d68cd91c22097c01c81870d4a38340308d2305ae0a24397898f1c2635943f5805708861e34484472f861626ca352ce11131e285212fc039030e202c0868d65008e061c03080391e5604347068d23002a0b5c94988270b4e0a2c70488b5188e55640fc8c99284605fc352824504be382c180872f1e360aca405c10d1016207e0238d64901738443f68efb04a6428c245832925d20d72403c3290bbf37f42ef8e029007011c6b147b5a81634923d4c9151c3d13ee69985db1a5510c64e38c48830f33642d585a70b5a061c2188e071c2638344758e04830f10c46f98e11131e384c0c3898f0f51061e27d81868f531f3441a83291c1a53147048e0b0df2186c0478562886316ac21886c184263812218c5ab0b4e10c401c810d0d5b25846b244319c1210c497586e11be616f677b843d0d5910c621892eb052a37ca218c039021a4bac6f984fb080a16b46238e0f0d8238440f48803135a1a4c4158211107216f21c4c3890a8506ae06f80570a5a202c87a84310896100ca8481ab06f6061233fc2970cfd1e7e64d85e11945039627280e48e3b1b5c38e47719bf6176c70147659942176c654435180a20d441f383e9086249d23a3c9af1c291c864ad8df481cb1c840724569893e14ac4bb82ed0ad1) (ReplayFast.packedGroup 6 0x5cc64c8d650086209469183371c0e283c4ac89b313410cde6f9810100ba01843d189150b41040625f810102e6161c412838f00ba32647028d23066e036c26d84411c16219c4428501057e27d470844419aca1bec1278e13102a1dbc27743379aca38143c98e06820305cc2c388251a460cdc0b9805d1be6238c64c8e0517aa35942f283ef0bc238342d18e090882036c2d48e110202383c1ae86e10916269c8e444419be6381c27e8766866f05cc2c388251a4605cc2c3805d1be632647028d6507de0cdc70380db088213dc705867121423f0227bcdf307de0cdc70380db038e13dc35285af09c63dec280821126d6429c78244f78bca16a42d18e111c12040417993ce8883359412787751c250cde2498e6282e7017419b84f71e2e1534220805711024bac0b985648a9b017427b835f1e2e2482292c5df00c24fb2283c91d1a4113de19b84bf9932381402285e11c1a16a41c544ad84063dec7a983bd108640bc39b95a68883326466c8d230082110219bc33700ba3c5c45b44a99f4a4bca19bc7eb066e02ec000433780ba223419b90f711b50cde02e83371e2e16844468d2118f6226c66187a321ee2472220c2bd136d0cde02e85a1066e43dc48a43379be6183c2d087d31c0e0cdc70243df906204f21dcc58721ee02ea1adcc23186621c460a405d80ba311a151c3a7201d08961ce949d06f1078e43a85b080d712941e2405f8ef20d6a02ecde100d6017402f8df303c60a8c1bc835b044a23ba1c5c72b0f2e26b2112c3790b52110470780f706521ce427b867f04490de60a3839d0ad253ca1adc4051e9245ec1d284ad09d2166c7a186e7078a0f841bc8ef68547017c035805d1be6078c1518c99008627347078297017a381c15e854c854727343bc88250e361cac3a9879712960a8c7238d31194e38ac14b8871092a3bbc6b942a38e361d4c2d48e0b0652221c27b82a306b6246c720435b810616a449f8d8683c7078c05d872b0f2e252c05d8e051c2216a42c68e0c83c7017c0358df30d6e078c707872b0f2e252c3d7871b0ea6209414b8ff7056a0d6c6b38c9b1a4a387c77781cf092a38521adc72b0f5e3fdc15a82970f2e252c38d875300021fec412838b0b1a0d6a0e7c011039d0e2e6988d73194e40347778e2b0916036c42b435b8b5234b46b78011201a073c71341e38e561e5c4a5882510e2349429285a9128d03f623880570a5a224c1ec8fbb0ace05aa02ecde100d6017c1dc803f01fa37cc440805d03c624f4170835b19520104674435b81ee00fc440835b008232843b283df110a328c15f869c86b73384938814b110a337415f852d13ea339a170d0551949017603581c701e60af413983d9038625240ed959d211a07341bd83810f2e1e54170873f1db23fdc65281210046017450c41e386b60a5c1c58a431a1213ec6998d2b0fce1b5c0a588111a4e078c32d438b852e283c4388993092a0e2c0a58ca9008635d20a5c5db0296279a1adce49097e32920f1c48b2aad064621a9171246620fc41b40fd877201ac05d94e10b0e020c4388e0f08060af47fb80fd0f6226143f540fd857a3fdc09087ab0ebe3ad49f980fd1d6607342b8835b03c61e940c844038e4634921dcc06b0772100c2548e13104a1cac3d78e0f1146141c14b88d11c161afc127450780aa2204695829713fe0f0c9aa44bf9a5e27fc438935313a635c2254c05f100d100e2f683b98e561e5c035805f08060ee44a585070e561e5c4a588a30b5238f21dcc2390771100e39587971296141c395879712960ca42f18634877337fc14b86c70c7d08e62028f4907c645ec1d284bf078908c641e8d2a840f3854692894d1c2d01ae6f084a900d6071c10386450e0a00fc8cc9241080608c43848cd9109e23141d18409234a0ee433486650b5e3d1c15482a7086a48cc361862d047a08e2384c041193108c611886bb92863592118c5a90cda49942128709010601041188ca10d7620a46514709827216a430f92eb11191c1603586751c2216a446b46458d6e191234bc7931ac9191633a8e110b5220ea2d8c4a3293a40f41d180db073a3e7423091fd084249dc31585990cca135434b83c48a4f1b4c1638166840f12a4103806d040e12a403585b1193200fc02087050c8a099429392708e0b010c6b246458086010401f8e070c8a384c66c861f0a4e16dc70646458c8a0af43aa87268c8b010c020861f817a33622d8c06b0cea0ca413285a90cf5081e254806b040e128ca4e903d01be036c06785870cd62094395828b1a6634243d783c2840f1adc0358eb7095200043fd87e51c16081c6548c9d1396326a103ce131c0e081c7024527a3320ff420192330a4e102490691a502bd12a602f8df2894b165427685390c5501ae6f0805f0e9e37cc0358645193101ae64c88750036122c0e380010cea1fec03584a5215a16bc207920d14661c1418591f10a0214a423a88b31ad1129600d84a5094e21d424586e10b5212a430f8e2a80d721d400d848b0b62417c42a870d00d5187e384861f08e91c369068a3308ea0c2c28088d123e20a2c386888e8e9f1d3c64c4881880a46623a7c05f110237cc32280010cea1fac45088690b521ea231ac63510d11916022864513ba1d3ca4e4645807e1912450c9dd080a45ec7a483a5078a129c2cb845b2b25220602f88810b4637cc7c08a6513ba))) (q (q (ReplayFast.packedGroup 6 0xa2c42b848b2a9256a414a80cb9c1e061c708402d80461894150851b053a0a2c07088570936024420b9549038e039c01680f310ba046c0c5833b10920e1c8d58411019602020c5c0e110ae122c75b8e0f0ab6061e45d8e088237189414e82a101c2215c1c4954481cf062c47b402d805a038401186250516215c24580912a92039c1ec811b0287314c62a8c4d2aa622ea073ceb701ce046e7028d651a46012c2a540e798a6315c627935d0fcd00b601186250516038442b848b0122071c073802d1c0a311c691929f0a95039e312829d0542038442b849b082e477c1c391ab03821a54208886d07b900b62d2807080470384011809d2a5a00b47618d651c2633640238186805b552401181c701ce00b46f984d9141e014407094712a921894150851b0a9a0dfc1698ff504aa081426584c70ac249d4195807b08d24a8a016c1c70046039caa4809d01c254b427b85011c1e311c6b28d231c26382c7088121285e0ca445788a30586050c3b140238046552408d82db034a491488d821f03fe0a84112851b067600b20d2c02302363de401f81c71be606947028d651c26554470541a585b6038483b833b0ae206f413c411b81c2008c76191b52a92071c08d92452236087c0ed820303f607fc15083870a36069428184f7063a14842d79053123e1c2c1b48f350d9a18b436e807f007e072e45f81ca834b446c150924503fe07ec1c382032a9216a48ef8641051a26f208dc0e100463b0caa4811b09ee14046f98e051c164a7c7e0411baa9203840118ec30ad20c547028e0f1c164a7c897402381c207ac83b95490236491410f82f9004605cc19d91b5070e09a4133860725ba106c209800328ae411426381a48047046c92282f903b607ac10f821301c241dcaa481c709ee008c00b8f8f007e1c7c75a81cd056a0a2418e82ef070e09a430240238236491417c81db043e03840f59077009a0f4c96e831d016a414c15a81cd0f2e1cfc62380231a45046e10980e103d641dcaa4811b1be60cec2a684d886770384169831d0511046eaa4821301c207ac83b851b038e13dc28b8521123e1674261811b083a37cc2a284d906760704a0c80808a8b038483b851b2a92071c026807f067613667078c471c12471c708433b8b46189483982050bad07ae10995490c82140c26584c70676491488d821f25b60be415081370a3653ac04087db03d50cee75b833b2a92084c28181730b462402109c0e1289a084c83b91df23560e1c2a29053056a136492281db04d237cc34681cd0c0e497c3cb83eb20911516070821320ee51348ef83872356552426c924504d2099caa7860508360bbca2b44d98b4a16a49b0833b867637ca109c2db289a55240e38641098a1324109905305d60b5415091ab070e0f4c28d80171f1e136492292db04ce020226cceb711b9084e2d2944d038e084c1bf85a9041a21a49228315067716843e989531c090c566fa8d630a8a2552048c0e10121092e193838104250246048885681cf0384a38952d289a1694073821305d60b8c15083d3002d084e19382a10675039e028837b05aa039c28d8213098a49d41d983e4818f55248ab80e11d86092ca2b944d0b1a46ac06382eb05420892063c31509b20e1c0638f368b1b038416a8100805b038476191b50c82140c26584c705a600b496d808084f3414c91282cb044906f61658279037915c60709077050a0a741124569a89a038483b91df04491536312829d2a8915260ed8934851b0a348ff451ba4461f22281c4f72b56190227bd45325622802239d4eb1eb205dc060838688b30384144882709b21b2221bc04d1d9a038475f954928a6515c95891310aba2804aa594ea82f305e4026807d086e1074a29845902a3054405743d3809a46ac1e98386886f4abc21b8f370a923d6221bc0e10c8250b496791310101102620b8521208a150c46a43d98c4a0a7415080e110ae126caa495450316283418e86ef208a1b420c7c7810f6e005c33c84cb0281058e3c0831b031e005a038c625053a0a8407088570936105c0268071070e46ac06081c125ba1edc12d8679028243e42c080ae80e347e431282a101c2215c24d837f20c60704038942d118619e432680770b5e039e16a84c9042501de11e84370e1e18b2038c897009a038442b849b02c60c6c1da807100ee039c33c9253015d0ed644b80e10636148c7b34389912e126c07082d3288e132c33c83b529350a5616a821309920946308841104e108961c391ab132d063e169905282e70134766410186360a22072c4990cb502e61d283a30776102202ec25100ba02e40c7810102e6326414a822501ca159214acd650086382470383d9052a4bac2d48e11057e1a9c4db8e0f19b201549199241109e146a14ace091e9210148bd8295074a0e242d4848b094e38449d78e0e87b335941278e131e5a17bca17418fa8c2063a128c17308e5063e1018f7b1ea60ef481783d9031e19841284473993226046b243a98a12233219bcf530b4a0a2c7158e011ae626d465340b9866e04040b9805d1932359402188251a4602e47038a0f12b226cc4cf40b99aca32646f9849300c21e8c4ac8cd90cda169442981311c121fec3ea83f307ea0ea423a84730a0602e2277c2031ef63d4c49489871f4a0c0497044db888212fe9a48c96888303dc3d18061193a010c6b443378202) (ReplayFast.packedGroup 6 0x4034617414380523dac15a955303160a2c0a183291892314c6268c4f034a314424a87d90fce19cc1e586491032203c2dc900e826b04d4129c8e308c904d60c5828b00523dac15a82531892385c70e8c9b03ca411c24a81350f2e336c3ac8497273a350a129c25326c2179c194425380520c847b5829d0542071c38186370e160ba424b80bb107a382a0a1c0290642062c150828b0e06050c24a8c528457012c890420586da18da0fbc2a5050e418427a80ff0de61664ab7418f910612b20b2cff122721cec4f440cba46210e2014c0cb054a063c010826f02ca50048ea9589038a001c0ed821103ee00a410084db0e561fbc3cb87430ede073415a914b06160814030932f193a22cc9338f04840b325c6fb8e0313d6358a0fbc0cb2802008419f8df30196059415281c52b1247540c781f71932384c6b2942f13010596065802102ca08ac1028e06828b311c0a28e088457032c010818f1be608064f0940082cb032c1529403031e00840e3816528e247540e280d903b6495c18381ad279217548d78507067e06f66fb8c450cee38020b2c1c701960a940e18141038a05944ad8201229642341bd90b0819706f40c7809d0042032c132822b294e062c129818e8457063c9ee81bd831e0084065818b045606f4a53898f04a7092c6f942518ba61e8a126c0dd121d08ae7078e130316032c132826f092a382c609822b0a124de2115c0eb051608aa0dec881037a0642065c18b031e032c22893dd0042529c6f98e13285e0902065c0cb0042063c7038061049a27846f9424d8042032c703826f1c1e384c9bc942f13a9032e065818f0f46062c010824d0b52168c12894a71be6383c64c8e131c22336443f80411aca094c78b8d2284a345ec2028915074e0e9441593870c5e383c70890251c110936065818f0f4624542b285a08197032c2d485a309b1092e4c893cf0652140422740cb9be6063c11c818b049615940c789ff01961fa41948efb05c2402c24a85010f66050414581628497063c2d4818b0b4608e4125867b124e232427d8495284a439c43b424b838e1684395803f0012005c9198501146909069e792831321067e13e827b06e905162498144832310142de83a51f4e0eba053c191246645c40cf8553014e14da115c1c303b605041404169874205a41d24213a34a4b420fbcf09235e20140188f90837b015c1f1840510aa1de41d284e91bba48e20c7ce05031e06f40fb820580c250020fbc18f037a00841378e2d03ee503ca008e25125a4cba0fbc021031e06f464e83ef03ee122c8e58ff11c5a0a9413794012b120714997853b227a05c42858aea83ef1cd40dec1bd1be502a602680bf001608f405441eb853a4612054c0a903324b720e8c29d0402070a0dec02104de06f4a008e0717aa38143c99378837b063c70241a59826314a0c7c18b17aa384c1208e0e831700847034165854a56240d6837d237e092c8a54141838a1d140e140cb92920d0c011d18d231e0e92010c023004205e4065810f81c20c8485c852f212a1dec8c6818a819700844b980cb17aa37cc702802311163262065c02102f2008c0708857231a032c296835700ae1bc47d0895d02ca43e408794ce8197189414e802102f2008c0708857231a127c0c781410042063c0fb8bd50c4a0a2c0bc802301c2215c8c6848b2a92486c0d280cb0c4a0a740708857093e05e40e8418f81c2215caa486250516122c0b18e0e828313940a081bd03d6063a0fbc625053a038442b849f0b1a46b41d7840f13ee0f720f5c31b00e107463e588550636063c0a041a58c4a0a740708857093e06f40a0840f075e06948d641bd90e2189414e80e110ae126c24f8479099625742cf831b081e46b41d741a5912e0b4c08b418f81c209343bd818b80a625720c3c0450ce20b147e041798542487a010cd650042189414580e110ae122c0118178830732d445d8cbc82f3031c64c41639c2603ac705411b9ad622ec6b940eb8dae176c91b87e6818f262c4ed40219aca008c010954901c232646f98e0f113a12649d092f50eae381430c87a319b101c61c391ad132d00866b28df3188e0084aa48e0e8043008c64c80430fda1d5c395879710021f540b8849922ce4e84076828b00421962016ccaf1afa34e40758c5c804703840e38023009e00b442b84170c4a126c150829d00e2089444b831b02da148c2a188d50b3d01c6312829d0542038442b849b082e01c40b1838723560704133818e80e3039c1988625053a0a840389545141a0ed4147402daa92008c0bc802d22ae031c27b852d0236491488d81db03fe0a84112831b20a60ad45ea867282f30c8485c852f212a4abc95883f8805b008caa481c7005a0c4443881f702c615340a8c4d91be500b60118781038e005c016809d248a076c0a88bd51a461c547084151a2360a8492282f9043e02743c0858d0b5210dc22c8473070e148c0e88413018240ec21c8150805b008caa4802d09ee14b408dceb70b421f4c7028e0f1be6024682c8e0a805b55240e380230f02005ca26858d235610dc239852d0a3211641f5841d056a030c79b817702f215341158df31d661e5c3e98a2e8047008c312829d0542038442b849b2a9200b47618457044a46d40c1811b0122102418e86d08237038416991b709960942048c023012200b422b8eb70c4a0a8414e822501c2)) (q (ReplayFast.packedGroup 6 0x3ec0a18021294e07442c380010faa0ca43cf8a370dfa0e5c62483ab1c2d07460c580fb02860084a5380291ed63b7419082b503a254547f885270a0226443cf8a3706aa25ba0e8c02901f60084a5392c30425050e2d18037028649140ed911b053a0a84145821f005203ec01094a7038e418c1bf863d04ce28742d483eb046206f496e803f1c0a1ff409f41bd9ed63cdc15a816f039a1e3c07841438b4600a42d480fb0042529c0e382311932050c0c685871c0a1bf409f418d81ba06c20a1c0bb1c0a1bf46f9411b853a1b6a07dc029006e008407d840513c205a40a08f430dce53b48d6855681f700dc0e3811b01f651840a185ae824738547158e291c46048c45d4143806e03eca30811b005200840a180d901ba4f94045817d063a1c2c36986cd1e8605a430081c103b6227a07dc1c7006e039c08d80fb037a00a40ee8587040e0744702818d01b2095483b87ca831b384400087fb0e3e1d7c395885b0f2e063434b4207837a046c0e385ae831b17843bf818d282107760de81c7006e039c08d8029004203747b58edd03620ad4a8a86e702d218040e081db039a24543cb40fb837a071c01b80e70042385407d8c9c837b071c01b80e70236008470381bd1c0a161c00087fb1aca403470741bd805200dc0e380dd1ed60c840d88141056a02ec00089350ff6076c0e08217235a1b7c38585010d9a11d4300901083630c8483b91c300a606920bec1eb00e246b418b82a10dd20d320a1c1eb20ee01c418e870b29da0a1c14486cd1e860da40a1853509d215ec1d286dd0c59050e7a184e5243a14a421d85430c5a17ec1d04141853a46fc142411b806e16a41358e051c1a218464c407b83d641dc03d8070806f071c0108029006e046c0a1814102fa0a942d78f5303160084a0091d501b2141c03081db037905f615285a5051a05f40d64143823600a401b8021038e050c1f8940082fb0a948ed82cd0d3624cc33393c709d61b143474141854a11ac0e281c3028206c4113817c8287168c2d482a508d607140e181dd03fe09e208dc021040e529c01b8029023604340c5814325d609046f94143a94e050c71c8dfd1ade3bac6514213988e38246f987411a45081e01b80290236043401093dd1c1a381c0a1ce0b1aca326402185fe823716a410380290b4600dc0868021038e529c0a881eb04260a2c1508143044a136c08d87ed1df611d4280923306e508c67158e231c52312c2e08df6840f062c01b80290b524f742d1810d0042071c1188213051632647088e0f1c12081c6b242318b5232646238e0f1c12359424a81e50086031c44f95551269081e0b8849508fa401a0eec1c5038606b41c0908c823735a40638c9c806f071c0148037023616941528f4d038a070c0e881db04f246ac18e914b056a07343cb8e0504f61caa08dc0370b46046c01094a726c216843e98e051be63c9c705411b831600a401b85a303ba046c6b28e0526c21e4a0eec5a5006d063e1018575001613ba039c073031d069683b8f6b1dba0c84268829d06d60ba208dc5a302f20a0203dc31d05aa0a2201bc02904de071c08d94031e9a0a940c581a526c2081c0f5940123aa071400380d903b608c413c91ab063a452c27a81810466253c499907503ba01ec03a839b006d01ee03d8259074108ce03085770e2a3802118c207023647540ed82a5038a07ac0148f4d026a50848b485870505081e0d2936102360a9401082310466387c70b8c49040e4a1c3aa4233834a046c0c580291e9a0a940e3940123aa07140d681db04220c1c499848b1c1654ac0308d631ad608fc6b742319c0a06949b0811b031600a41529215004209bc0e3940123aa06b48ed82cd060e24cc33386e30d8a1a3cac392df09d6557c1d083eb26e24de20d2c11b054a00a47a68021038e16a40d281eb23aa07140fd827923560c74385914b1ff61b341b4855505290696702811b031609bca0081a5005216a47a6940123aa03640ed82331c221acc118423398aa30bc1198c1e852b3fec29a85970af650f2146c2a5026a50840f591d5038a06c48b491cb0cce452c34c868111e612aa141c93922950a067b58321212e18da13ecdff0be2358a09fd52b1ac5046e014811b1dba00847038e05027e1fac7a0827b80963592109c1eb038a070c1098279a11a1d141bd90b10505084e8d5821b028508160ed823e834b012c9bc4135863a0b54141411b80520a2c150829d026a062c1098225063a069437a936104aa046c70e8e1f0b421fe424a8649214610a208dc02905420a7409a8213044a0c7437a9361040a06940c5828b0042046c129c04b04a5095618e82d310990816014829d026a0a841098225040a3daa129c5a10ff21efca5391068427094c10993610316381470785a10ff240346b2425384264d8409a80dd065200fc76080ba8427094c014829d0b52071c7b586370e160ba424b80bb11c60ca20d2c31d0e0e42020a1c31d0de904d64718134827f1cb42ee952b092a38ea09ac18b02860a2c09a8d670fd60ca43ad93931826125409f41358316050c09a829d05420a2c014874b06524a7c02583d3023635c46b182d50e0e170c10984b50d1d046e6b884950235050e4718143026a062c14e80291ed60ad402780dd0ce616840ed81e50ff20704719900b042a46ac280836b142d050e0a1818b1892554c2d087f918a6) (q (ReplayFast.packedGroup 6 0x49f48a880db07d6383c0778499279e0e6497287d3101103be87e888d26a101fe707807b004203e402e809100fe014414b80ef1c0e0ccc3d8907b01f716a470840ef80f6039601080f900ba4f746f9407f80a201fa048c02100f603e402e809d27ba0244a5380e501de23241208e2881df03e403d802100ba02749ee8091294e0a5c0b140e59c0637fc6fd814b1bed024670780f9012201ec010805d013a0a5c24c8162812301ec010805d27ba37fc47887c506be52aa03fd26f0a5618a41f4407b9c0a03ec03d94a7004200a402d807f0bca446c922821f05160bfc15683450122178c30483eb01ca03bc0928e2881df0e643ea875b01e21f44411865b045605d2072c02900fe087c04880fb01f220344ab863e812300a407d807b004201fc88d924505fe0ab41a294a70122087ca0f93ce812300a407d807b004201fc88d924501f20d4c17f82ad06860ce46fb8d211bfe304c13e8501009e035c0b5407f81f601eca5380e5012203ec03d94a70fce168476880ef1e4e01fa077c0fb0b4202442a08cd6812303ec03d94a7012203963a381250e41024607d807b01f21f9c4468ed1012238ec6ff8fe71c5102463f48ed90fce3b4414b8275061602446908df71826408413e407b80f603ec014805b004203bc2f2911b248a087c14582ff055a0ce41a281350bc61784304860507d604fc072899d066a3902072c49907321f543e8875b104603c407281750262336209fc80d066a24c209ace0f0052446c010924505fe0ab41a1821f01f61fac6f9849900024f3c01f90fe81df01ec07d813511c603ba09ace3b11ce3392077c5a10fa637cc82c807f8a82338203dc029009a03e407d8021038e04d488d9245043e423c17f82ad06860d1403d807f20c60fac70780ef12ae178430285a50c72390a077d11b0516087c1a9827312ae0ad43f585a10eb61f4c84480ee826b03e407d81350bba1c849b08e3b093216a42d18e3d275e244209ac0f908da00a444681351a5e4d4c42e413581f616843e987eb0eb603e414b8885056a0afc04880ef9c02073c69040e781ce03ba091c7c518261fa4185850110462d7207dce0501f600a407788e319b201244c140efa48a087c20c80ef226903ee07c80fb038e00a407388e311d503ee07c81c70052039c48188e3116d03e60108de081cf087c47d80e680f70134988407980f23b0a01bc385211e06b2014c02100ba3782010c021005200dc03d80c7854a031c10093f7000e5002063c2a50dc2199c7a6847f063a070c183888e80f700dc03d809d005201ec08680fb006e0084091813f03d604cc06394a709b6050c6908dff1ac6325c6fe89db02e21d5c77d80ed2062094407c889119ad031e0148037027e04cc0f5807b021a03ec01094a71bee110464e8d691a4e031c14581c5038646b40ed813505f638aa09fc02900f6043435d80fb005201ec0c58021294e04fc030803706920fac2a38501028253b41f091ad143a491c0e0413f81f600dc014807b021a0084137813f294e31146ff8d63097e325c27c94f102e2031c280875701da0a2c09085771a4253b4142811b056a46b49918934827f03ec0108df6824700a403d810d01f600dc010812303d604fca5384db1c0e050e030907700e20774a76413f81f637ca091c5a30b5203ec0a8411b81b2046a045c3870c7a287203dc0fb005200dc01081c7027e07aca53808b2236491414582a103f6080c038831d02f201ec091814300c209346fa8a3704a5050e14586df05121404a8a86d5028501ee03d80dd033d05e60148037027e022c922820303b604cc01085a9113d022e0148037027e04cc07d8021294e05f406e85070b0e000438d87fb0ea6022c19b90a31c0d022e0be80dd0b0e00a401b813f026603ec0108507000a001c04594a702f2068c03093a7193a0fbc70a41a3838e37dc6fa8a371c021ee4299832e82fb00a401b813f0266022c07d8021294e07ac0e3907700f601c418e94ed050e0a24280828b2a2a1b540a181a30b0e151c7034143a94e048c8958991272a3872099c1eb01b2095483b80708117050c2c38037027e07ac01485a301f600840d88005011605f418e870b0da61b3437385350b2a15fc09981a52a1506c601b813f03d600a4010907700e20c7438594ed05121b341b4836b0dce14d42bd862d0bfa07040d2c1db0395068e0f585a31ef646b412a8217040649147a980dd1ed606c40d29515000617f497982291f5a12c20cfc1eb22360a84038825500f61c1c03c82430346067a0bcc1eb00f6022c0be831d05aa1c1c36986cd0dce14d42ca85790d521a3a0a1c029006e04fc06e807b03d605e40388f6b06da09541b482b5038e06c40d280bb000615240e0920525e504fe07d8029006e00840a181d12236491414582a1053a076c0c594a7037a07f43e5831d0b4a081c09f80611c1e1b7c14485011de6545209fc13f1be9081e06e8f6b0dbe0ad42808961039906f607d8021294e062c01b81d122360a8410f9245038e418c13482670c0e0fac0de92dd007e00041a487fb1bfe15f46b141bd806e49140e3911b20c6099c07d8021294e00a401b924503b6446c145821f037907460a180fb0042529c70381d10b0e3814a95877f200a358a0e8c02903a2169401080fb0286381ca5381c701ba3dac76e83210362545405d8ff10a4e0776280854683a3) (ReplayFast.packedGroup 6 0x1dc01481c706be16bc010806f2a5a14ac1a880db093a120425a8e1119b2359448c8d2280df01dc014806f002e0274938867b262a011c33a406f8fd61ec43e68eb501f241bc012c0171c210086481802106be10d43a640219206014404e9281246610d48b8835f0a56147c28a8511093a057c34f81ad22860aa400283d3015a0dfc03a895e802f01dc02e85a9002e00a404e80f9004200949ee806f1c0e37cc0468061092655649728240804b03e403b85a9002e00a404e826500f200946f9888d1a46112c703407980ee16a4014809d04ca03e400b888d2ab6348a010c0f900ee01742d48029002e03bc02880211d8602fc03c88cb0d321b040b1807c80f3017403b802900f23b0c04e8265010a22343f4850722ae0cfc6b1935101ea380a042c07700520274132808a80fb19a4154822506fe1c1c03e80e325ba04ac0dd882e80fb14c47f986d280f3101c78491af094e10544f28a3a802f382402e8077005216a40a8801700de4f7404e8c4703ca381c03c849325d6090203cd0fd0a1901be028814c802f005c704402580524f7403b4017802e01dc02e85a9005202741328151038e311c0f28079134a0ca42d087e70a661cfc40783ab120e00942df8493010a01bc6834079813a01e414585a904ca3c248d7808909160f142348f9102de115200bc05d038e00a403b809d00f20a9c15485a902a203e4236807d070e049c00b812f28e238dc71893a912c6337a0a8c05d00ee054401488cb02c616a404e80e51c0e124c975824a81cb039403b41638a561a0a0a8ce0900ba01dc01481c7013a01e40a893dd051616a4132808301f2058c6f98995120d058e03b85a900520274132888d0fd23b6413a94b706b505460148077013a16a413280f9120604bc4468d28825f071c02e802900ee027403c807d20c616a432382a7025e10bc1e0815103ca058c5b38a3f024205d469683931a5505d669f86311a79058e1d58df282a300a403b809d0b5209940a880f8829b54b43b5852b22a21a0c90183e908164d7c46786d30d961204372865d04fe1a3a093d141099a036c16f897b024e511a03ec2a7055201441bf82151276099c96e807d0a5a037c34189fc828747c41b39200826b03bc09a412580361b8429580bd094247c49af868709b903d618683a8817b1a6424e8664815700fc3cc800880ef01dc7024079838a04940d640778052017403b807901561b84922821f0b8e1812055c0bd005203e49b080ab1be6382c61b888d1c0e24044818d22815701740148077017a01e482f80f90042071c50680ab0b4a311c70882bf0cea01240258cd91aca187c1d688710242381c09784d305ce3cfa067d05f235624ec0e281fd0f7902f62d1807980ba00a403b81c702c601e40a68df31c163824a628e0d07da138466c80bd01ea033a05ece09188e254c1d588c680f3058c02e802900ee071c05e88e31be6382c1f680cf0286168407a8078817b1b8400d911b248a087c05e814b0c12156415482a703f612ac11285950e1647c43668ff30a69058e07c8029038e039c471816302ea23ac1174175805203e40e380e711c616a4470416380ba527406d88b6829b1b8488d9245043e048c30282a71179052e370801b043e5594302849d0c4641148f841238dc2491410f95650c0a07ec32540c98dc2491410f89990c0902f6370911b248a087c30282a70c7a0832055cf7b04063d4c81783bd20e6048a054c00b017e01340a68ed680ef01dc5ea85a100f3150466c40779c2600a402e807920be03e403b8bd5011602a488d82a90f960a2c02680211c0e37cc282849300c222a486a87f10616093c3a98199273e03c2054ce131c16381c8f98df28117240c45b407980ee00a402680f900ba01e404580ef017e002c07a80cf2236087c06482a925ba08940cc80ab087216541df925a8117013402e81c70116240c00880cf2236491415482a720c60dfc12d82670a9e0f4a045c0bd06a6348a03cc07717aa00a402e8079011602a4067408b80ba071c067911b248a0aa4153906306fe022c1f581439c1237cc2fa8c46819f382c5108e0680f301dc07c802900ba240c03c80bd06a6087c4ab8976817b382c7048df308ee311a03bc0f9005201740e380e70296417c03b85a5019e02f410187f4817b384c1c5804b1c0e311c7068e110b6e02f2067d03d0946033c1d18f2f0cc901de435805d038e039c82f814300ee00840258e07188e359405e85a510e20af409082e709a638440978f3e80ef283482f903d09460a3c06783a30cca287c2e780772a89052e07c805d0052052c5ea88ea829701e403540a981de446c10f82a90152089203cc0bf009a03bc87b814b00f2080c07a903d0946033c50f947f25b905464468c1e80d7527481e84a3082e037c208806b0745052e481857481eb240c87b80bf001601e494d80f50b65050e7bd91ab043e01340c780bf0016242209fc72521424f3a09ad1ad277a01c2092c69b24ad048e33085d681df07fc82e407384063d4c1de807306060c042eb958b007902e61fe83dd0171024618281be80ff0fac42f407b87460e9442b8f9d08c247f406d84212696120202ec07b004203e402e809d01224f7403f80ef294e048c71d8dff1c5239042ec82408247048c97582411c0d048e14b90fd024637da077c07f00f6008407c805d013a02449ee805108da))))) (q (q (q (ReplayFast.packedGroup 6 0x358c64b84bf13b63b644b48ddf01c201e42d181e11bf101d62ed801713ae01b403a8d991c76328414d818b262a010c43288b9091607848178e2e83173c5c87b81aa82fb017400b8d9d18ae380c4eb806d11920a6c03a87651c7e15b43198d7521ee49c20bac0db140d04ae39b92f280bb36d42d592eb02ea36d402e8067007204ac3d680d4825736d4043c5ab131d01766da85ab1b6a05d40438c47013a003c0f985a712e243bc0e1805d13ae10143bc85bd074a08a404fc663249101760f990ef001e027404f81351ff204ac0be80a1047650c41b590790866017424e801b131d05f60f9813521de003c0b181d9056e263a095c1f31ff204d42d690ef0b4e003c04e817d02c6076411d836f056e08a42928309025604742678593057612ac300866482fb003c05087a30a4a0d2c07140a1a5e608a42798fb8813f07cc87781c30b5a25c404e898f02fa00d62d381f3001e0ab4356830105ee45fc3d18777006a542c050809f09da4994516417d8ed614ac15684e30d5a0bdc8bf8359228a180436841518d5a0ab2043c1751b6a21f4043817d017e4fbc2d3815123aa070c16881910ca60a24829852482fb021c6da81f30b564fba0bcc1ef235a1f1c374915e826709547eb929306721f1a043cdb502ea311c43e809d001e07cc877815102665154795808725e6001c30080a107c905d66da8e0502e717843b04163a37e0b748d6415190fa46b4877414d856e0ab209ccf4f0ca5041e0838484825f168c6dd41279ff246b40e081c505521f1a055c0df293901fe236800c80c7178c072400d817e381c03485a90b46018c0938139012600347428e991d5e07842f187eb0f2617443c693d100ee396a006c0930b46003414983ff20f63a6c73e87af0a0a1fe42a088f508ea33d46a2848b10e20e9403f8d82801b04bc0498bd51c0a348c072800d01562082097c0930b460b0c5ea87111c11049e05f80171b2a168c7048069017e005c9ee85a90076018c07a812f0ef2049ca6390c3028b0b0c708412f83c2005ca5e94c7036a24543c5412783c2005ca6381b51dce1f9c7088d23285e0ffc7bc8e5c81eb001c01f81e101e9018e05f80170b46018c003803f1b2a564470480f58b2201e46f040638b56168c05f80170412381c03481270272024cac8814501ea318463785050bc6304c031900318d61e3443c81b681eb168c0348e07017e049c09c85a91c22051407a95910cee5374049812f0982024c022804b197e32ac9a0875c825f393c6a193d3196201e443889a281eb56440a694dd0cee03d47278cf127a604bc65841458b4656442d48e11028a053470280f58cee5374049815119fe39746a6804901e9054603185e31e821e4c024861e829b024c6308c6f11fe30520a2c093028a05440a68c610cee350a0a8cc6f0cee35320a6c2611a4505160b98871012653747278e5d085635e209cc025017d049e05f80171b2a049c03480bf27ba16a42d18e0b1c223824ac88c99227e27841ff84351bc23364097c04100f1049e05f8017007601a49ee8e13188e08d464c411b9fbe41340e240fb8b5636da07cc5a10ff2375c68e81550582206c23790a30caa1a447f58dd481eb036403c406980d237ca044c0171b42024c73a40699c0e03ec05f80690b52168c0128e09011203c61ff8de0811338240f0809300c202245ea80f1056a0a14145931309261e3481a807881e303947048061011250bc0498bd503c255ec0e6828b0e620a1c14284f506c21bac193805726cd039600b8d950126384a05fc5ab1b6901f62d58db280d316ac0348db500fa383c2d180bf004a388c24c829b0bd2024c2d18e9b1d2a26ec73e840d052248b205fc0170b52365424c809301f20a6c0f088511082172c75783eb0a02141491a8e8480fb37dc2d185ab0b5236d400b807d1b4101a62d58069002e37542d58069002e37342d585a30b5201a404280171b9212bc30680611b9e375c648869301ca055425b84b901e2370c05f8297137226c409c918925aa1ae41fa83f307de144a078c0171b9e375c349811b0d4603c47bc80f505160cf496a890b07de015c6e540f5a7ea14f2078cdcf0782310c1d58be281cb1a4c030877d0f3a0ad41458297050a370a042c0171b8901a62d485a301ca01a46d08e6900fb39ac07a8e7080d303942d185a91c1e12640938d95012601a48018eaf10a23a6a034c29b093216a4034885126263a143c5807d122901a614d84990b4618340428e7d00fa33d430c80410eae0d24439806901e1049e7078da70b52168c71180f98932214474840f58536024c24a81e110a243b42e58e790f123b9c41195770d62196a072c5a90b4616ac0728dc91b9a36446e28dcf1bae375414d8693231222ec96a850107920faca878dca81cb16a42d185ab1b22357c6e28dcf1bae3754648829b067902fe6e18d5f1b8a373c6eb8dd519220a5c19e408d8a561224a7984eb09aa164c176408b8a420452044d5771dce01da042ccb90b4632d203ec49100aa4bba03cc92f126901de0f095a10e2101d62038051073d01be91991710e024a0428f851524ea1274242824902bd017602a89cf0a2a1b62014c093004b005c6ca40218ea21e6c49a4017802e01dc0108029013a168c975402181f223842d2801781ca0e3c03b802901f2005c01282bf1c0e248403095590289005e07c801700ba) (ReplayFast.packedGroup 6 0x36ca4e88570012127c053859700b21e0420883a108d2020410d80330376021c795959a8067036c42b849f014e10441d0949d0b5609ac08d8781038600cc03a80b107a1021e156837d210902060e281c123160204099897e80b3036c42b849f014e165ca4e85ab00b2425429788a7010e07142b3918b1f76059c15682c7068a1b3a043c3d1088a3fc410b81630a4e3fcc0ad819928b101d606d808b0911018e000858e80bf3cac83b87c710fa00549498fd705ae508c84186530121017629594f322f2530c04a92af259e4ab428740198652000603a8173000216ac03a4001931e0064702800100ea019c3d6803880431aac082401981e238140008021010e03ec063801900c6348a00cc0f100ba006402f406380ba04240008e05010e043407d80f1013a018c43e85d320ee3cac3e391ad037e0a2c27e86bb0a95018e02e812100c603c40138d5d191a444c4ed411590fa169c0bc892a8213381c07dc001010e03c4702814701c214aca79917929da50040a092af256213aca3e91ad102e182205bc30d1c4100060008e0480ab070c0e2821d0f8d000605b8075010e0354078805511020274010805d00321aec6918de11aca37cc08180011c0e1f542d3825f22a1015607885ad013a00fc02a805d004233646918de11aca32647088189058222b44d48109084a12d49b48e06810f021c03a40b780ea381404380f102ae1dac94e834b07d616b40108d231be6384470387491c1d01d66da8063804a024c4c7800d01262f540318de112e6024c01080f1016e263c69185a300e902de049899e80c701740ef809300421e1499082bd0f123b6469987b512d20d7c68440278916006c6e4402180c602dc010802701f502de2f180b7020b03946da40b78b56018a053c0db1289018e03185e11c19018e0108e04804f005c03c8bd5004303c402e8019004e008420283a51e920e8405b83c500c617143c84063804e008407880a7080a0e941d080b7000e000c02e8019241a162415d8062816f03c4202859b0b2e10f422d879113ba564a031c65f07c1008601085ab022900860c88d95004236cc0138dbd014e0154028805d191a334c05b812e8043029c6ca805d004e00fc03181df1be60414010872b0f5e23a46f041058fda3bec7038d65144e384a053c02701e2017400c8115020a00443808a0f014d01f600b807c820b03c4a5e8df3022a04740ae806322e2041440f8cd8820b0414703415d822a16ac08a811d22e205741f3851507ca10b402e80630032034a0aec11d07ce045401391710a02018c02e80f7032236546da81df1aca32644598021049d047608a80f1081a168c1f58063023a1f5408fc6bb00010476515805c822b009c4c74091822604748528301012103d611d85f880771ba41564027807636d4013815d000e53cc245803f0b4e03c40a38df300ba0ec4704402782ba03d42d380271c0e37cc01f8e0900ba1c6c76880f10bca0eac1d8910505e5009e07880550072169c2d6803f000e000c031805d003210148bd8f49074a0f141d385971e46045408f921b0386076c013805c82bb1da40ae80f5002a00220aec0f111020fc207ac03b1b69018e07a8d95032e057413780f500c600a40c580d50975062e0318029017d018e0cb815d00ba21a42d5818b00c6537c31a419781ea065c01d876b034b019c6da4197931e0d7c006415d81ea05740cb898f02ba37844b9800c832f00ec3b5810d00ce36c20aec0f501e20574434873d1dba3dac96182cb0645057607a8d9517aa024c05f40f58322005407a8f76829b16ac0c840f5802e015c0a680f50b4612ea07ac01700ae05340cb8db100ba062c01f800301ea03c406b8019035a0a2c45288d1056a0c2c01b801b240248640ae8112806f06b401b82ad041a24a20cfd0ad081e28ca0cbc01700ae05340c5804f01ea03c406b907704aa043c00692c30f9616ba0a6c14d03aa05340f785a7000603d407880d7033e044c0cb91ad0f8e07141a286090c0a068e2d5915c833f05340278057000603d407880d700ba006409b953909e204740cb81c8829b015c00180f501e224a40e181c102c646b42d581d906c621a47eb814c83330c0418281c281eb03d40f88191802e36d20c7c0d71245062e3d08db681eb005c07a8db482fb0bdca2040f5870a0df400a82cf03b216ac438824481e34bac4718565007602fa05acff90f8624ea01dc0170075025604a92af090d02562438489256251f2034d045090d017602e802900d101e60498d9480d32f544c785a3133e01740e385af00ba01e402e8069002e365470480f11c2101a6034805d002e25cc6ca80951a46382470880f52ae611ec263925f091612744288e0e812b005c6ca80759c1238446b281e105f61aec023870119b101a603a838f00d2263a03cd42f01c901d603a800d131d01d603a886904ca4fbc4eb85de80eb017400b80750862241449885a90f5201e46b280df293a26742d187d707fe21443dd848b28a6189c92f407980f2018c71040799d6e16a43d484e5002e24142f180792a4a44d420c8e170776520c81e848b10a2387203cc5e3002e241464d83b913b63b644b487bb01c201e42d1894080eb01740be85db00ea313c62289dd047101d603a877106be358c0c580510e024334206922d2ab6488466b84251a4202d44018189012a1c7a0c5c0171b26)) (q (ReplayFast.packedGroup 6 0x36dc6df8027031a14040068cd3014a02dc1eb807a816f1f8477d900a814b371c64981191bb5026600f8f4d002e04347ea849700a636dc6df883919a61404006898900f707746ed4073802e01cc03d8fd51b6901ee92280dd20ee3dac2268f2b032101ce00b95631b69014e00f8edd1ed60bdc19080dd24021b4c36894ed095e1b9c37482b300e2014c0c2804f248a05b43e593d50b16287496d807305c6427c34594a3078213fa039c00d058d014e19080dd02d6059c029858b237200341718718803f0c8406e907f0a5e0254368401d81ba007404c907701ce043a00ecedd1ed60bdc190800d00f61b8437480ab014a1b9c08682b301ce01b4011818d081e18042938243087e007c0e0919f2a72334c07385af02ba01cc2e681fd0f96310c8cb82d306d605543e08a03003a2f62055c0170565029601483211ed61a243698501021a36dc37086e91dba0bdc15980e700da26ac076407b84161a24366406d82d20e942a8903e80d7055c073817280b3002c2b789cd014a0de2017c5a71b61002e01780590ca2378c017903d07d60164328800b015635949cc9512805f40f41f5805900da194400584a300d640bca4e83a301b6037c276846100f6359401780b701aa36da05bc0b70f563ad46a18e7d2616369205bc30d078609dc145856b036e27ca03dc3a307d61aac00b807a80d740f41f5805900da002c35584a300d6005ca4e83a301be13b403dc0bd1b6e00bc6af406ba07a0fac02c806d0ca2002c35584a31f0202dc3c0949d08224ed403583a30562359406d828f249a169418685830b0a01ec173802f1b6e15ac5db8b23177604ec3578acb03022ee2017c50b005d02de005903d07d6016403684b5094602dc067810b1072100c15e812b1b2e4cac624412b93e24c7c4e1410b821606f46db8d250ffe3122085c501090e037c6b2850b061a36dc3948d24819f40f402c806d00161aac06d84cb098e55c489882f50a72095c09a40b78ca2035203dc0bd012d01b600586ab00da01ea017c377005e1f8203dd38301be494400586ab09460e943158553094a0fac28081a10ca229947c08d6500f652cc2c395130d56378c05b824080f71aac2a985390afe0fac280846109be057c2e483c51f961cbc46983771bc602dc10081ba80b3002c355806c8017527402c800b094603841d1903d00f6035405ec4610b4e3fe41e290ef0b5a44f44a7866480f7128c1d180df00f6002c2cc84a480f7002c036405981ca3704005c0e51f020164a4e903d01b6002c0828031807243bc0f98ff90255002e25183a3076e0eec17e949d01b629947c0800b09aa00c42c285811f95016603d8059015b050466c407b80b2336403d84a32172359c023c047003101ee25194f3085e0e7202cc4a3217229947c089cd03c652744818651207a0e8c1f58461074e016403d80ad06fa36d42d585a704760f144a7859509da10e424080b30a02042c0ec81db10ea128c85c80bd1b0e360c40e8d84817b128c334828b10ea193c06780bd1a863a148be8c60819f128c72b8e552732394c3958178817b012c0d887e306ba38240bc8e0c815b0e8c06783c5015a4eea03dc4a3074640f42308903139a42e45328f810b5216b42d283c500f602f4056d1a50dca19a415383d280f70dfc1be8461078a08342ca81c10872108a02cc4a30ca2273443a942b2172359404b8db71a2a15cc6e84031a93a128c1ce887500f500be1868200801752741d183bb076e0164532903d0ca2450400590f70b520bf443a9045099210e42cf92e3015a157c0db802f006247bc332898703522364155425b824243943f641b78ab2157c335416fab2206da040c211010103b61f581bc803f3d0c00f407782de0d1c80880ec8003000403b4259800255f2129c001137103e600080f8827f000409f424b8002092a0c1c0010305094600085f4830f00040c3424d80020c4a124c0010fed09060008324847f00041c642398002241a11ac00111f908ce000871084630004422422f80022632115c0012521089e0008792844b0004338421b80020f3a0f3c00103cd0856000866e84270004352420980021742103c0011155080e00093ce840300049d941ff800217da0fdc001111107de000888483eb00043e741eb80021e1a0f2c00108dd07760008c1283a3000432a41cf800226420e6c0011035072e000896c8393000440a41bd80021c920ddc0010fd106d600087d8836300041ea41ad80021af20d5c0010c410666000861a832f1d64063418b8002259a0c4c0010fd502e605c903080e75184039404180820062043c2d5010d05e6419882b074a0e8c1f582a282e7000441c832882bb372c2138dd282b700049c0414786020bfc41741418002239206cc87d01b20b5c9498653051104e683081f505a21a1209ac00112c904be0f887c7235a1bfa091c001102642da08ec00112f1046e0008394821300043e641018072169c3708123026a003c0f98edf0d5a0dfc15b813907f503fe0a1813481fb3b9c07dc0010fcd03c600088dc818f00042d040b9800223b2058c0e10072169c0589061054a0d3c16882870cce19a419386eb01fd02c683082a5243e169c16c82d103ee07d4342409185ae4182045c87d03e6003c05090ee810f0374080408180021e0a03ac52d00ae037ca4e920b08ce03f202cd03d01721444264862a8067) (q (ReplayFast.packedGroup 6 0x2260418db480ff01fc01a407b810600ee2d38db4806b01cc01d8025006900ee01d80359c0e01ec01a4071800e03cc0f9857500e100d601a8de10112001c6da8df30016383c2d68ef903ed022606f800701e60e3c044828b052e36d46ca8e0f0b4e070c76f8e0903b6311c1e0959d02420eac973848b01d219ac0c08a1a8113001c6da85ad046a3842043c1b301a9020e0128073007601ee01a81b301aa36d2039c0351bc1018e0318db680c34a2407d4043857a01b201dc293000e0af40e8400780f650e40308007006a010c7268dc5002e022401d8da08087001c0c88d95006a378400381050a12010c186829312d249cc3d7848b0ee63c247818c988087001c02182271b4a36dc9e98093052601cc74340438322001e69180db1c0e001c69180db010e27840219438800f382c03d87611a46001c0c480d7023d001e041860d010e348c04a8cd9000e348c06d8067016a16b404385a727ba02641138e851cfa4f4c1298e828133348c2d380d7006a360c6bc940904a63622003c005000e0df416e823b01ea06749ee80c30166032c97b919b0b2a04dc08b409581b6019c76f81f327ba33640a380951275020e04c808727ba38140418d2301ae4a7c44340999a46035c4058886812b08ec05440879be6018403dcd2301b6381a039c18b0785000e00180350016038a038c971000a43bc0f984a880db0a4c0e8406b857e074201dc18b12d100d601a853f0076038403385ad0b4e21f44a787dd1c2212f405c81cb1c1e122c499403b9b6a1f7401d80dd00a71aec00c403b81ba359401d80350087089c702403b806a0374784848b039e03942848d64806b37cc070833e805f3ea49259452803f35740218c8c803b00a401a801d005e00a400f40358042071c01a80df0006007400f89be806b007401a876b00ce0d2c01d85ad253a49941ed93890a62071c029806b0eda1b42029c76b253a0fac001801d003e394469a8e5b23a6393201ac003003a035401a806d05320254029406d803a035401a8071043a01b476f8073055901b600e80d5006a071c0364073a43a1ab2036c003003a01b2038c01d01aa43bc01a81c7000601b600f848e80d7005401a8ff3063e0c6416781f10b5601b40ec8245243a3efc0c78195025a11242678185033500ee10b803a809f004c01c403b83de52a201ac01d043e491488d803b27e2462c0f78ff3006a0ab41bd81a3025d00d692281ef043e4fc4035401f9b6a007c0278071006a4a7470240718696025201ac071009e026410f821d00da007c001801d00e6169c76f85ad051600d403d407387d601b4039407180da007c0018e67069616b42d38086809f0264036801f21de013c038800307d64a7409e86090c0e399c6588e7b095e124c0b240718132169c00190ef00da02741a585ad00e2021a04ec01f1c09013e04c806d003e000c04e803b1cce013c73d4099803a035203dce671d0639f47428e7b0d26079a00fc3c7003e01ec04ac01d01aa169c370801b0532085c10f80031062509c7fc91ad1fe6050c366851d0e0e1c2c178859d095501ee2d3801f00da007406a821f000616b403d80879ce239ac73482531ce501ee3d3805584060fbc65d82970305007e00f805507de01b403390ef00e7169c038c2030236124ca818e8880db000c2d585ad133501560018df280a70f7c00d401f800637cc001801d00aa0fac029841b009e01b400f8067012e42e484a84c50965007e00f82491d1d01b614c8e06809f0fac00e846d00ce491488d918b27e207bc7f9804f00d71b8405a8f1b0d9a1c2c8ae404f80c2013c24982ad1e0e05dca58405380aa0fac0298cb300d6169c65a406b88da019c87782511815015609e803b1976014c0338cb321de124460585a7047232d2029c01d2172169c06a848b196a43bc11c8c0a807704f4001801d0076019c04b80df217214bc84a85a7098a0254259860b255a1574376403b827a446c304918b0075007e85c909509d614bc06f8003003a013c10f911b003e462c84784b302f60ab200fc6e1240247c42c1868709ce4b6c30b4003803a000c06a802080071aac082801f2172126c84a852f01be002c00e85ab0b5a169c4fc826b07a21ba47f885270ace0c7c10b860100aa0e1c3e3824507420bdc35681d9078a000c00a85972a11007e00f801700d5007e2d5801e8047179c00c401f84d616b40ab85a7003e0dec1be837f063e253c0cf802313b23364123805300da033408481b5106a1f7c706842707ae140436986f7058e06ac5028e0f1c121a4c708406d8b4e067c00e82ad1dbd014e0ab8e04804700742d685a7003e0c7c0cf837f06fa0dec1358157055a008c0368edf0386149c1f5840f232e074c280852902b210e470280af017606f200fc5a704d616b400e812700aa0a2c84789750702462c011801f061606ec76c82751bc1007e03685270c024afa00ec0dd003e00742d58f2b114e045403340278c1218142319172803f007c01380671b2a024c6da402780e6037483b8f4d002e007c76e8f6b05ee043403880872ac60e1c8d68db700a636fc01388390a02514400b8a1d07d606c40fa80b71b8d01c600f8f4d095e037483b8edd1ed60bdc190809900f616ac2d38f2b059241443518071235a1f1c26986e71fe2528c1e0852709fe14a42cf81d70c8607b4136407b9e9a005c00f810d00a6) (ReplayFast.packedGroup 6 0x9c0f992451dbe25c400785ad02360ab404d85170a420c0426b808a804f07cc92280cb1dbe25c40138150805b064400f402783e6022200dc01b01ba0074070811c8037007c00b80bf004e006c00f81910b4e00b472d8e531cb2123c1e693e3040d00b6702802d003a007c00d80270322169c01b85870236140402a80fb037a3b441f7839122ce32ea01bc043003a240c0a14027803600b400f801d0b5a1694013821f231600da013c017004e26cc018c0431b61009e00b8db70b0e009c1f7821300b9009e00b8c908037007c00e86e100361694092803100ba27d4013821d008a1b34788814906fa0d94059405d80863782022c6e10e0e19f48d682a70ccd006e00d849d003e01740a6804502365594822405d8a5602a4ac28096808b007408b402d8142010c72680a1003e01f402e801d10fa025404e88df235a1f1c02281bf051600b2050c07d00eb005403a405d80fa017400f81f312e23b7c9228081010a054400f805d00fa0214007800903e602240218e4c810b025408a4081801e00240f992450b5a040404480a080fb021400f405d80fa007e6ca80a300b6020400e8093014a030400f805d019203b46db40c98152037c275848b0886135202ec0a50146024c040801d01920384092805c819335946db83ef01921404041848b053e0e62064c22f1b6d0306052809301460204060914113ea26cc2458501046236da060c08101460294060809301da36dc295811a8183024c040801d1abe024c04080c11b7e029449280a28183029404980a30102007400d80f302ea16a424588490b2e18ec04b8f1b1b6e02440a38230814b024c0408db2814702940498081014636ca052cd93014736540408093014636dc06e8c90814700741158d64812f006c24e86e10a56205c30b811a810316b404b80950072169c2d580810706029405180c903f2083a052c0e10326098c0608607014a51ba051c01d012e025401c8081046e508c09f85ab01c2013c196804d015e245c97b857b0872117420f859d284e04b2040c5ab012e169c07c80e3021e0a2c8298d9502360bbc040915e811300440e089290386058c0ec80ef014604ea03dc1f303de07c400880d7243207544ba819d00f5021e02180111ec101d6078800880a3010c078810a808b00fc07b80130011010e0228c9902960d7c0a58043024e09bc08c8d2301ba093c03a815500a101d6200814e80a309bc0a58043024e021c08c807501ca022402880d307d6020c2458df319b204c46b2408980a2049c28a913327b202220a7c26f01ba093c02880e5029e3e540aac50119b222646b2414f8b360ecc22f92b880eb014403a840708e20e84069846908b648848f5414b8086011400c8c991c0a04640248cd8810f021c6ca40ef846e08ec1c340a18b5607cc00785a721de03bc05080cf25e603843bb8987032608b204dc1f3001e032c76f908f05ca569499b809b286101160a58019007e011405c8e048297052c02d80231c09052e02d814b06be1aea0a5c35f0e561ebc0218d2304de093c8458712810f010c1378086808736d400b8d950086348a07fc50101fd051e2808446822f161c00c409180e2045c0488190822f002c6f980710b5638146ca8db501d203b46238c9922ae045a038c14d1b2a05342d58071029e38146da814b02b603a40a3414f8016364c6d98d210b52380416182330d4101c670285ab029a36540388de11b6a348c1498895263a051e0248cd9016e311a038c00b1be6051c0388c94829701c464c4147828e01c4646414780e2010c63d4143a53e006209fd0f9034d03ae09480ea80db0afc036400183121e340004117827e3592059c4cd228202cc90c8116827f02dc0fd8cd881fb03f47ae40038006276209ec003116904ee001817c8273000c7c5405f8006017a048c003012101a6001806880bb000c02e4137800604e2037c00300dd00060018000826b000c39941078006041a046c003011904be001813e825b000c48f412b8006053a093c0031425047e00189fe8237000c27140658006019208cc00311f1044e001921c821f000c164410d80063b02085c0031dfd0426001955881f3000c12e40f580062172079c0030c2903b6001821a81d3000c10a40e78006209a072c00328e1038e00186b481c3000cab640df800653ca06ec0032a59036e001940081af000c42b40cf800606ba066c0030f45032e0018fc68193000c49b40c380063ff205ec0031ee502ee0018f868173000c93e40b780063b0a059c003236d02a60019178814b000c898409d800641da04cc003209502560018f2a8117000c24240898006120a041c003090d01fe001848880f7000c089407380063afa004c003001101c6001824c806b0364045403182960322003c01d066100168f6800380f63824041803500e611b400380f3011219b4001806701f1000e0398035000e02240f28e0f00fe0264003807301120b0401a84bd0cda0274041807b01e600140018dd11ff2253c04a848b074a19a41458eb10f561d7c9f98c6700e200c204ac0831ba2001c03982c1006a12f48518fdb0fe60a2c3af8edf27e6319a03fc073006a001c04481e5058212f404e807f039a072c0e8869109160a2c04a86691d49026604c8e12811338442d68088813b174c01a409980fe022401a8073000e38342468712812b07140e182110409)))) (q (q (ReplayFast.packedGroup 6 0x6ec0e88d2302560ad470981d9055a04047a5400b800236d4033800f019a07cc09381c3038200344b88035051608a40058f4b03b20ad40e88de0801710142de809f0749001e0058e051be600040038e068017002c0668e04801738148918cd900823262003c493049500167038001800a336400880071bc2009c000801b1c11001e0108105004600440d9826f0086007c8a0848b000e37cc00580eb1c1d001e021801f2282122c003802300223b8464c82930026383c03285eb1c09004e021801f2282122c4fa850104de00840828023004e00a400886d7057208fc0098e04803f00f4013401b8b46001a008c0111b2900160028027002e008c00d8c8b004a038400f89e2804b009c00b80050036322c12c8d968037006c0028027002e531c0128df3001603f47074025800a326401180070b4607ac70440238036382a00fc97d000d0016010801f000a005c07a8030800b00846da801f004600143278de1025201ac7084005803e001407a8007008601c46f6401f800a001c04880b70022009c0128d948023005c013400581ca00440218de101ca0044003804d017201bc919852d0a3e4a0421a80230042006c002813d003e0a841e9837f047a50f48d191a120a5007e0028021026a007c1744027804236d2011c5a9000d00862d58006803f0dec1be82d305aa009a003c0070b4e006c7058e0d020a36d435580171b2a007c7088847007a3b9c6f080e9188e008415a88590c3a12d466c807f016e1404a63884b009d008600f8db5002e365408286ab1c2200f46f08e0d03923c6400d8e0b108e3b9c37c9053251e0c2c145804f035a140436b94531c1e122c0058df3037217cc101401f8b4a001e00d8007001653147058e0d1c12383c00f8db5002e211c6ca8ee72609007e0058e0f0036382c2d68e110d26211c0918ee7101e076c2dd83a7003e00e40178d951932531c0f491270042381200fc1c1121a0e82009c52d049d001e0168de11c12001c6da801700023652003c0131be63824706801b1c1600b46f08039003e32641fb8037000e384c058871d1c1d007e2d68e111be6383400d8e0b003e036c7098e0f108e1b5c34984990cad004e0168de11be6006ca628013193202dc01181191b69008e7048c470756005c2df85b51b2a20b415a878d251e0a2c0b740139be6382400d8e0b298a016c1fb80131b6a005c6ca94c703c207fa009c01b1c1637cc1fb805b1c1a38240168de1002605fc1288d950046311a01bc02d1bc2006c7058df3030e3812016c01b005a00dc06381190fa61f8c7058df319320fdc51780cb019a00fc04c8e04806f36d400b8079002e00dc016403d802e38440368d94806f06243d8826f010e093c13a82931b2900b60168e0d19b2006c7058df30c26381406f80dd0916089464c402d9c1a006c06381b503123f0c3988e13298a382466c802d1b6a005c43190dc805b336400d8e0b0b5a384437c85630332023c395402390fa006c0f980d9019e261a010c0cd2676302200fc87d012a02743e3893a800f16b4003801f0036038404680db0071007e7eb831704aa21f402f8133070e46d411b9422800b0df41c083270009006e00f801b0046005c6ca8021006e4a3c073802d1be6002c02280ab004a04d40ed81e1070a0c0427290f71c1203441de803c805b008c00b8d9500423264076802c806f008c00b8d95006e382415a8232808b008c00b8d95001601847074037856a169400f80230b4638340108c99038e005c6ca81051c2200dc42c88b1061603a430e84b50eb20bac6238cd924be0a2c24581131dde359201bc01f004638340e3810500363844027871710b1008600f8023002e36540748c47016e33640fd8d6500420504702402f823200e2011cdb5004616ac00f85ad0036011409b88df043e446c1bd93f1005e00da027ca311c2501166da804f004601cc01c4023804600b201bd15f28b61812016c0531c0a00864b9801f803e064400f8de11b6a3654010806d1225008670481e10411007e06a801f0036384c6f98de1005a35940dd81891db20f0c145911b1932114c4298e0500423362019c04119b100b600f8de10086005409c8c991be6307435b8e0507de04ba010c11f0085007e00f80511bc1007e010801f1b6a002c012cc471c1e077c030401f803e00866f080750085007e0128db48037007c6ca801b003e008406a8059003a01546b24021805a16b4010402d8036002c00f802d006e00cc022838501c6008202ac09300c50116010801b0016007c016803700660a2c0028385003a35942d380390232088c43d86d505de020c2458e0f2b02060a01bc0c3062e1ba4073834104421b34302868916a100ce00d800b003e00b402c801d1aca0acc1c382eb251e00dc34681110066169c01c804f2526075c6ca80730b0e011402a85950a42160403480af09160314005805d1a920dc4635405d8536060c0b88c4704b6348a02ac04504e2035a022c597257900de00d800b00fe041c177840f0c86180a019c01b0016007c15982eb005a0e1c437813d014e103c321860305de020c245801b081e190c3038219003a007c6b2800b1b2a00a46df8865191900b61bd837d012a09548ef8027856604f200fc1910b56021402e85a7003616ac2d68059002a00cc004807b0111006e00f801b005a16ac042401b803e006c01685ab0102) (ReplayFast.packedGroup 3 0x5c6da800d1aca015c1e38007188e039408c80b5055e0dfc6918121001e37cc20391af00563e447ac819700ed002600080091c0d003e0dd8efb09264dcc101400980121c4c0c84009832223040078057001200540a981ca8023005c01d400f9aca003600b8db50176011c66c400b802e36540038c4703be002c1048de08017005c0748d94800f001c0058e051c12031c00680cd19b100360e380171b2a0784082896b0466383400681091a4616a40a2400d91363262005c0071c0a00046da8067024e033400580350002019c0078009007e07cc06681270d5a02f44b890ef1dbe16ac2d6828b1c0e37846f98d650206)) (q (ReplayFast.packedGroup 2 0xe00080051c0a381c0038df3002e36d406382271aca000c1878cd8800f00040038e0b000a381461b8e06800f00040028e051c0e001c707849103763bec8838d65003a400c70940078002381c24980011c0e001470280111c1208e480181cf188e03fc7094005800a326400b8db5017600ca002c0050012) (q (ReplayFast.packedGroup 1 0xfc025804919b2043430f8c4703be05840748de08007000c6ca40018002000c0d240058002000c033800b1b69000e00280171b6a381400181190159) (ReplayFast.packedGroup 0 0x1400080030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32123 : (runProg 6 (evenMask 217) (s32123,get4 s32123 0) p32123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  intro h2 h3 h9 h21 h35 h50 h51 h57 h66 h74 h85 h99 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6457 u21 21) u35 35) u85 85) u99 99)
  have u80 := (R (R (R (R Z6458 u21 21) u35 35) u85 85) u99 99)
  have u64 := (R (R (R (R Z6459 u21 21) u35 35) u85 85) u99 99)
  have u128 := (R (R (R (R Z6460 u21 21) u35 35) u85 85) u99 99)
  have u10 := (R (R (R (R (R Z7229 u21 21) u35 35) u74 74) u85 85) u99 99)
  have good : Claims4 f s32123 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3726,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1030,Z4876,Z1030,Z1030⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨Z2780,(R (R Z7650 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R Z299 u66 66),Z3883,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1301 u81 81),Z5040,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6923 u35 35) u99 99),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3032,(R (R Z7772 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4229,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5182,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,Z7146,Z2295,Z2295⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4645,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u96 Z1648 96),Z5407,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R Z7454 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3467⟩⟩,⟨⟨⟨Z161,Z3771,Z161,Z161⟩,⟨Z1141,Z4915,Z1141,Z1141⟩,⟨Z1974,Z6769,Z1974,Z1974⟩,⟨(R Z2813 u51 51),(R (R Z7666 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z336,Z4019,Z336,Z336⟩,⟨Z1338,Z5071,Z1338,Z1338⟩,⟨Z2168,(R (R Z6977 u21 21) u85 85),Z2168,Z2168⟩,⟨(R Z3099 u128 128),(R (R Z7789 u35 35) u99 99),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u10 Z567 10),Z4335,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1511,Z5234,Z1511,Z1511⟩,⟨Z2333,(R (R Z7333 u21 21) u85 85),Z2333,Z2333⟩,Z3320⟩,⟨⟨Z770,Z4715,Z770,Z770⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5565,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7522 u35 35) u99 99),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u85 85),Z4944,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2028 u99 99),Z6808,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2879,(R (R Z7682 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨Z382,Z4093,Z382,Z382⟩,⟨Z1376,Z5109,Z1376,Z1376⟩,⟨(R Z2214 u35 35),Z7054,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R Z3131 u57 57)⟩,⟨⟨Z628,Z4427,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5308,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z7360,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3359⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4747,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1867 u99 99),Z5683,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7577 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3615⟩⟩,⟨⟨⟨Z257,Z3866,Z257,Z257⟩,⟨(R u96 Z1238 96),Z4998,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R (R Z6848 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,Z7708,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5151,Z1407,Z1407⟩,⟨(R u48 Z2253 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3189⟩,⟨⟨Z663,Z4535,Z663,Z663⟩,⟨(R u96 Z1599 96),Z5374,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R (R Z7423 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩,⟨⟨Z993,Z4792,Z993,Z993⟩,⟨(R (R Z1918 u97 97) u117 117),Z5770,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7634 u21 21) u35 35) u85 85) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3739,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1038,Z4883,Z1038,Z1038⟩,⟨Z1958,(R (R Z6719 u21 21) u85 85),Z1958,Z1958⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R (R Z7654 u21 21) u35 35) u85 85) u99 99),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z309,Z3973,Z309,Z309⟩,⟨(R (R Z1306 u81 81) u121 121),Z5046,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6937 u35 35) u99 99),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u115 Z3043 115),(R (R Z7776 u35 35) u99 99),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z548,Z4251,Z548,Z548⟩,⟨(R u96 Z1458 96),Z5192,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R (R Z7295 u21 21) u85 85),Z2314,Z2314⟩,Z3251⟩,⟨⟨Z735,Z4657,Z735,Z735⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5423,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2436 112),(R (R Z7458 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3493⟩⟩,⟨⟨⟨Z173,Z3794,Z173,Z173⟩,⟨(R Z1146 u85 85),Z4921,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1999 u35 35),Z6777,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u115 Z2830 115),(R (R Z7670 u21 21) u85 85),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z347,Z4037,Z347,Z347⟩,⟨Z1351,Z5078,Z1351,Z1351⟩,⟨Z2183,(R (R Z6981 u21 21) u85 85),Z2183,Z2183⟩,⟨(R Z3104 u128 128),(R (R Z7793 u35 35) u99 99),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4353,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1517 u85 85),Z5251,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2337,(R (R Z7337 u21 21) u85 85),Z2337,Z2337⟩,Z3324⟩,⟨⟨(R Z774 u80 80),Z4725,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1832,Z5571,Z1832,Z1832⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7533 u35 35) u99 99),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3832,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1201,Z4951,Z1201,Z1201⟩,⟨(R u48 Z2035 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2890 u128 128),(R (R Z7686 u21 21) u85 85),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z392,Z4105,Z392,Z392⟩,⟨Z1388,Z5124,Z1388,Z1388⟩,⟨Z2227,Z7060,Z2227,Z2227⟩,Z3147⟩,⟨⟨Z638,Z4483,Z638,Z638⟩,⟨(R u96 Z1560 96),Z5330,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),(R (R Z7367 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3384⟩,⟨⟨Z941,Z4754,Z941,Z941⟩,⟨Z1879,Z5689,Z1879,Z1879⟩,⟨(R u115 Z2662 115),Z7594,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3620⟩⟩,⟨⟨⟨Z267,Z3871,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5013,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R (R Z6852 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7734 u35 35) u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4179,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1411,Z5158,Z1411,Z1411⟩,⟨Z2266,(R (R Z7117 u21 21) u85 85),Z2266,Z2266⟩,Z3193⟩,⟨⟨Z668,Z4551,Z668,Z668⟩,⟨(R u96 Z1603 96),Z5380,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩,⟨⟨Z1005,Z4806,Z1005,Z1005⟩,⟨(R (R Z1923 u97 97) u117 117),Z5817,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2743,(R (R Z7638 u21 21) u85 85),Z2743,Z2743⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z4899,Z1095,Z1095⟩,⟨Z1963,Z6735,Z1963,Z1963⟩,⟨Z2795,(R (R (R (R Z7658 u21 21) u35 35) u85 85) u99 99),Z2795,Z2795⟩⟩,⟨⟨Z320,Z3983,Z320,Z320⟩,⟨(R u10 Z1313 10),Z5056,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2144,(R (R Z6962 u35 35) u99 99),Z2144,Z2144⟩,⟨Z3052,(R (R Z7780 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z557,Z4285,Z557,Z557⟩,⟨Z1489,Z5200,Z1489,Z1489⟩,⟨Z2318,Z7300,Z2318,Z2318⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z748 u16 16),Z4681,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,Z5488,Z1723,Z1723⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7492 u35 35) u99 99),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨Z1167,Z4930,Z1167,Z1167⟩,⟨Z2017,Z6783,Z2017,Z2017⟩,⟨Z2841,(R (R Z7674 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z351,Z4051,Z351,Z351⟩,⟨(R Z1358 u74 74),Z5086,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2187 u74 74),(R (R Z7001 u35 35) u99 99),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3113⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4379,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u32 Z1523 32),Z5270,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,(R (R Z7341 u21 21) u85 85),Z2341,Z2341⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4734,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1843 u35 35),Z5583,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2628,(R (R Z7567 u21 21) u85 85),Z2628,Z2628⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3849,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z4972,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z7698 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨(R Z403 u80 80),Z4119,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1397,Z5132,Z1397,Z1397⟩,⟨(R Z2237 u99 99),Z7080,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z648,Z4503,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5339,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z7374,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3399⟩,⟨⟨Z967,Z4762,Z967,Z967⟩,⟨Z1893,Z5707,Z1893,Z1893⟩,⟨Z2672,(R (R Z7600 u35 35) u99 99),Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R Z1275 u9 9),Z5019,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2105 u9 9),Z6863,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3006,(R (R Z7738 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4197,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1419 32),Z5168,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R (R Z7137 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u10 Z676 10),Z4605,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1607 96),Z5395,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3446⟩,⟨⟨Z1017,Z4842,Z1017,Z1017⟩,⟨Z1934,Z5833,Z1934,Z1934⟩,⟨Z2750,(R (R Z7642 u21 21) u85 85),Z2750,Z2750⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z1137,Z4909,Z1137,Z1137⟩,⟨Z1969,Z6764,Z1969,Z1969⟩,⟨Z2807,(R (R Z7662 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R Z326 u3 3),Z4007,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u10 Z1324 10),Z5065,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2156 10),(R (R (R (R Z6973 u21 21) u35 35) u85 85) u99 99),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3081,(R (R Z7785 u35 35) u99 99),Z3081,Z3081⟩⟩,⟨⟨Z562,Z4303,Z562,Z562⟩,⟨Z1502,Z5206,Z1502,Z1502⟩,⟨Z2328,Z7318,Z2328,Z2328⟩,(R Z3262 u128 128)⟩,⟨⟨Z764,Z4707,Z764,Z764⟩,⟨(R (R Z1737 u2 2) u50 50),Z5544,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3506⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3823,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1184,Z4936,Z1184,Z1184⟩,⟨(R Z2024 u99 99),Z6796,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2867,(R (R Z7678 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨Z360,Z4079,Z360,Z360⟩,⟨Z1371,Z5096,Z1371,Z1371⟩,⟨Z2201,(R (R Z7005 u35 35) u99 99),Z2201,Z2201⟩,Z3125⟩,⟨⟨Z618,Z4411,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5292,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,(R (R Z7353 u35 35) u99 99),Z2345,Z2345⟩,Z3339⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4741,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨Z2648,(R (R Z7571 u21 21) u85 85),Z2648,Z2648⟩,Z3589⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3855,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1229 96),Z4992,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R (R Z6830 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7702 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5138,Z1401,Z1401⟩,⟨Z2242,(R (R (R (R Z7109 u21 21) u35 35) u85 85) u99 99),Z2242,Z2242⟩,(R Z3179 u64 64)⟩,⟨⟨Z657,Z4519,Z657,Z657⟩,⟨(R u32 Z1579 32),Z5359,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R (R Z7399 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3418⟩,⟨⟨(R Z983 u81 81),Z4777,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1899,Z5762,Z1899,Z1899⟩,⟨(R u49 Z2682 49),(R (R Z7604 u35 35) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3879,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1281,Z5034,Z1281,Z1281⟩,⟨Z2110,Z6899,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z7768,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4219,Z522,Z522⟩,⟨(R u96 Z1444 96),Z5174,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),(R (R Z7141 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3222⟩,⟨⟨Z706,Z4633,Z706,Z706⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5401,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u112 Z2428 112),(R (R Z7435 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3456⟩,⟨⟨Z1023,Z4862,Z1023,Z1023⟩,⟨Z1945,Z5842,Z1945,Z1945⟩,⟨(R Z2759 u50 50),(R (R Z7646 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z4877,Z1031,Z1031⟩,⟨Z1955,Z5862,Z1955,Z1955⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7651 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R (R Z1302 u81 81) u121 121),Z5041,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R Z2131 u97 97),Z6925,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u115 Z3033 115),(R (R Z7773 u35 35) u99 99),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4239,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5186,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2308,Z7152,Z2308,Z2308⟩,Z3248⟩,⟨⟨(R Z721 u80 80),Z4647,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 Z1649 96),Z5413,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R (R Z7455 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3773,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z4917,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1976,(R (R Z6770 u35 35) u99 99),Z1976,Z1976⟩,⟨(R u115 Z2818 115),(R (R Z7667 u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z340,Z4023,Z340,Z340⟩,⟨Z1340,Z5072,Z1340,Z1340⟩,⟨Z2170,(R (R Z6978 u21 21) u85 85),Z2170,Z2170⟩,⟨(R Z3100 u128 128),(R (R Z7790 u35 35) u99 99),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u10 Z568 10),Z4339,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R Z1513 u85 85),Z5247,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2334,(R (R (R (R Z7334 u21 21) u35 35) u85 85) u99 99),Z2334,Z2334⟩,Z3321⟩,⟨⟨(R Z771 u80 80),Z4717,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5566,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7525,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3829,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1197 u85 85),Z4946,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2029 u99 99),(R (R Z6809 u35 35) u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2882,(R (R Z7683 u21 21) u85 85),Z2882,Z2882⟩⟩,⟨⟨Z383,Z4095,Z383,Z383⟩,⟨Z1380,Z5111,Z1380,Z1380⟩,⟨(R Z2215 u35 35),(R (R Z7056 u21 21) u85 85),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3134⟩,⟨⟨Z632,Z4435,Z632,Z632⟩,⟨(R u96 Z1557 96),Z5309,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R Z7362 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3375⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4749,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1868 u99 99),Z5685,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u115 Z2659 115),(R (R Z7579 u35 35) u99 99),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3616⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5000,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R (R Z6849 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z7712,Z2991,Z2991⟩⟩,⟨⟨(R Z455 u74 74),Z4167,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1408,Z5153,Z1408,Z1408⟩,⟨(R u48 Z2255 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3190⟩,⟨⟨Z665,Z4539,Z665,Z665⟩,⟨(R u96 Z1600 96),Z5375,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),(R (R Z7424 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3428⟩,⟨⟨Z995,Z4793,Z995,Z995⟩,⟨(R Z1919 u97 97),Z5771,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2698 49),(R (R Z7635 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1039,Z4885,Z1039,Z1039⟩,⟨Z1959,(R (R Z6722 u35 35) u99 99),Z1959,Z1959⟩,⟨(R Z2786 u114 114),(R (R (R (R Z7655 u21 21) u35 35) u85 85) u99 99),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z310,Z3975,Z310,Z310⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨Z2136,(R (R Z6947 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3044,(R (R Z7777 u35 35) u99 99),Z3044,Z3044⟩⟩,⟨⟨Z550,Z4255,Z550,Z550⟩,⟨Z1466,Z5194,Z1466,Z1466⟩,⟨Z2315,Z7296,Z2315,Z2315⟩,Z3252⟩,⟨⟨Z736,Z4661,Z736,Z736⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2437 112),(R (R Z7459 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3495⟩⟩,⟨⟨⟨Z174,Z3799,Z174,Z174⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨(R Z2002 u35 35),Z6779,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2833,(R (R Z7671 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z348,Z4039,Z348,Z348⟩,⟨(R Z1354 u74 74),Z5080,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2184 u74 74),(R (R Z6983 u35 35) u99 99),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3105,(R (R Z7794 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨Z600,Z4361,Z600,Z600⟩,⟨(R Z1518 u85 85),Z5254,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2338,(R (R Z7338 u21 21) u85 85),Z2338,Z2338⟩,Z3325⟩,⟨⟨(R Z775 u80 80),Z4727,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z7535 u35 35) u99 99),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3842,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1203 32),Z4960,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2891 u128 128),(R (R Z7687 u21 21) u85 85),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z395,Z4109,Z395,Z395⟩,⟨Z1389,Z5127,Z1389,Z1389⟩,⟨Z2228,Z7061,Z2228,Z2228⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R Z640 u9 9),Z4485,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1561 96),Z5331,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),(R (R Z7368 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3385⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4758,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1880,Z5691,Z1880,Z1880⟩,⟨(R u115 Z2663 115),(R (R Z7597 u35 35) u99 99),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3632⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3872,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),Z5014,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R (R Z6853 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7735 u35 35) u99 99),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4183,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1412,Z5160,Z1412,Z1412⟩,⟨(R u112 Z2269 112),(R (R Z7119 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3202⟩,⟨⟨Z669,Z4575,Z669,Z669⟩,⟨(R u96 Z1604 96),Z5390,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩,⟨⟨Z1014,Z4819,Z1014,Z1014⟩,⟨Z1924,Z5819,Z1924,Z1924⟩,⟨Z2744,(R (R Z7639 u21 21) u85 85),Z2744,Z2744⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z4904,Z1114,Z1114⟩,⟨Z1966,(R (R Z6736 u21 21) u85 85),Z1966,Z1966⟩,⟨Z2796,(R (R (R (R Z7659 u21 21) u35 35) u85 85) u99 99),Z2796,Z2796⟩⟩,⟨⟨(R Z321 u3 3),Z3985,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u10 Z1315 10),Z5057,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u10 Z2145 10),Z6964,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3054,(R (R Z7781 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨Z559,Z4297,Z559,Z559⟩,⟨(R Z1490 u21 21),Z5201,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2319,Z7301,Z2319,Z2319⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z749 u16 16),Z4689,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1733 u50 50),Z5498,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3501⟩⟩,⟨⟨⟨Z187,Z3816,Z187,Z187⟩,⟨(R Z1172 u21 21),Z4931,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2018,(R (R Z6784 u35 35) u99 99),Z2018,Z2018⟩,⟨(R Z2864 u64 64),(R (R Z7675 u21 21) u85 85),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z352,Z4055,Z352,Z352⟩,⟨(R Z1359 u74 74),Z5087,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R (R Z7002 u35 35) u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3114⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4389,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u32 Z1533 32),Z5285,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R (R Z7342 u21 21) u85 85),Z2342,Z2342⟩,Z3333⟩,⟨⟨Z883,Z4735,Z883,Z883⟩,⟨Z1844,Z5586,Z1844,Z1844⟩,⟨Z2645,(R (R Z7568 u21 21) u85 85),Z2645,Z2645⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3850,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),Z4973,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R (R Z7699 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R Z404 u80 80),Z4123,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1398,Z5134,Z1398,Z1398⟩,⟨(R Z2239 u99 99),(R (R Z7095 u21 21) u85 85),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z651,Z4509,Z651,Z651⟩,⟨(R u32 Z1575 32),Z5353,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z7375,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3412⟩,⟨⟨(R u115 Z969 115),Z4764,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1894,Z5713,Z1894,Z1894⟩,⟨Z2673,(R (R Z7601 u35 35) u99 99),Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨Z288,Z3876,Z288,Z288⟩,⟨(R (R Z1278 u9 9) u57 57),Z5029,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6889 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3009,(R (R Z7739 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4199,Z512,Z512⟩,⟨(R u32 Z1424 32),Z5170,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2279 112),(R (R Z7138 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u10 Z688 10),Z4611,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u96 Z1608 96),Z5396,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3447⟩,⟨⟨Z1018,Z4847,Z1018,Z1018⟩,⟨Z1937,Z5837,Z1937,Z1937⟩,⟨Z2754,(R (R (R (R Z7643 u21 21) u35 35) u85 85) u99 99),Z2754,Z2754⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨Z158,Z3765,Z158,Z158⟩,⟨Z1138,Z4911,Z1138,Z1138⟩,⟨Z1970,Z6765,Z1970,Z1970⟩,⟨(R Z2808 u51 51),(R (R Z7663 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z329,Z4009,Z329,Z329⟩,⟨(R u10 Z1327 10),Z5066,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2164,(R (R Z6974 u21 21) u85 85),Z2164,Z2164⟩,⟨Z3082,(R (R Z7786 u35 35) u99 99),Z3082,Z3082⟩⟩,⟨⟨Z563,Z4315,Z563,Z563⟩,⟨Z1504,Z5208,Z1504,Z1504⟩,⟨Z2329,(R (R Z7320 u21 21) u85 85),Z2329,Z2329⟩,Z3317⟩,⟨⟨Z765,Z4709,Z765,Z765⟩,⟨Z1749,Z5547,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3510⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3824,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1191,Z4938,Z1191,Z1191⟩,⟨(R Z2025 u99 99),(R (R Z6797 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2869,(R (R Z7679 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R Z378 u16 16),Z4083,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1373,Z5105,Z1373,Z1373⟩,⟨Z2202,(R (R Z7006 u35 35) u99 99),Z2202,Z2202⟩,(R Z3126 u57 57)⟩,⟨⟨Z622,Z4417,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5294,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2346,Z7355,Z2346,Z2346⟩,Z3351⟩,⟨⟨Z920,Z4743,Z920,Z920⟩,⟨Z1859,Z5662,Z1859,Z1859⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7572 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3591⟩⟩,⟨⟨⟨Z247,Z3856,Z247,Z247⟩,⟨(R u96 Z1232 96),Z4994,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6833,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7703 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5141,Z1402,Z1402⟩,⟨(R u48 Z2243 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3180 u64 64)⟩,⟨⟨Z658,Z4523,Z658,Z658⟩,⟨(R u32 Z1580 32),Z5361,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z7404,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3420⟩,⟨⟨Z989,Z4785,Z989,Z989⟩,⟨Z1901,Z5764,Z1901,Z1901⟩,⟨(R u49 Z2686 49),Z7614,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3658⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3880,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1283,Z5035,Z1283,Z1283⟩,⟨Z2113,(R (R Z6920 u21 21) u85 85),Z2113,Z2113⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7769 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z4221,Z531,Z531⟩,⟨(R u96 Z1445 96),Z5177,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),(R (R Z7142 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z707,Z4635,Z707,Z707⟩,⟨(R u96 Z1643 96),Z5402,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7437,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3460⟩,⟨⟨Z1027,Z4864,Z1027,Z1027⟩,⟨Z1948,Z5843,Z1948,Z1948⟩,⟨Z2774,(R (R Z7647 u21 21) u85 85),Z2774,Z2774⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z4880,Z1036,Z1036⟩,⟨Z1956,Z5871,Z1956,Z1956⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R (R Z7652 u21 21) u35 35) u85 85) u99 99),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨(R (R Z1304 u81 81) u121 121),Z5043,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6926,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u115 Z3034 115),(R (R Z7774 u35 35) u99 99),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z545,Z4243,Z545,Z545⟩,⟨(R u96 Z1456 96),Z5188,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,Z7153,Z2312,Z2312⟩,Z3249⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4649,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u96 Z1652 96),Z5414,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R Z7456 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3774,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1144 u85 85),Z4919,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,⟨(R u115 Z2819 115),(R (R Z7668 u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,⟨Z1342,Z5074,Z1342,Z1342⟩,⟨Z2176,(R (R Z6979 u21 21) u85 85),Z2176,Z2176⟩,⟨(R Z3101 u128 128),(R (R Z7791 u35 35) u99 99),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u10 Z569 10),Z4343,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1515,Z5248,Z1515,Z1515⟩,⟨Z2335,(R (R Z7335 u21 21) u85 85),Z2335,Z2335⟩,Z3322⟩,⟨⟨(R Z772 u80 80),Z4719,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5568,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7531 u35 35) u99 99),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1198 u85 85),Z4948,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2030,(R (R Z6819 u21 21) u85 85),Z2030,Z2030⟩,⟨(R Z2887 u128 128),(R (R Z7684 u21 21) u85 85),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z385,Z4097,Z385,Z385⟩,⟨Z1381,Z5113,Z1381,Z1381⟩,⟨Z2218,Z7058,Z2218,Z2218⟩,Z3135⟩,⟨⟨Z633,Z4451,Z633,Z633⟩,⟨(R u96 Z1558 96),Z5312,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7364 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3378⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4751,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1869 u99 99),Z5686,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u115 Z2660 115),(R (R Z7588 u35 35) u99 99),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3618⟩⟩,⟨⟨⟨Z262,Z3869,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R (R Z6850 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7719,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4171,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1409,Z5155,Z1409,Z1409⟩,⟨(R u48 Z2259 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3191⟩,⟨⟨Z666,Z4543,Z666,Z666⟩,⟨(R u96 Z1601 96),Z5376,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,(R (R (R (R Z7425 u21 21) u35 35) u85 85) u99 99),Z2401,Z2401⟩,Z3430⟩,⟨⟨Z999,Z4795,Z999,Z999⟩,⟨(R (R Z1920 u97 97) u117 117),Z5772,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2734,(R (R Z7636 u21 21) u85 85),Z2734,Z2734⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,Z4887,Z1040,Z1040⟩,⟨Z1960,Z6725,Z1960,Z1960⟩,⟨Z2787,(R (R (R (R Z7656 u21 21) u35 35) u85 85) u99 99),Z2787,Z2787⟩⟩,⟨⟨Z314,Z3979,Z314,Z314⟩,⟨Z1309,Z5052,Z1309,Z1309⟩,⟨(R u10 Z2140 10),(R (R Z6959 u21 21) u85 85),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u115 Z3045 115),(R (R Z7778 u35 35) u99 99),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z555,Z4263,Z555,Z555⟩,⟨Z1485,Z5196,Z1485,Z1485⟩,⟨Z2316,Z7297,Z2316,Z2316⟩,Z3253⟩,⟨⟨Z737,Z4669,Z737,Z737⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5427,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2456 48),(R (R Z7460 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3496⟩⟩,⟨⟨⟨Z184,Z3800,Z184,Z184⟩,⟨Z1154,Z4927,Z1154,Z1154⟩,⟨Z2006,Z6780,Z2006,Z2006⟩,⟨(R Z2837 u117 117),(R (R Z7672 u21 21) u85 85),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z349,Z4043,Z349,Z349⟩,⟨(R Z1356 u74 74),Z5081,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2185 u74 74),Z6985,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3107,(R (R Z7795 u35 35) u99 99),Z3107,Z3107⟩⟩,⟨⟨Z601,Z4363,Z601,Z601⟩,⟨(R u32 Z1520 32),Z5256,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,(R (R Z7339 u21 21) u85 85),Z2339,Z2339⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1839 u35 35),Z5576,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7536 u35 35) u99 99),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z4969,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u128 128),(R (R Z7688 u35 35) u99 99),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z400 u80 80),Z4111,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1390,Z5128,Z1390,Z1390⟩,⟨Z2231,(R (R Z7070 u21 21) u85 85),Z2231,Z2231⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R Z643 u9 9),Z4489,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1570,Z5333,Z1570,Z1570⟩,⟨(R u48 Z2363 48),(R (R Z7369 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3395⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4760,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1881,Z5692,Z1881,Z1881⟩,⟨(R u115 Z2664 115),(R (R Z7598 u35 35) u99 99),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3633⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3873,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1250,Z5015,Z1250,Z1250⟩,⟨Z2083,(R (R Z6854 u35 35) u99 99),Z2083,Z2083⟩,⟨Z2999,(R (R Z7736 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4187,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1413,Z5165,Z1413,Z1413⟩,⟨(R u112 Z2273 112),Z7120,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3205 u128 128)⟩,⟨⟨Z670,Z4577,Z670,Z670⟩,⟨(R u96 Z1605 96),Z5391,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R (R Z7429 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3437⟩,⟨⟨Z1015,Z4822,Z1015,Z1015⟩,⟨Z1930,Z5826,Z1930,Z1930⟩,⟨Z2748,(R (R Z7640 u21 21) u85 85),Z2748,Z2748⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,Z4905,Z1133,Z1133⟩,⟨Z1967,(R (R Z6739 u35 35) u99 99),Z1967,Z1967⟩,⟨Z2797,(R (R Z7660 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z322 u3 3),Z3991,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨(R u10 Z2146 10),(R (R Z6971 u21 21) u85 85),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3055,(R (R Z7782 u35 35) u99 99),Z3055,Z3055⟩⟩,⟨⟨Z560,Z4299,Z560,Z560⟩,⟨Z1498,Z5202,Z1498,Z1498⟩,⟨Z2326,(R (R Z7308 u21 21) u85 85),Z2326,Z2326⟩,(R Z3260 u128 128)⟩,⟨⟨Z761,Z4695,Z761,Z761⟩,⟨(R (R Z1735 u2 2) u50 50),Z5525,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2473 112),(R (R (R (R Z7503 u21 21) u35 35) u85 85) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3503⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3820,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1173,Z4933,Z1173,Z1173⟩,⟨Z2019,Z6787,Z2019,Z2019⟩,⟨(R Z2865 u64 64),(R (R Z7676 u21 21) u85 85),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,⟨Z1360,Z5088,Z1360,Z1360⟩,⟨Z2189,(R (R Z7003 u35 35) u99 99),Z2189,Z2189⟩,Z3115⟩,⟨⟨(R Z616 u80 80),Z4391,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1534 32),Z5289,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,(R (R Z7344 u35 35) u99 99),Z2343,Z2343⟩,Z3335⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4737,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1856,Z5635,Z1856,Z1856⟩,⟨Z2646,(R (R (R (R Z7569 u21 21) u35 35) u85 85) u99 99),Z2646,Z2646⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z4975,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R (R Z7700 u35 35) u99 99),Z2962,Z2962⟩⟩,⟨⟨(R Z405 u80 80),Z4131,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1399,Z5136,Z1399,Z1399⟩,⟨(R Z2240 u99 99),(R (R Z7107 u21 21) u85 85),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3158⟩,⟨⟨Z653,Z4511,Z653,Z653⟩,⟨(R u32 Z1577 32),Z5356,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z7377,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3413⟩,⟨⟨(R u115 Z971 115),Z4766,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1896,Z5732,Z1896,Z1896⟩,⟨Z2674,(R (R Z7602 u35 35) u99 99),Z2674,Z2674⟩,Z3641⟩⟩,⟨⟨⟨Z289,Z3877,Z289,Z289⟩,⟨(R (R Z1279 u9 9) u57 57),Z5030,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6890,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3018,(R (R Z7740 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4203,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5172,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),(R (R Z7139 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z695 u16 16),Z4613,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1624,Z5397,Z1624,Z1624⟩,⟨(R u48 Z2410 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3449⟩,⟨⟨Z1019,Z4860,Z1019,Z1019⟩,⟨Z1942,Z5839,Z1942,Z1942⟩,⟨(R Z2755 u50 50),(R (R Z7644 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z159,Z3767,Z159,Z159⟩,⟨Z1139,Z4913,Z1139,Z1139⟩,⟨Z1971,Z6766,Z1971,Z1971⟩,⟨(R Z2809 u51 51),(R (R Z7664 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z333,Z4015,Z333,Z333⟩,⟨Z1335,Z5067,Z1335,Z1335⟩,⟨Z2165,(R (R Z6975 u21 21) u85 85),Z2165,Z2165⟩,⟨Z3092,(R (R Z7787 u35 35) u99 99),Z3092,Z3092⟩⟩,⟨⟨Z564,Z4327,Z564,Z564⟩,⟨Z1505,Z5228,Z1505,Z1505⟩,⟨Z2331,(R (R Z7323 u35 35) u99 99),Z2331,Z2331⟩,Z3318⟩,⟨⟨Z767,Z4711,Z767,Z767⟩,⟨(R (R Z1759 u97 97) u114 114),Z5559,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3515⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3826,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1194,Z4940,Z1194,Z1194⟩,⟨(R Z2026 u99 99),Z6799,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2870,(R (R Z7680 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨(R Z379 u16 16),Z4087,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1374,Z5107,Z1374,Z1374⟩,⟨Z2205,(R (R Z7007 u35 35) u99 99),Z2205,Z2205⟩,(R Z3127 u57 57)⟩,⟨⟨Z626,Z4419,Z626,Z626⟩,⟨(R u96 Z1548 96),Z5301,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2347,Z7357,Z2347,Z2347⟩,Z3352⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4744,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7574 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3613⟩⟩,⟨⟨⟨Z249,Z3857,Z249,Z249⟩,⟨(R u96 Z1235 96),Z4995,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R (R Z6839 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R (R Z7704 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z5149,Z1403,Z1403⟩,⟨(R u48 Z2247 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3182 u64 64)⟩,⟨⟨Z659,Z4527,Z659,Z659⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3422⟩,⟨⟨Z990,Z4789,Z990,Z990⟩,⟨Z1906,Z5766,Z1906,Z1906⟩,⟨(R u49 Z2687 49),Z7615,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3661⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3881,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1286,Z5036,Z1286,Z1286⟩,⟨Z2116,Z6921,Z2116,Z2116⟩,⟨(R u115 Z3030 115),(R (R Z7770 u35 35) u99 99),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4223,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5179,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R (R Z7143 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4639,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u96 Z1644 96),Z5404,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R (R Z7444 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3463⟩,⟨⟨Z1028,Z4866,Z1028,Z1028⟩,⟨Z1951,Z5848,Z1951,Z1951⟩,⟨Z2775,(R (R Z7648 u21 21) u85 85),Z2775,Z2775⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,Z4881,Z1037,Z1037⟩,⟨Z1957,Z6715,Z1957,Z1957⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R (R Z7653 u21 21) u35 35) u85 85) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z308,Z3886,Z308,Z308⟩,⟨(R (R Z1305 u81 81) u121 121),Z5045,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6934 u21 21) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u115 Z3042 115),(R (R Z7775 u35 35) u99 99),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z547,Z4247,Z547,Z547⟩,⟨(R u96 Z1457 96),Z5189,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,Z7154,Z2313,Z2313⟩,Z3250⟩,⟨⟨Z724,Z4653,Z724,Z724⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5417,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u112 Z2435 112),(R (R Z7457 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3793,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1145 u85 85),Z4920,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1993,Z6773,Z1993,Z1993⟩,⟨Z2821,(R (R Z7669 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z346,Z4035,Z346,Z346⟩,⟨Z1348,Z5076,Z1348,Z1348⟩,⟨Z2179,(R (R Z6980 u21 21) u85 85),Z2179,Z2179⟩,⟨(R Z3103 u128 128),(R (R Z7792 u35 35) u99 99),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u10 Z580 10),Z4351,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R Z1516 u85 85),Z5250,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2336,(R (R Z7336 u21 21) u85 85),Z2336,Z2336⟩,Z3323⟩,⟨⟨(R Z773 u80 80),Z4723,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,Z5570,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z7532 u35 35) u99 99),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3831,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1200 u85 85),Z4950,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2032 48),(R (R (R (R Z6820 u21 21) u35 35) u85 85) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2888 u128 128),(R (R Z7685 u21 21) u85 85),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z391,Z4103,Z391,Z391⟩,⟨Z1385,Z5114,Z1385,Z1385⟩,⟨Z2219,(R (R Z7059 u35 35) u99 99),Z2219,Z2219⟩,Z3141⟩,⟨⟨Z634,Z4459,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5328,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R (R Z7366 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3380⟩,⟨⟨Z936,Z4752,Z936,Z936⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨(R u115 Z2661 115),Z7590,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3619⟩⟩,⟨⟨⟨Z263,Z3870,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5002,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R (R Z6851 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7733 u35 35) u99 99),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4175,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1410,Z5156,Z1410,Z1410⟩,⟨(R u48 Z2260 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3192⟩,⟨⟨Z667,Z4547,Z667,Z667⟩,⟨(R u96 Z1602 96),Z5378,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3432⟩,⟨⟨Z1001,Z4797,Z1001,Z1001⟩,⟨(R (R Z1922 u97 97) u117 117),Z5784,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2742,(R (R Z7637 u21 21) u85 85),Z2742,Z2742⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,Z4888,Z1041,Z1041⟩,⟨Z1962,Z6734,Z1962,Z1962⟩,⟨Z2791,(R (R (R (R Z7657 u21 21) u35 35) u85 85) u99 99),Z2791,Z2791⟩⟩,⟨⟨Z316,Z3981,Z316,Z316⟩,⟨Z1312,Z5053,Z1312,Z1312⟩,⟨(R u10 Z2143 10),Z6960,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R Z3048 u121 121),(R (R Z7779 u35 35) u99 99),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z556,Z4275,Z556,Z556⟩,⟨(R Z1488 u21 21),Z5198,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2317,(R (R Z7298 u35 35) u99 99),Z2317,Z2317⟩,Z3257⟩,⟨⟨Z738,Z4673,Z738,Z738⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z7491,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3498⟩⟩,⟨⟨⟨Z185,Z3810,Z185,Z185⟩,⟨Z1165,Z4929,Z1165,Z1165⟩,⟨Z2007,(R (R Z6781 u21 21) u85 85),Z2007,Z2007⟩,⟨Z2840,(R (R Z7673 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z350,Z4047,Z350,Z350⟩,⟨(R Z1357 u74 74),Z5082,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2186 u74 74),(R (R Z6992 u35 35) u99 99),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3108,(R (R Z7796 u35 35) u99 99),Z3108,Z3108⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4367,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1522 32),Z5257,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,(R (R Z7340 u21 21) u85 85),Z2340,Z2340⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1840 u35 35),Z5582,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R (R Z7537 u35 35) u99 99),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),Z4971,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z7697 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z401 u80 80),Z4115,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1394,Z5131,Z1394,Z1394⟩,⟨(R Z2236 u99 99),(R (R Z7073 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z644 u9 9),Z4501,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1572,Z5338,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z7371,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3397⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4761,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1891,Z5704,Z1891,Z1891⟩,⟨Z2671,(R (R Z7599 u35 35) u99 99),Z2671,Z2671⟩,Z3635⟩⟩,⟨⟨⟨Z277,Z3874,Z277,Z277⟩,⟨Z1254,Z5017,Z1254,Z1254⟩,⟨Z2084,(R (R Z6855 u35 35) u99 99),Z2084,Z2084⟩,⟨Z3005,(R (R Z7737 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4195,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1418 32),Z5166,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),(R (R Z7128 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3206 u128 128)⟩,⟨⟨Z671,Z4579,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5393,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3445⟩,⟨⟨Z1016,Z4824,Z1016,Z1016⟩,⟨Z1931,Z5827,Z1931,Z1931⟩,⟨Z2749,(R (R Z7641 u21 21) u85 85),Z2749,Z2749⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z3763,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨Z1968,Z6742,Z1968,Z1968⟩,⟨Z2802,(R (R Z7661 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R Z323 u3 3),Z3993,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u10 Z1317 10),Z5061,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u10 Z2151 10),(R (R Z6972 u21 21) u85 85),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3080,(R (R Z7783 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨Z561,Z4301,Z561,Z561⟩,⟨Z1499,Z5204,Z1499,Z1499⟩,⟨Z2327,(R (R Z7311 u35 35) u99 99),Z2327,Z2327⟩,(R Z3261 u128 128)⟩,⟨⟨Z762,Z4699,Z762,Z762⟩,⟨(R (R Z1736 u2 2) u50 50),Z5528,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3505⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3821,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1180,Z4935,Z1180,Z1180⟩,⟨Z2023,(R (R Z6794 u21 21) u85 85),Z2023,Z2023⟩,⟨(R Z2866 u64 64),(R (R Z7677 u21 21) u85 85),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z354,Z4071,Z354,Z354⟩,⟨Z1368,Z5095,Z1368,Z1368⟩,⟨Z2192,(R (R Z7004 u35 35) u99 99),Z2192,Z2192⟩,Z3120⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4405,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u32 Z1535 32),Z5291,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z7347,Z2344,Z2344⟩,Z3337⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4739,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨Z2647,(R (R Z7570 u21 21) u85 85),Z2647,Z2647⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z4977,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7701 u35 35) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨(R Z2241 u99 99),(R (R Z7108 u21 21) u85 85),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3163⟩,⟨⟨Z654,Z4515,Z654,Z654⟩,⟨(R u32 Z1578 32),Z5357,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z7386,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3417⟩,⟨⟨(R u115 Z980 115),Z4767,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1897,Z5761,Z1897,Z1897⟩,⟨(R Z2680 u114 114),(R (R Z7603 u35 35) u99 99),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3654⟩⟩,⟨⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R (R Z1280 u9 9) u57 57),Z5032,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6892 u35 35) u99 99),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7748,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4211,Z519,Z519⟩,⟨(R u96 Z1440 96),Z5173,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R (R Z7140 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3211⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨(R u32 Z1636 32),Z5399,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z7434,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩,⟨⟨Z1021,Z4861,Z1021,Z1021⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨(R Z2757 u50 50),(R (R Z7645 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨Z1140,Z4914,Z1140,Z1140⟩,⟨Z1972,(R (R Z6767 u21 21) u85 85),Z1972,Z1972⟩,⟨(R Z2810 u51 51),(R (R Z7665 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z334,Z4017,Z334,Z334⟩,⟨Z1337,Z5069,Z1337,Z1337⟩,⟨Z2167,(R (R Z6976 u21 21) u85 85),Z2167,Z2167⟩,⟨Z3094,(R (R Z7788 u35 35) u99 99),Z3094,Z3094⟩⟩,⟨⟨Z565,Z4333,Z565,Z565⟩,⟨Z1508,Z5233,Z1508,Z1508⟩,⟨Z2332,(R (R Z7332 u21 21) u85 85),Z2332,Z2332⟩,Z3319⟩,⟨⟨Z768,Z4713,Z768,Z768⟩,⟨(R (R Z1760 u66 66) u97 97),Z5564,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7513 u35 35) u99 99),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3536⟩⟩,⟨⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R Z1195 u85 85),Z4942,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2027,Z6804,Z2027,Z2027⟩,⟨Z2878,(R (R Z7681 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z380,Z4091,Z380,Z380⟩,⟨Z1375,Z5108,Z1375,Z1375⟩,⟨(R Z2210 u35 35),(R (R Z7008 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z3130 u57 57)⟩,⟨⟨Z627,Z4423,Z627,Z627⟩,⟨(R u96 Z1549 96),Z5302,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,Z7358,Z2348,Z2348⟩,Z3357⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4745,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1865 u99 99),Z5680,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7575 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3614⟩⟩,⟨⟨⟨Z251,Z3861,Z251,Z251⟩,⟨(R u96 Z1236 96),Z4996,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6842,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,Z7707,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,Z5150,Z1405,Z1405⟩,⟨(R u48 Z2249 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3184 u64 64)⟩,⟨⟨Z660,Z4531,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5366,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R (R Z7414 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3424⟩,⟨⟨Z992,Z4791,Z992,Z992⟩,⟨Z1912,Z5768,Z1912,Z1912⟩,⟨(R u49 Z2692 49),(R (R Z7633 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3665⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3882,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1292,Z5038,Z1292,Z1292⟩,⟨Z2122,Z6922,Z2122,Z2122⟩,⟨Z3031,(R (R Z7771 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4225,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5181,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2292,(R (R Z7144 u35 35) u99 99),Z2292,Z2292⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4643,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u96 Z1645 96),Z5406,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R (R Z7453 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3465⟩,⟨⟨Z1029,Z4869,Z1029,Z1029⟩,⟨Z1953,Z5849,Z1953,Z1953⟩,⟨Z2776,(R (R Z7649 u21 21) u85 85),Z2776,Z2776⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32123 ok32123)
