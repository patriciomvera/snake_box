import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s42262 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3227941) (lf 107760327360562) (lf 548875)) (node (lf 95119098552453) (lf 963869282075697204) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523603999) (lf 84671522357256) (lf 8523603999) (lf 8523603999))) (node (node (lf 86321394720901) (lf 3408215) (lf 14093762642) (lf 86321394720901)) (node (lf 59926672416805) (lf 9298239956233342550032) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 10805583994) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740367253582) (lf 91268860657676) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 5704491033) (lf 3244411) (lf 5704491033) (lf 5704491033)) (node (lf 1098981675520925860) (lf 8043591149838238384156) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5704933445) (lf 945838393777602582) (lf 5704933445) (lf 5704933445)) (node (lf 9445854497302812360920) (lf 945833994456023054) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008776339) (lf 918820090991370268) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 9371873823335123632168) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 13288874054) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 9003056027753991962650) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 115455969345586) (lf 40134926016521)) (node (lf 11678318759) (lf 1080973869248479299) (lf 11678318759) (lf 11678318759)) (node (lf 117661570236615) (lf 9298239979323086733370) (lf 117661570236615) (lf 117661570236615)) (node (lf 729121) (lf 9127215112) (lf 729121) (lf 729121))) (node (node (lf 17043571204107) (lf 3195235) (lf 135256305746036) (lf 17043571204107)) (node (lf 61026184060967) (lf 6715371531134182948888) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 141296371859464) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 9396125708) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87421443301523) (lf 702640711203520528) (lf 87421443301523) (lf 87421443301523)) (node (lf 65425170161703) (lf 8043744272225569259548) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573217476) (lf 1107970179386490906) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727329366109) (lf 747680004871340054) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 981871586225709086) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341815) (lf 8043591158634331406380) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 15570575464) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 8560172045895129923620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756688309946753156) (lf 3440961) (lf 13154238532) (lf 756688309946753156)) (node (lf 89464347826477860678565896) (lf 1135023662652096579) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 8043744299713359953998) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 891787501197901832) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703017) (lf 7896107267041817853976) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 9396297740) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 7305604285601620901902) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1677910025) (lf 1134986279256350736) (lf 1677910025) (lf 1677910025)) (node (lf 3825655849) (lf 6862999530218191224862) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 141298384650278) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975227999) (lf 134150485868566) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664369572614550798358) (lf 810742495423397932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 9372026949020989390894) (lf 17114325151) (lf 17114325151)) (node (lf 122060489244826) (lf 141302814310504) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293461) (lf 1044925280752042020) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155085) (lf 3490121) (lf 8560235114981610897478) (lf 1155085)) (node (lf 8560118009301034123428) (lf 6198790635077291409424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 9372026971011221946454) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355549880488) (lf 1107960283312078856) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 82209907429036952849072140) (lf 3162487) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 7526983236581629083676) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 10805690382) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440393833) (lf 882783600478027790) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029725442059) (lf 954846689523687448) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416524441) (lf 9298140884738121613342) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 2105394) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105597) (lf 107762474844186) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 819750794189783086) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 7896134305132256542774) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 76974940848136) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 891803992932794406) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 108859033698354) (lf 1204363)) (node (lf 94569275629700) (lf 1144013269854871604) (lf 94569275629700) (lf 94569275629700)) (node (lf 954875284611965060) (lf 9371873833230728282170) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070879) (lf 6125057697579801018376) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 3440987) (lf 15570141288) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 5829873772398985314328) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120960239378572) (lf 738678858701897736) (lf 120960239378572) (lf 120960239378572)) (node (lf 1974385) (lf 1044912086343630860) (lf 1974385) (lf 1974385))) (node (node (lf 151738242007064) (lf 3416479) (lf 151738242007064) (lf 151738242007064)) (node (lf 1098981675520925860) (lf 7379535384781250838556) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241820741) (lf 1157560354231730198) (lf 6241820741) (lf 6241820741)) (node (lf 69827377979483) (lf 78073513738254) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043492070650799079562) (lf 1080949679992365084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8389107757) (lf 9298239969427482083368) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1157552660871446598) (lf 8120901705) (lf 8120901705)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989886728896521) (lf 3162419) (lf 115456908869682) (lf 1188989886728896521)) (node (lf 26940786663461) (lf 927853678659469347) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9371873840927309676616) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 74774173073416) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 3342691) (lf 9076843034835289964626) (lf 43432789811215)) (node (lf 11879702695) (lf 8043555118842196099096) (lf 11879702695) (lf 11879702695)) (node (lf 114363102445710) (lf 1157503178955145228) (lf 114363102445710) (lf 114363102445710)) (node (lf 139104933028053) (lf 9396240396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 783705504496336912) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 9371927859933582409756) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716100) (lf 141298250432548) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792886373586534460) (lf 10066739222) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 1144001175226966046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 9371765739143089799212) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905947) (lf 1319022) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 8560181053094384680996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812294652559497) (lf 3547567) (lf 8560235113882099269700) (lf 900812294652559497)) (node (lf 128104447402149) (lf 1135024762163740739) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 9298140911126400680014) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 9127706632) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3342703) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 8043708241229526974488) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 141296640294924) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 6125057700878335901710) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 5972893705) (lf 711652308504789016) (lf 5972893705) (lf 5972893705)) (node (lf 3825639449) (lf 9371765731446508404766) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 11141128230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711701987074490430) (lf 1044917584304865302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014032031895) (lf 918828887084204067) (lf 105014032031895) (lf 105014032031895)) (node (lf 499761) (lf 8043618184630142189620) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 141302814425192) (lf 8389369947) (lf 8389369947)) (node (lf 3227927) (lf 90168141660196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42334217674763) (lf 3457357) (lf 945864781586907206) (lf 42334217674763)) (node (lf 8560118009301034107016) (lf 5829873768000938803216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 9298239996915272777818) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 8559928838321111941132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059465) (lf 3277175) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 8855148809891132719132) (lf 1482805) (lf 1482805)) (node (lf 118211795902611) (lf 141296774529038) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955258445950943288) (lf 891790798793261070) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50031738740763) (lf 1080947480969371672) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624059232307) (lf 9372080983420424912926) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804653068439) (lf 17247879218) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 891797395863027738) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 963865983540813870) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9371873831031705026614) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 639585917232857096) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 11140956198) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221568645) (lf 3309863) (lf 14093533234) (lf 13221568645)) (node (lf 30239724216359) (lf 1135007169977540662) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8855401027962940342330) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 9076536749378697986056) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552966797) (lf 3375457) (lf 15570255976) (lf 112711552966797)) (node (lf 11879686285) (lf 9371648634557661675544) (lf 11879686285) (lf 11879686285)) (node (lf 61028331806791) (lf 1157533965012746248) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663492304) (lf 1107962482066341900) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508531) (lf 9150422815860589019164) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307530437) (lf 891797397272313882) (lf 119311307530437) (lf 119311307530437)) (node (lf 1702429936701104218) (lf 7231817313704694988822) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 8043618172539877081226) (lf 1144000075715338268) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 6641611587432091074604) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 1157559257941311558) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 891802890870865956) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110510650499205) (lf 3309875) (lf 108864805060676) (lf 110510650499205)) (node (lf 26940786663433) (lf 1135019264605519939) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 7748515291257270468616) (lf 1810641) (lf 1810641))) (node (node (lf 43433863536651) (lf 3260777) (lf 43433863536651) (lf 43433863536651)) (node (lf 11745419407) (lf 9297969744653746339864) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 88520081686540) (lf 1712209) (lf 1712209)) (node (lf 138555110105300) (lf 76974002110476) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118209782145171) (lf 927820693310300176) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 9372080982320913285148) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 11006910500) (lf 65426915254343) (lf 65426915254343)) (node (lf 140754468700348) (lf 882787998524538902) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 34636696870927) (lf 918826688061136936) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 8855419034664868462636) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844770185242) (lf 16510099574) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3408145) (lf 127554355527716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812062219) (lf 3162439) (lf 945863682075279428) (lf 1812062219)) (node (lf 128104447402121) (lf 1135039055815114787) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 9372081009808703979598) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 8560235080896750436360) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 927837191354318991) (lf 3482023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702673) (lf 9372026936926361485336) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 693632410155433998) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 891790796242960398) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972865490711134344) (lf 810731500307120152) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120639513) (lf 9371783745845017919518) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 141298385141798) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061708849987774) (lf 90170288537626) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 105014031999119) (lf 981879282806915107) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564857) (lf 8855419039062914973748) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 141303619682414) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 945847186716246054) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42334217805837) (lf 3162451) (lf 108859839316038) (lf 42334217805837)) (node (lf 1532077) (lf 9371648630159615164432) (lf 1532077) (lf 1532077)) (node (lf 59928820162629) (lf 9372063014101892137072) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441600868428) (lf 6125057699778824273932) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557187621) (lf 6862945485923151052828) (lf 3557187621) (lf 3557187621)) (node (lf 981902380739747986) (lf 1157515274254319638) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775554793) (lf 127552879132686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404369013426501148682) (lf 711654507528044572) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107355) (lf 9371765736944066543656) (lf 12685107355) (lf 12685107355)) (node (lf 9076798002144061571222) (lf 13154656324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 115459056353306) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 1135002771931029550) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9298122883533751631926) (lf 581699) (lf 581699)) (node (lf 6376087631) (lf 8559928836122088685576) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 11141070886) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 882795696314450053) (lf 3506473) (lf 16375513138) (lf 882795696314450053)) (node (lf 1324087980348203042) (lf 981886979388497978) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762355195970) (lf 9150566947541339553850) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 91268592222216) (lf 778329) (lf 778329))) (node (node (lf 7527046286980976582794) (lf 3490145) (lf 999532) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 7379409281792660979736) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 945844441561317384) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 8560181039900245147660) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 3539327) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 65425170161715) (lf 8043699236229295472668) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470319301) (lf 17248239642) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 90170020102166) (lf 2072701) (lf 2072701))) (node (node (lf 6241361933) (lf 837756396606275614) (lf 6241361933) (lf 6241361933)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 14093533217) (lf 16711885013) (lf 16711885013)) (node (lf 3391755) (lf 90167335862308) (lf 3391755) (lf 3391755)))) (node (node (node (lf 92919001391241) (lf 3522875) (lf 891820486546735172) (lf 92919001391241)) (node (lf 57727112224777) (lf 1135020364117164067) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 9298239989218691383372) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105561) (lf 7748524298456525225992) (lf 2105561) (lf 2105561))) (node (node (lf 9961593105863934074890) (lf 3244397) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288719405) (lf 9371765728147973521432) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 1157532865769537548) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 82472901722126) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963870386017198226) (lf 981863889644314640) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1107986675685179542) (lf 6641602572536254922782) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426781003847) (lf 1157552658589745188) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243728991) (lf 115458787917846) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52228882882575) (lf 1080956277062393896) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 9372026947921477763116) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867162) (lf 1157552661676752978) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522833) (lf 135250937036836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155211) (lf 3293511) (lf 13288456262) (lf 1155211)) (node (lf 128105521160357) (lf 1135043453861691427) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 8855419057754612645974) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 1044909888528777224) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 3195253) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686381) (lf 6641539521041959993372) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1157516373229092878) (lf 16174948497) (lf 16174948497)) (node (lf 136356019486902) (lf 78072707956750) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1269787) (lf 900803493190197272) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 141300532297778) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056893) (lf 9076545766473557393434) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 1135001672419213347) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 9297996782744185028662) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 107763280150566) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95117487743115) (lf 3293523) (lf 1098987168917782598) (lf 95117487743115)) (node (lf 1433739) (lf 9371765723749927010320) (lf 1433739) (lf 1433739)) (node (lf 12249052440094493409292) (lf 1319041) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574799) (lf 9002749775282748817420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 7852171301) (lf 6862963500321660567580) (lf 7852171301) (lf 7852171301)) (node (lf 1744981) (lf 10066599958) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 135249460641806) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102814874558611) (lf 819740898585133084) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124085) (lf 9150422822457658785832) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 141300398391364) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 134150754304026) (lf 3318163) (lf 3318163))) (node (node (lf 1315075283132653602) (lf 900818886352986164) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1459208065542299714) (lf 9298239977124063477814) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523604055) (lf 675614719083724808) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 945863679390810162) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 141841429446666) (lf 3260709) (lf 13288128562) (lf 141841429446666)) (node (lf 99517145063557) (lf 1080962874132160564) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 8043699252721969889338) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070935) (lf 8559982879317617229832) (lf 14967070935) (lf 14967070935))) (node (node (lf 95117487743109) (lf 3424599) (lf 134154512400466) (lf 95117487743109)) (node (lf 59927477723173) (lf 9372026932528314974224) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960239378628) (lf 1157502079175065608) (lf 120960239378628) (lf 120960239378628)) (node (lf 1648386740367253550) (lf 891789696731332620) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 5704687641) (lf 3277179) (lf 5704687641) (lf 5704687641)) (node (lf 134153036562613) (lf 9371756723147742019612) (lf 134153036562613) (lf 134153036562613)) (node (lf 7852433491) (lf 1157552657650221078) (lf 7852433491) (lf 7852433491)) (node (lf 9445854497302812229816) (lf 9076842997451894620174) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008776331) (lf 927827290380328988) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074909) (lf 9371909852132142661672) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 13288611910) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 9076843004048964386842) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 115456103563314) (lf 40134926082057)) (node (lf 12215189671) (lf 1117002666804314179) (lf 12215189671) (lf 12215189671)) (node (lf 13826064583) (lf 9372026955618059157562) (lf 13826064583) (lf 13826064583)) (node (lf 106390194915959185433296928) (lf 945830694041829384) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25839664226315) (lf 3228003) (lf 16375562356) (lf 25839664226315)) (node (lf 61026049777679) (lf 7895963151853741735960) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 141296371875848) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768820) (lf 9396142092) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615582834835) (lf 711647910458277904) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 8855419025868775440412) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 1157560354500165658) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329366077) (lf 7231871356900223533078) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846764701413228684) (lf 1080950779504255006) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341791) (lf 8855247897879028072492) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 17248878696) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 882795694300626980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900803498022609028) (lf 3473729) (lf 134153572876356) (lf 900803498022609028)) (node (lf 97318121824421) (lf 981902372551442499) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 9150548944137946316878) (lf 114912455614661) (lf 114912455614661)) (node (lf 23757078562) (lf 115457848393736) (lf 23757078562) (lf 23757078562))) (node (node (lf 113811198713999) (lf 3244399) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288702993) (lf 8855337958876459368472) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 17248124940) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 84671925010446) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825410071) (lf 1134986279256612880) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 7896017198347805163550) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 1157533967026012198) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634747966) (lf 135249997512726) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798350) (lf 819749693805658147) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9371806279240076607646) (lf 9372080992216517935150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 1157559260223012968) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 1044925280886259748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 24740152582155) (lf 3539273) (lf 945864780647383110) (lf 24740152582155)) (node (lf 8560081976655523119240) (lf 7526956208386795044880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 9372062999808240975958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957033337000) (lf 6051171644292049518604) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 82209907429036952849072136) (lf 3211639) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1378131176279400482) (lf 7822131141761518780444) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522266157712302146) (lf 17248141326) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528306077785) (lf 108861181181966) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738724379) (lf 954846689523949592) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 9371927861033094037534) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 115459526115378) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105593) (lf 8560172040397571784730) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 918829986596020270) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 8043708257722201391158) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 9076428662987640897544) (lf 16980353237) (lf 16980353237)) (node (lf 3293467) (lf 891803993872318502) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 9799024772) (lf 3211559) (lf 1098987168514752562) (lf 9799024772)) (node (lf 98967322140804) (lf 837769590745808950) (lf 98967322140804) (lf 98967322140804)) (node (lf 112163609419908) (lf 8043735281518988918842) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967038159) (lf 7231862342004387381256) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 3490139) (lf 15570157672) (lf 112711552868493)) (node (lf 11068532865974057410572) (lf 6862891440528599253016) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120960037978252) (lf 747686057956655112) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129856946281) (lf 76973062111244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 151738242203672) (lf 3473789) (lf 151738242203672) (lf 151738242203672)) (node (lf 1499191) (lf 7527109337371195686940) (lf 1499191) (lf 1499191)) (node (lf 7852499029) (lf 88520753365014) (lf 7852499029) (lf 7852499029)) (node (lf 69827377979451) (lf 78073513754638) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618172539944263826) (lf 1080949679992627228) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107741) (lf 9372026945722454507560) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 108862456561734) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989886728962057) (lf 3195187) (lf 127551536955442) (lf 1188989886728962057)) (node (lf 31338833174565) (lf 1080976068271767587) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 8855419050058031251528) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105567) (lf 1107960283043086344) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 3178857) (lf 1044950570459005010) (lf 43433863553039)) (node (lf 11879702671) (lf 6715425574329711493144) (lf 11879702671) (lf 11879702671)) (node (lf 122059751022734) (lf 1157507577001721868) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104933028021) (lf 8560235083095773691916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 810727102260609040) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 9298239962830412316700) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1157533966891794468) (lf 1761367) (lf 1761367)) (node (lf 140754468896988) (lf 82470754467862) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 990895282853224588) (lf 783718698635870248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228243487) (lf 8043618180232095678508) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 2105454) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3178821) (lf 945863681135755332) (lf 1138699)) (node (lf 97318121824393) (lf 1080983764853276707) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 9371927887421373104206) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 134149546344456) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 783713206245908618) (lf 3408241) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7583703057) (lf 8043744270026546003992) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 141296640311308) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 90169483231246) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210760) (lf 756688304778575896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 17248337958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310257855) (lf 1044917585110171670) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076311) (lf 918828887084392492) (lf 122606218076311) (lf 122606218076311)) (node (lf 1056817) (lf 9371864822732938641460) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 141303619682412) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 1107975676474867748) (lf 3277079) (lf 3277079)))) (node (node (node (lf 24740957921293) (lf 3490125) (lf 1044943973389238342) (lf 24740957921293)) (node (lf 12550791341) (lf 6862891436130552741904) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769480) (lf 9372026973210245202010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 639588120282644492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 3309943) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639475) (lf 9150296715071022415900) (lf 3825639475) (lf 3825639475)) (node (lf 120410819158163) (lf 1157559254183215118) (lf 120410819158163) (lf 120410819158163)) (node (lf 113643749955258445950812216) (lf 891790798927478798) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738707979) (lf 1116976278525206552) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624193450035) (lf 6641602578033813061672) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116066455) (lf 141303619682354) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 891797395997245466) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 1080959575597105187) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9371900852629469298742) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 7231763262812585050120) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 11140972582) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 11074117765) (lf 3326247) (lf 15570108466) (lf 11074117765)) (node (lf 10846928735012546469922) (lf 1144014369366499382) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 47834058006599) (lf 9298122885732774887482) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 738665113867026440) (lf 14966972575) (lf 14966972575))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 901228) (lf 6346382602072256233604)) (node (lf 12684992677) (lf 6198817661073102192664) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 10805641224) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753663492272) (lf 76974001635340) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 9297996768450533867548) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 10335035418) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702429936701104186) (lf 84672461881366) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1286173) (lf 783713199668355102) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 1157560357452955718) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 11006263332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325701) (lf 3326259) (lf 7748524331441874059332) (lf 92919001325701)) (node (lf 57727112241161) (lf 1144026463994478627) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 8855401037858544992332) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105565) (lf 8560172030501967134728) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 7527091320773662916632) (lf 12819226767) (lf 12819226767)) (node (lf 5436465229) (lf 141296639819788) (lf 5436465229) (lf 5436465229)) (node (lf 138555110105268) (lf 5682272792713718054926) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782210711) (lf 954842291477176336) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552431766) (lf 6715371534432717832222) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106488855) (lf 17248321572) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609204125884) (lf 108861718052886) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915343) (lf 927833887450095656) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9298140892434703007788) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 17248993398) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440913) (lf 11006738468) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1197971795471335435) (lf 3211591) (lf 115462009143366) (lf 1197971795471335435)) (node (lf 97318121808009) (lf 1135039055815114819) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 9298239993616737894484) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 945830695786921992) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354310794) (lf 3506545) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16174686383) (lf 9372062965723380514840) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 693632416597884942) (lf 14027432081) (lf 14027432081)) (node (lf 139654621749462) (lf 9529868302) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 972878685320454294) (lf 819738699561877528) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639157) (lf 8043681222930297585694) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 1157559255793827878) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754602934462) (lf 9076536759274302636058) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 122606218043535) (lf 1080958476085461027) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 9372026952319524274228) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 141303753916526) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 1044926379994791974) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9887797112474236461066) (lf 3195219) (lf 1107994367904038982) (lf 9887797112474236461066)) (node (lf 1417355) (lf 8043492064049366286352) (lf 1417355) (lf 1417355)) (node (lf 59928820162573) (lf 9372081028500401651824) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639378441600868396) (lf 738667308058443788) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412517) (lf 8043537106642709839900) (lf 64324987412517) (lf 64324987412517)) (node (lf 117661972979858) (lf 1157516373765963798) (lf 117661972979858) (lf 117661972979858)) (node (lf 136905775554777) (lf 9530343438) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 87421711769747) (lf 774704900767768604) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325083) (lf 7379535391378320605224) (lf 12819325083) (lf 12819325083)) (node (lf 9076770979996205891734) (lf 17248583748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 127553684439066) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 1144009971319816227) (lf 319523) (lf 319523)) (node (lf 680003) (lf 9371909859828724056118) (lf 680003) (lf 680003)) (node (lf 8523604059) (lf 639585922064695304) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 945847189400862758) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1122313) (lf 3522857) (lf 16509747250) (lf 1122313)) (node (lf 100617059377319) (lf 1080966172666970147) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849154) (lf 9298140900131284402234) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761945) (lf 9002758780282980319240) (lf 761945) (lf 761945))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 16375513198) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 7526983234382605828120) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330831) (lf 1157540562082611208) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867093) (lf 891789699415851020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 684626310546522128) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 30239992635415) (lf 9371864809538799108124) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 1157552657918656538) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727732084845) (lf 738672809508896790) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6241624093) (lf 900806791725080606) (lf 6241624093) (lf 6241624093)) (node (lf 16980091053) (lf 7600869300864496861228) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 14094180434) (lf 14564368537) (lf 14564368537)) (node (lf 3457291) (lf 90168141168676) (lf 3457291) (lf 3457291)))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 115461874925636) (lf 110511187435657)) (node (lf 57727649128457) (lf 1135020364117164099) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 9372026965513663807564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 8560181037701221892104) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288719401) (lf 7379535382582227583000) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 891789700690919436) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 675618017618608142) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419859607) (lf 1080943082922598416) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076653869361651826838) (lf 6862963501421172195358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 141298250907684) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243728959) (lf 127553416003606) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 52231030431767) (lf 1116985074618228776) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 999920078253867162) (lf 141301337915474) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 11006853156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403045515) (lf 3342663) (lf 134153707094086) (lf 10403045515)) (node (lf 128104447385737) (lf 1135043453861691459) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 9298140915524447191126) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 74774173548552) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879653521) (lf 6715326497336932417564) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 88520215904270) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 7305793436785970806798) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673631771) (lf 918817891967852568) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068499) (lf 409633) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056889) (lf 10335174682) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 1135001672419401772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 8855337975369133785142) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 135250735743094) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 8560172046994641551398) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112709673787531) (lf 3342675) (lf 1107994368172539974) (lf 112709673787531)) (node (lf 1532043) (lf 8043618164838932889616) (lf 1532043) (lf 1532043)) (node (lf 12249124504285802504204) (lf 141302814277665) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574767) (lf 9076536751577721241612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 8043555121041219354652) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385299) (lf 10805755926) (lf 5973385299) (lf 5973385299)) (node (lf 136905641238745) (lf 9530458126) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120407060603027) (lf 900805692213190684) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124077) (lf 8043681228427855724584) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 1157559257807093828) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 135250265948186) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681179164706) (lf 918833285130780707) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1459212463588810818) (lf 9372026953419035902006) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6376054815) (lf 693629112761401352) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 107759387836466) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138821) (lf 3309861) (lf 945864778902454322) (lf 1138821)) (node (lf 99517413499013) (lf 1116991671687995444) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 8043708259921224646714) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070927) (lf 9002704737087451774984) (lf 14967070927) (lf 14967070927))) (node (node (lf 112709673787525) (lf 3359067) (lf 135254024044626) (lf 112709673787525)) (node (lf 59926403915789) (lf 9372062961325334003728) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989720716) (lf 1157503178686709768) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1648379043718479918) (lf 9395650572) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 5704687645) (lf 3309947) (lf 5704687645) (lf 5704687645)) (node (lf 134152768102564) (lf 8043600157037493141532) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973385285) (lf 141297311383574) (lf 5973385285) (lf 5973385285)) (node (lf 9445854497302006923448) (lf 1044913187063660558) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194820747) (lf 963856087936163868) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107765) (lf 8855419032465845207080) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 17248600134) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 747687701452734500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188972293469110281) (lf 3359023) (lf 1098993765584617522) (lf 1188972293469110281)) (node (lf 12215238823) (lf 1135017065582231619) (lf 12215238823) (lf 12215238823)) (node (lf 14362935495) (lf 9372080998813587701818) (lf 14362935495) (lf 14362935495)) (node (lf 1827037) (lf 1044909887320375304) (lf 1827037) (lf 1827037))) (node (node (lf 43431850270731) (lf 3260771) (lf 16509780086) (lf 43431850270731)) (node (lf 11142328850567662002190) (lf 6641602569237720039448) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122059751022790) (lf 1157559253780561928) (lf 122059751022790) (lf 122059751022790)) (node (lf 1675405039931916340) (lf 134149814779916) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118207768879251) (lf 756683906732064784) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 9150566931048665137180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 747687708901818404) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 114852675792889672658288700) (lf 91269531746326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489084556) (lf 1116979577060089886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 9150395803058917769260) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978131) (lf 1319020) (lf 67626206978131) (lf 67626206978131)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812294115631236) (lf 3506497) (lf 135253084520516) (lf 900812294115631236)) (node (lf 101716168335525) (lf 1080981565829988419) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 9298122896727891165262) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703085) (lf 7600977376260437671960) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 1157540562351046668) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923154006) (lf 8559982882616152113166) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 5972893719) (lf 1143993478645571600) (lf 5972893719) (lf 5972893719)) (node (lf 8120639543) (lf 8043591150937750011934) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 11140382753) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457138711704186634616894) (lf 10067329046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 819749694678155308) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 7896026217641687826484) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 1157560359734657128) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 1044925281691566116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42332338626571) (lf 3391821) (lf 945864780781600838) (lf 42332338626571)) (node (lf 8560118005452542083208) (lf 8043465042451602014224) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 9372081014206750490710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355079848104) (lf 639588116256112652) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 82209907429036952849055752) (lf 3228023) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1378133375302656034) (lf 7895918118056491204636) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1522266157846519874) (lf 1157552657113350158) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528306077753) (lf 7748524301755060109326) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 32437673615371) (lf 963853888912908312) (lf 32437673615371) (lf 32437673615371)) (node (lf 16711622809) (lf 9298239963929923944478) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 141302814277682) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105585) (lf 108861986488346) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 927837185984806947) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 9150512902146787754038) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 630578722809937928) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 115459861659686) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 9463472261) (lf 3227943) (lf 1107994367903711282) (lf 9463472261)) (node (lf 98967590576260) (lf 918834384642424867) (lf 98967590576260) (lf 98967590576260)) (node (lf 116561655931012) (lf 8855392020763685584954) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114587351) (lf 90169080578056) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 3539291) (lf 134155988795496) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 7895909108658213191704) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989720716) (lf 88519813251080) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 111225898279995991730552880) (lf 76973196328972) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 151738242203676) (lf 3506557) (lf 151738242203676) (lf 151738242203676)) (node (lf 31339772796967) (lf 8043618171436002656284) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 88521021210650) (lf 7852433477) (lf 7852433477)) (node (lf 68727731871803) (lf 1107963581846962190) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539944263818) (lf 1134992876326117404) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 9372062974519473537064) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 141300532609094) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 747687705345048612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432581) (lf 3227955) (lf 134148204101682) (lf 84122371432581)) (node (lf 22542605918217) (lf 1080976068271767619) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 9298239987019668127816) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826977) (lf 74774978379784) (lf 1826977) (lf 1826977))) (node (node (lf 25840603750411) (lf 3211625) (lf 1108013059870212200) (lf 25840603750411)) (node (lf 97318524477583) (lf 7600869289869380583448) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378695822) (lf 738678858970333196) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641074869) (lf 945832894810177548) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985488019) (lf 900799095143686160) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 9372026939125384740892) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254355) (lf 11006148641) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754468896956) (lf 107762206408726) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1302559) (lf 810740296400142376) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 9371864818334892130348) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955625000986) (lf 16375881844) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 891802894360690724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006739467) (lf 3293509) (lf 945863681269973060) (lf 1006739467)) (node (lf 128104984289447) (lf 1135026961187029059) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 9372026966613175435342) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 135249057988616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394321764490) (lf 3441009) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702701) (lf 9371909843336049639448) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 1157559254048997388) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 91268994875406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119307280507017) (lf 774702701744513048) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 9150422816960100646942) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 1044926383820439590) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754603131102) (lf 82471560265750) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 105014032031887) (lf 927836086473162787) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 9298086853637220974644) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 141303753916524) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 882796790993535014) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42333143965709) (lf 3539277) (lf 108859034009670) (lf 42333143965709)) (node (lf 11745468555) (lf 8043483056850111528976) (lf 11745468555) (lf 11745468555)) (node (lf 8560262142083443753096) (lf 9372081016405773746266) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 82472767504396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6493974569610265067656) (lf 3342711) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33538661834789) (lf 9297870667660967264284) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953375891) (lf 1157560353694859278) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445145505848) (lf 891790799732785166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404224882845128286218) (lf 1134990677303123992) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 67623924949019) (lf 8855211866882985787432) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571270) (lf 141303753916466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 9002902905366661087258) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 1080959575597277230) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 8043744286519220420662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 7305550239107557474312) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 13221601413) (lf 3424553) (lf 884786) (lf 13221601413)) (node (lf 1324083581899038754) (lf 918836583665713187) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12027664488512367419458) (lf 9371909862027747311674) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587295) (lf 747672308289945608) (lf 17114587295) (lf 17114587295))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 16375513196) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 6641539518842936737816) (lf 11611185293) (lf 11611185293)) (node (lf 61029271330887) (lf 9127862280) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753663295664) (lf 107761535320076) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 9371783744745506291740) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 10805788698) (lf 121510330785989) (lf 121510330785989)) (node (lf 1702428837122097210) (lf 9076491721079005593622) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1946378253) (lf 783713201077731358) (lf 1946378253) (lf 1946378253)) (node (lf 12685058205) (lf 6862999537914772619308) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 108862456676422) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 945846087204618276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370117) (lf 3359031) (lf 891820485741428804) (lf 110511187370117)) (node (lf 26940786647049) (lf 1144026463994478659) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 8855419052257054507084) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 9076680864566774104072) (lf 1810593) (lf 1810593))) (node (node (lf 9961448981879765196810) (lf 3342697) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015105872015) (lf 7896026202248525037592) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 882794047046451212) (lf 5436465225) (lf 5436465225)) (node (lf 136355885252788) (lf 675618012786769934) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 819742003801809042) (lf 954842291477438480) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1107989974287311014) (lf 7895963155152276619294) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470535) (lf 945846092506480676) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 9076689879462610255894) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 954855485616971816) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9150666019036560490540) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 1319034) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457297) (lf 11006754852) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597722763) (lf 3227975) (lf 127556637229126) (lf 9597722763)) (node (lf 128104984289445) (lf 1144046255204073507) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 9372026969911710318676) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 9076743914961557405704) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 9372080980121890029592) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 738678859104550926) (lf 16174948553) (lf 16174948553)) (node (lf 139654621749430) (lf 1044913185855258638) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7969822190145161576584) (lf 837753098071392280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 1157560355305472038) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105473) (lf 7305658335394219212826) (lf 2105473) (lf 2105473))) (node (node (lf 7010483411371519295630) (lf 1080958476085649452) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 9372080995515052818484) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 10805526638) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 91266713272358) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9887797121270329483274) (lf 3227987) (lf 108859839332422) (lf 9887797121270329483274)) (node (lf 12550791307) (lf 6641602564839673528336) (lf 12550791307) (lf 12550791307)) (node (lf 59929625468997) (lf 9372081032898448162936) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639371844329504812) (lf 90169349013516) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852171315) (lf 9371702679952213475356) (lf 7852171315) (lf 7852171315)) (node (lf 119860996235410) (lf 88520752775190) (lf 119860996235410) (lf 119860996235410)) (node (lf 136905775554745) (lf 9530359822) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 102815008792731) (lf 774704902311346204) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222637210) (lf 8043618178033072422952) (lf 104466222637210) (lf 104466222637210)) (node (lf 9076798002144061472918) (lf 1157540566109143108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 10335649818) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 819754092724666420) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9298140897932261146678) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 7231799291609604079624) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 891820483057057842) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 22541666230281) (lf 3375405) (lf 999474) (lf 22541666230281)) (node (lf 100067236446375) (lf 1080966172667043898) (lf 100067236446375) (lf 100067236446375)) (node (lf 118211393167559) (lf 9371927876426256826426) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056861) (lf 882780298319118344) (lf 1056861) (lf 1056861))) (node (node (lf 7527046286980976582788) (lf 3539297) (lf 16509747310) (lf 7527046286980976582788)) (node (lf 846773498580074636) (lf 8043492068447412797464) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920488879407095878) (lf 1044923633363648520) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 68727597867061) (lf 115458116829196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 684626312694005776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 65424633258023) (lf 8043735265026314502172) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 141297579819034) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732019293) (lf 738672809643114518) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280076) (lf 927828389891956766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 7822230229749414133804) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 14093918290) (lf 16711885001) (lf 16711885001)) (node (lf 3490059) (lf 7305793448880598712356) (lf 3490059) (lf 3490059)))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 127556503011396) (lf 110512261177481)) (node (lf 57728185999369) (lf 1144027563506122787) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 9372062994310682837068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105553) (lf 891787500258377736) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387275) (lf 3342701) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 8043618169236979400728) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 9395511308) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 693632411296284686) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419851410) (lf 1080943082922860560) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1107989974220062870) (lf 8043555122140730982430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003799) (lf 1157559255659610148) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243663455) (lf 10067214358) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86440483642843358226989070) (lf 1134999473396146216) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819226783) (lf 8043708253324154880046) (lf 12819226783) (lf 12819226783)) (node (lf 122060556427418) (lf 141301337931858) (lf 122060556427418) (lf 122060556427418)) (node (lf 3195157) (lf 945846089083928612) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171595) (lf 3424585) (lf 135253218738246) (lf 1171595)) (node (lf 128105521160329) (lf 1144050653250650179) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 9371927891819419615318) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 74774978854920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854089) (lf 3309941) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686377) (lf 6862900449926877265948) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 141296774037518) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654554370230) (lf 107761669537806) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 50029859676187) (lf 918817891968114712) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 8855419026968287068190) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 1318962) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056881) (lf 1098962979258777626) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 1144008871808172067) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 9371846809433940754486) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 141303753949302) (lf 16980353243) (lf 16980353243)) (node (lf 3195163) (lf 108862791794726) (lf 3195163) (lf 3195163)))) (node (node (node (lf 95118293049483) (lf 3424597) (lf 127557442535506) (lf 95118293049483)) (node (lf 102266259734666) (lf 9371864802941729341456) (lf 102266259734666) (lf 102266259734666)) (node (lf 100344827939109294114897932) (lf 17247862817) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 747674507313201164) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 115459056910483) (lf 3187075) (lf 115459056910483) (lf 115459056910483)) (node (lf 134702859460773) (lf 9371720694350722990108) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820755) (lf 10067386390) (lf 6241820755) (lf 6241820755)) (node (lf 136905641238713) (lf 8560235084195285319694) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102814874558603) (lf 900805692213452828) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124061) (lf 9371846801737359360040) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 1157560357318737988) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 10335764506) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447600162) (lf 918833285130903604) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1459212463857246274) (lf 9372062982216054931510) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8523604047) (lf 7231817306008113594376) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 107759522054194) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1204357) (lf 3326245) (lf 108858899480626) (lf 1204357)) (node (lf 98967590600869) (lf 1135006070465912884) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924391109) (lf 9298086856935755857978) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587355) (lf 9076491713382424199176) (lf 17114587355) (lf 17114587355))) (node (node (lf 95118293082253) (lf 3391835) (lf 14093860946) (lf 95118293082253)) (node (lf 59927477723149) (lf 9372080975723843518480) (lf 59927477723149) (lf 59927477723149)) (node (lf 114362968211596) (lf 1157507576733286408) (lf 114362968211596) (lf 114362968211596)) (node (lf 1648386740299874350) (lf 945832893065084940) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 151736094523416) (lf 3391869) (lf 151736094523416) (lf 151736094523416)) (node (lf 134153036538020) (lf 9371765730346996776988) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327672045637) (lf 1157559254720086038) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854496202495295672) (lf 78072708431886) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6862900449933387776138) (lf 981870486714081308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094009373) (lf 9150566937645734903848) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 1157540566243360838) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989885655154697) (lf 3457327) (lf 1108000964973576242) (lf 1188989885655154697)) (node (lf 1384489) (lf 1144024264971190339) (lf 1384489) (lf 1384489)) (node (lf 14362984647) (lf 9371864833728054919240) (lf 14362984647) (lf 14362984647)) (node (lf 1827033) (lf 74774038855688) (lf 1827033) (lf 1827033))) (node (node (lf 25840603766799) (lf 3309923) (lf 1044950569653698642) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 7822194189957278826520) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999913480378695822) (lf 88519813840904) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407238955171892) (lf 135249326424076) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985504407) (lf 774698303698001936) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 9298140883638609985564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 90170758414372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672121417788) (lf 891795194289471510) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282853224602) (lf 1134993975838007326) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228309039) (lf 9371756731943835041836) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195859) (lf 2105452) (lf 67626341195859) (lf 67626341195859)) (node (lf 3293453) (lf 7748524313849688014884) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652502148) (lf 3522881) (lf 13154336836) (lf 900812294652502148)) (node (lf 92919941079177) (lf 1117010363385823299) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9371909873022863589454) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 9127690248) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697611) (lf 3309935) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288670225) (lf 9371864807339775852568) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 1157552656979132428) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923153974) (lf 693632416128122894) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 31337759301641) (lf 702645109250031640) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 8043600158137004769310) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 11141390374) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457138711704186097745982) (lf 9076743922658138800150) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 87421577519247) (lf 837764092583575587) (lf 87421577519247) (lf 87421577519247)) (node (lf 516145) (lf 9371765743541136310324) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 127554154348648) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 1107975676206366756) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42333143932939) (lf 3440973) (lf 9076743949046417866822) (lf 42333143932939)) (node (lf 8560118009301034123400) (lf 9371630615761105649680) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 9150666044325327929434) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621220008) (lf 78074720927756) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378133375436873762) (lf 8043492070646436053020) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 120410953392339) (lf 141296774512654) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950943320) (lf 8560181040999756775438) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 50029859659787) (lf 981868287690825752) (lf 50029859659787) (lf 50029859659787)) (node (lf 1531963) (lf 9372026940224896368670) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 17247862834) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 8560181047596826542106) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 954858784151855150) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9298086854736732602422) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 5682236760618164142088) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 127554489745446) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074084997) (lf 3260711) (lf 108859839004722) (lf 11074084997)) (node (lf 1368103) (lf 1116992771199623222) (lf 1368103) (lf 1368103)) (node (lf 116561924366468) (lf 8043744288718243676218) (lf 116561924366468) (lf 116561924366468)) (node (lf 14967038111) (lf 738665113061720072) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 3318163) (lf 135255500439656) (lf 112710479093893)) (node (lf 11879686309) (lf 8043483061248158040088) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1157532865501102088) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 1098955282677383180) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 8855274910680699322396) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400632900) (lf 882790198017556506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69827243499579) (lf 6125012669280108625942) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8043618171440365453450) (lf 1134992876326379548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9372080988917983051816) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 141300532625478) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 9002758795676143108132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92918464454789) (lf 3277107) (lf 8188166194) (lf 92918464454789)) (node (lf 57727112241189) (lf 1135019264605519907) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 9372026963314640552008) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 107761266884616) (lf 1810649) (lf 1810649))) (node (node (lf 43432789794827) (lf 3228009) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819226791) (lf 7896017195049270280216) (lf 12819226791) (lf 12819226791)) (node (lf 122059683840142) (lf 1157515273583230988) (lf 122059683840142) (lf 122059683840142)) (node (lf 139104664330421) (lf 76973196804108) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 918813493921341456) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322647) (lf 9372062967922403770396) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587159) (lf 11007172644) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609204125884) (lf 8560172038198548529174) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 900812289283219496) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 9371900847131911159852) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 17248977012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375377) (lf 115459727441956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3342661) (lf 9076743947946906239044) (lf 1812045835)) (node (lf 128105521160359) (lf 1117024657037197379) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 9372062995410194464846) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 9127804936) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837190414786698) (lf 3457393) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11879702697) (lf 9298239960631389061144) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1157560353560641548) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 882783596854001678) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 828750302635278472) (lf 783709902542848024) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 9297996769550045495326) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 141298385125414) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754603131070) (lf 1107967979893473302) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 122606218076303) (lf 954857684640038947) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 8043744285419708792884) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 10805526636) (lf 8389369941) (lf 8389369941)) (node (lf 3326231) (lf 11140481062) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217707533) (lf 3457359) (lf 1107994367904022598) (lf 42334217707533)) (node (lf 1433773) (lf 8855139796094808195088) (lf 1433773) (lf 1433773)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 84671790792716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094074931) (lf 9371657643955939688476) (lf 4094074931) (lf 4094074931)) (node (lf 119861130461395) (lf 141296774627342) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955257345633878072) (lf 115458251046926) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426366930954) (lf 1143997876692082712) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11585104751533025091610) (lf 7896026211044618059816) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8191327264458147414166) (lf 1157533969039278148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 9076689881661633511450) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 1116988373153112110) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 8855401025763917086774) (lf 565315) (lf 565315)) (node (lf 6376087639) (lf 78074452492296) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 135251071254566) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 13221798021) (lf 3457321) (lf 901170) (lf 13221798021)) (node (lf 1324087979945549858) (lf 963872580610580538) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468216364308684866) (lf 8855419042361449857082) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778333) (lf 7231871349203642138632) (lf 778333) (lf 778333))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 16509747308) (lf 7527046280383705464964)) (node (lf 12684992653) (lf 6862900447727854010392) (lf 12684992653) (lf 12684992653)) (node (lf 52232104501263) (lf 17248092168) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011328954544) (lf 108861046964236) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680279) (lf 8043681221830785957916) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206611) (lf 10335821850) (lf 134705007206611) (lf 134705007206611)) (node (lf 1702429936633724986) (lf 7231862349700968775702) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6241361947) (lf 819741998096760862) (lf 6241361947) (lf 6241361947)) (node (lf 16980091061) (lf 7379508371979579588652) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 141300532723782) (lf 14564368585) (lf 14564368585)) (node (lf 3358987) (lf 1044925280483164196) (lf 3358987) (lf 3358987)))) (node (node (node (lf 110512261111941) (lf 3506491) (lf 9076689904751377694788) (lf 110512261111941)) (node (lf 31338833158153) (lf 1080977167783411747) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 9150666036628746534988) (lf 44535120437257) (lf 44535120437257)) (node (lf 1777873) (lf 108860778528776) (lf 1777873) (lf 1777873))) (node (node (lf 9961593097067841052682) (lf 3178861) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 855780697969049742) (lf 9150404799263056248856) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 882782501436162060) (lf 7583965263) (lf 7583965263)) (node (lf 138554908508340) (lf 7305586271203111387150) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 963857191877664914) (lf 963849490866397200) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1107989974287310998) (lf 8043537107742221467678) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 52232641470487) (lf 1044925284308811812) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243729007) (lf 891795197779296278) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34636696838159) (lf 963862685005930536) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 9298239971626505338924) (lf 12819292335) (lf 12819292335)) (node (lf 122060556427474) (lf 2105466) (lf 122060556427474) (lf 122060556427474)) (node (lf 3490065) (lf 134151425392676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10403029131) (lf 3260743) (lf 13288439878) (lf 10403029131)) (node (lf 101716168319113) (lf 1144046255204073539) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 9372081013107238862932) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 1044909887723470856) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3178869) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 6346391615862070296604) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 1157515273717448718) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371592886) (lf 78072573739022) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 972878685320454280) (lf 900803493189935128) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416639129) (lf 9371864810638310735902) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 141298385240102) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056895) (lf 91269800181786) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 1116987273641295907) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 8043618185729653817398) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 17247977582) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 7305793449980110340134) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9887797121271134789642) (lf 3277139) (lf 9076897071433748742214) (lf 9887797121271134789642)) (node (lf 1532079) (lf 9371720687753653223440) (lf 1532079) (lf 1532079)) (node (lf 59928551661581) (lf 2105377) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 8560027917512914272268) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 7852236853) (lf 6641602571436743295004) (lf 7852236853) (lf 7852236853)) (node (lf 119861130453138) (lf 141297310908438) (lf 119861130453138) (lf 119861130453138)) (node (lf 136905775456473) (lf 134149948997646) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194837147) (lf 783712101566103580) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 8855274917277769089064) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1157552660737228868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 10335666202) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 837768491234181172) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9150666024534118629430) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 82472499068936) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 13153894450) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 40133852274697) (lf 3391789) (lf 1044950569250865202) (lf 40133852274697)) (node (lf 100067236446375) (lf 1116994970222878778) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570236615) (lf 9150666026733141884986) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056857) (lf 891787497708077064) (lf 1056857) (lf 1056857))) (node (node (lf 1171471) (lf 3162467) (lf 999534) (lf 1171471)) (node (lf 1433647) (lf 6641584554839210524696) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 1157552656710696968) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 66528305913909) (lf 127552744914956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116695) (lf 702640709056036880) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 65424633258007) (lf 9371900838335818137628) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 1157559254988521498) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732019261) (lf 738672810448420886) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230797) (lf 963857187447791646) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 7896017206044386557996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564270233) (lf 17248698450) (lf 14564270233) (lf 14564270233)) (node (lf 3522827) (lf 107763145932836) (lf 3522827) (lf 3522827)))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 13154222148) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 1117009263874179139) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 9372081008709192351820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 9076689871766028861448) (lf 1712289) (lf 1712289))) (node (node (lf 96217938927759) (lf 3162479) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703087) (lf 7600959361861928157208) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 10805673996) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 7231817309306648477710) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1253401) (lf 1116971880478695440) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 6715425577628246376478) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 91270270042150) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243663423) (lf 10067230742) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664234464075638292494) (lf 1144006672785104936) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325167) (lf 9371909855430677545006) (lf 17114325167) (lf 17114325167)) (node (lf 120960977617050) (lf 1157560358258262098) (lf 120960977617050) (lf 120960977617050)) (node (lf 3277077) (lf 9076743930354720194596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1269899) (lf 3457353) (lf 13288554566) (lf 1269899)) (node (lf 6789194545579406164104) (lf 1144052852273938499) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 9298239994716249522262) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355549880520) (lf 9076897037348888281096) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16174686353) (lf 7379409283991684235292) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078758056002) (lf 1157533965415399438) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2039929) (lf 8560172033800502018062) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 927825091357073432) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622837) (lf 9150566932148176764958) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 1056818) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105599) (lf 7305793443383040573466) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 810743594935025710) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 9371864823832450269238) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 7748524314949199642662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112710479093899) (lf 3359063) (lf 14093746258) (lf 112710479093899)) (node (lf 1417261) (lf 9371909838938003128336) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 141303619682337) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 7305658327697637818380) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3557007385) (lf 3219847) (lf 3557007385) (lf 3557007385)) (node (lf 103366442524836) (lf 6862999529118679597084) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135158341) (lf 17248206870) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641107641) (lf 945833994321805326) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073885339) (lf 918820090991108124) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107771) (lf 9371864816135868874792) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 13288128545) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 9076743924857162055706) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 927840484519862324) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 9372080996614564446262) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 7305604282303086018568) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 1107993268392067122) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p42262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c0dd8b0701222ea43358389051506ee08787610ebe2ffc3aa862b07d60f5c2eb838b0c4606741e681bb02b207645a451d78ebe1d945fd876117fe18f431991df0cd22f7c8f191d723b6120a8f1c75f0ec62ff431c83eb07ca0d448f291cea3af1d7c3b18bfd17d61d845ff869b23ae1ac465251d78ebe1d8c5fe8beb0b0a1d845ff869b0eaa1bbc47b8783102e23cc3c087b30eca2fec8ef866917be19ac5d4863d0c660fa41ef91dd23ae123414e845d03ee370c12086b903fe2dc28ebc061011629e40f391d6a3bf1d7c3b18bfd0eca2fec3b08bff0eaa32846e0845308ba47748ef88cd0f0223cc8f291e317d61a6c2c286eea3c71d7c3b18bfd194247946e0845308ba35e46c68429142613e48f1857f08320fec8f3d0db10a147961a7835116e200fc55c51e399423704229845d0ebe1d945fd91dd23be23343c088f30ec62ff43aa86390c661bbc8f0c6990a51477e3af876517f61d5431e86330c561a3c25e84b7098a2f7c5f48a79091a039c25651dd85920b2c5b8803d14f1476e3af876517f61d845ff83ff17be19a4650845d1b81476616591d7898a03928eac3ff0a41474e5838091035547464848906a39f055c55c51cd8c7a0fac1f4808b01e9472e402884d911e21328e2d1c5178d472634e91c79ad60bc469e4d1f8ec21d7c5ff876317fa2fac34d8d1ea38b07fc18451c383fe0bfa8e0c037001546fe5f485ff169146f68ac88f0a3730fe48dbc6431096440e47e889e9a3f1d7c31983eb07ca0f7c68f91b900be002c0d58b07220634f418491b69a3f33343af91bb1a3e2c1a8ddc63307d60f7c0d54d1f9a3e1d7c31c83eb07ca0f7c07b830302a62f1c07f8ab89a3f065468f51b99a3e33343af863307be0fac0d48195160d46de5e382f11ad5440e3af863907d60f94881800f17d6055c0808ab8a36b017c00551b387be0f5c1ba51b180b606428d7c4e50ee7000c43b88c50ee546b60e38188a35718f431c8015001a11b28d4c029228320243c5c8fd0f15204e40991410831469e18d8218a34b158421351a381f6468602d800aa33f0be40fe519d8ebe184432041838766060c0ed519b85aa07fc12f51998eb615fc2f78622a32f15fc3ad8345074e1b048cac3cd0dda464e8b58840a30b133c8c2519187ae18ac0ed417982fa05e4005518f83d6069a8c6c7570b8a1c3c8c4c62323121d128c5c62322b646264888890a30707ac2ef9182a21f0edc887518789e616e28c2c3ff08c9460e3028640831b165c291418b831a00240c54cb98c0a45f48b846978eca135434b4cb5996a32e41f6518187fe1784242517f8eca1a5a8bec5d90bb6103a8bdc83f079945e63458684a2e313248b88640a2ef089412f5167a2ce0f328bac1ff04d145ce18f8ab4a2e31114253516f80ae024a8b6c7871139443e10d83328f8f443c3e3516b8f0223ca8b4c6230fce24244494899879a0a2441f8909103d21ae3c288990c45208e2e9866f051a11f4411889b10d5459e41e8911922624423eec7dd22cb23fc3e3487590ea1f7e47387de995f19743834cad85aa0e4c0ff8caf195a0fb28b1c1ed02aa18e41f651618cba1ac28afc1ff07260c020a7c1ed029d07560f481d48e67179c399515d83d207b4549512fa25e1f1a0aac1ed02a924163f1888f120914de47387ac8a5f14dc29786228e931d5c2fe8748a2b71d5c3a4515992121f9a8abc9091195455643a915391ce240243fc059052a024a43cc91310fd1de643c86a70ef2237245bc8fd116d454688b8214a29f2284321514d901e1f2e46287caa29700342464b798b5644d25bbc3e907be005c00a829c96e71d943b18b7916e6191c5bb5149911e21628a3d0f3101145163b787dea2870154884477d8efa204a8a0c77d10b544ce1f991328f5723fc3d5513f8ac204f2882c00f041108660f99105043144f642c888f102144ee417877522731dcc00151378022002a89ac3f30a7244ce20d84e52263214c897c8ff10e544b61fe912b90961da43b3c767000544a642588fd105143e60f990f8900f1df440344e387e6138a893d0db10e1449602790cea1a3000c86881fc8f7723f43dd5123844e0822890c04f032a05ba888c1f32221447e4478878a23b190c27188a52237231443b5119888e197a88bc643101623fc450511587e61394173911390f2223c418511185460862887c8ff105544361178216a21707cc18e90e78c86439c1735109802a002a883c7630ebe0f941eb86d30daa158c199510590161db441582e6a20718e431980170a5144060ca810ca1ff42e441550fd85c620ac3b6880b042d43ee18d8d08a1f30c7417350f7914a190a87ac82921e723f43fe50f1a1da439c32150ef8ec61d841f283df05fe1aca876c2f305c91e8647e87a0a1d70bd4874c64305ca439e45290e5918a20ba3b7c8e70edd438e0738055019d43863608c4ea1bf34cc1178da2a1bb1dbc00150db91fa212a86cc7630ebe157c36950d78432431e863880aa1ab190c45387778ef21ddc00150d3800643463fe88fd0ecd433e0ca8076a19b0034865c0550015432620d8853218f1db43b5c76b00054316321841b21872284860c8ff10a51dc63b890bf9146190a85ec56109ed42ee47388a2a17323fc40550b787e2361285ac1f3043142ce0fa82e289bf0fcc26f50b189820b24325868ca15f18f431c841d08c5) (q (ReplayFast.packedGroup 6 0xe165e5838521dd2f2e3af8761187e0e143b18c3d07ca0f7c18091c9179534ee22e840a98ff01640054c3b8eca1d8c1288660975b0c6c0dd4b578ebe1d9461d8761187e0f7c1f48385053a2eb43358d3b07ca2d5c6b34c7d8f0e1ee2613c01d193d2d5e17f8b5696ff06bc6724b5785e22f2a40ec059012d0e161c28013103a082414a83849637105453ed0c30c8520761c2806103ee1d7c3b18c3d0ec230fc3b28c3b0eaa207461384c10c8e29f45d681ff17961a74563865f1b852b1e3b187610d6529f6162866b07120a343479157103d20761c2806103ee1d7c3b08c3f0eca30ec40e801b007a29f40f382cb098a03943d8877f103e2b1c5e581ff175a19ac1c4828c958f1d7c40e803f158e00f45bf481d8ebe1d8c61e8761187e0f941ef881d0d321a741818bca904318f41f583e9013a026c02a80f2903b0e14009875f0c7a18e41f583e907ca31fc53e80f300aa207458d809b03fe353c5e5481d8c7a0fa41f580f3013e0e1403081f70ebe1d8461f876518761d5431c863307ca0f7c0438bad058a19ac1c48c7d19420a3440e88210f121e0c3f8890b02ae069c3948ac70282056430b8d05037e071c5ab4c7f870a004c31983eb07be035463f81ff013a025c02b81a698ff1d7c31c83eb07ca2f2c8e2875f01aa2dfe1c280130c660fac1ef80ff1636069c02b91be870b1d8c3af8c3d0eca30ec31c863307d60f941ef83850c8e19246138b7f18fe07fc5e581ab1636477c6a7c1571a9d477e01f8d4f81fe2b1a63fc75f0ec630f43b28c3b070a191c613864916fe347c53e8761187e18cc1f583df175a19ac664806b18fd347e31e83eb07d200f407a4c7f83562c6a519c7630eca19821c2cda30ebe1d8c3b2863307d60f7c0d58b1b0cc21d7c1c28bcb1b461d8461f8765187618f41f583e903fe080c12d8bad01ea347c53e48778eca1d8c1248660905f20bc6a743858ec61d8417486b30ebe28cc51a83850c8520be19a876d863a06ea1c2c8a10eda214c405889f0ed2212c3b1875f187a1d8461f869d18fe0e146d18a33146a1d9461d863d07d60fa4330865f044e096c124842901ea354c53e8215042e0b2c1fc91971af610642238d9085c720bc43b82e30d8213828eec89f0c85476e2bf86eea3af03ec29151cf8fce24243e951cd8f06233a8e2c157158d34f61f483df1a7a08146e0c00d053934f631e83eb07d2002c69e81ff008a01e402e80f09a7b0fa41ef80590539347e0c9827f0cd601ac04e8cc8991f1d943b18661007e197a5fec7650ec6370c69e825b0ccd2fae6488c8f085e327a5f4c6ef088223dc5eec8d110bd2c0e081810116052ea6009800a96e3005c008826896930fa41f2826104ce29e6007800a919707dc18448698f0e206a3c0c25b041106ee3b287630376197c3af876517f61d8c5fe81bb17ba174e3238da2879318f4319848883771d7c3b18bfd0eca2fec3b08bff0f022f7c33481bb17d61a6c3588dca837718f40dd801b0c722d24235864517d20fd43af876517f61e045ef84bd0ec22ffc33485d30ec62ff43aa83e507be29e4030847d10ca21a43bf87831196242c34783c9058a0b243948ba916e21a6434e91c496932fa420183f50ebe1d945fd876117fe1e045ef866918fa12f42e981bb00361d8c5fe875507d20f942238dc10c922dc41348267044a29e40308b4908fa473c432877f1126188c68f91bf852a025a68fc75f0c7a0fac1f480f3018602fc8df4a798ebe1e045ef81bb003618f41f583e901ea347c53c4be98376006c31c863d08ca1d7c3b28bfb0ec22ffc3c08bdf0cd218cc1f583e502ae148455c81411a0a03e42b0813896931d7c3b28bfb0ec22ffc3c08bdf0cd206ec00d863d07d60fa4004805700aa464468e80f319ce2d2453c81af015234145f4841d02792c1e07b800a8f031e045838dcb239a474e3b187610d61473631e8633178f0ffc2414b078ebe1d8c5fe876117fe18e431986990d362fac1ff85288f0306ec00d875f0eca2fec3b08bff0c7a18e4319866b23c62ea48e68a79178e123423680610122191458391d317d6473c8f08780a39f06ec00d875f0ec62ff431c83eb07ca16348e747818ec21d7c5ff838b0bae1d945fd84c50596079c3b18bfd0eaa0fac3c051d38ec21d7c5ff838b0bae1d945fd84c50596079c3b18bfd0eaa0fac34d85850f031bbc47888f30efe1e043f387b3112a0674070862302b206cc04f919116912f1e3af876517f61d845ff866b175206ec00d86390c660fac1f283df07fe2fac0ab8ab90202474a0ddc75f0ec62ff43b28bfb0ec22ffc31e863907d20f948eb86450c922dc40dd8ca108da09a4335866917522f7c0ff83ff178e1ae434e8ca483771d7c3b28bfb0ec62ff48eb864916e21d845ff91dd007e00f455c8a7903ca13140dd8bdf0ba619a468f806101ca1ec43bf886508f5347e3af876517f61d845ff8669199201b48ef41bb8ebe1d945fd876317fa475c3248b71007a29e401f8ab923ca477431e8633037612341ff91db1a3e2ea403591dfa3762c1a68fc75f0eca2fec3b18bfd0c922dc43b083e907be0a7468f81ff0d71476e3b0875f17fe1d8c5fe8beb0d361d945fd83e907be3324666866b0d722ea4145c1ff053906ee3af876517f613143b18bfd0b1a07943b08bff00c203943d887b30f6a1dfc3c087830fce207c3ea8843112e) (ReplayFast.packedGroup 6 0x2eb63b2875f05860af45dc826d17812df601c803b16f906fe1f583e50ebe1d943b18c7101fe2b4431c815306961d84639869d0eaa23c4375883f0fe60e2c0f181770c7a0fa40ca80db18c204a40958b6703760ea40de83cd013e03645d640db91261fcc3b0875f0eca31cc2eb81e302ee1d8c63887550c7a0fac1f486c10376049c5b385fb0c4606fc04f80db175b03c454148998ebe1d8c3b28c71024a048c63086c103751e2601a803316f905de3b0875f0eca1d8c0bb8bd31a46481c56880ff165a226402b800b01f61acc3c448998c660fac1ef81a6851b234440b417782ee348c1f283df05fe0a5410441779a461d7c3b2817716ce2eb49038ad10c7a18cc1f583e907ca0f7c17f830303ee21dc12381ff17720a3444c81bb022208948de91ed238e04d400480f7034e024c15880f2a38f1d7c3b1876518e218e43158d090ae2477a8dec7630ec2146435848998ec21d7c3b28c73071205dc5b38bad0ec631c49038ad106a20794030875504362f041d582b9113146ce07b881f80ae002a146c7610ebe1d946398bb9071205dc5b38bad0ec631c49038ad106a2079403087550c7a18e42368c2f17d6108c8d9821b17820eac15c83cd107e1dfc40f828d187a480c1c251b38ec21d7c3b28c73071205dc5b38bad0ec631c49038ad106a216340f287550376089408883a923662a0c161801f079a052c42087d591ea1f528d9c63d07d60fa406180f29a471d7c3b2920715a20f941ef8013002a348c6a9c2ff158d348e3af87650c7218cc1f283df241905de41a87650ebe1d84639876318e20f941ef83d702ee348c19b812d0016004c17f8bd30d3a2b1c8e34d2382ee20d45d6875f0eca481c568863d0c7218ac1f583e507be0f5c19881dd1a46002c8a18013001a0bfc6a990d908ca30bc5e58bea9adb47946c84d538ec61d8431c86330f12148435c4d238ebe1d941eb862b07d605dc5d6833103b2056435d876318e2481c56883510b1a0794030876118e61d540b980fb165a1e242eb838b0d3206748de86ea82ef1d7c3b186d502ed1e263af87650c7218cc1f283df0606148c9044177837620d43af8765240e2b4431983eb07ca0f7c3c4800b00260bfc5e98177034e03fc5964b0390820f320bbc7650ebe20d43c4800b07be0f9400982ff17a6481c568876118e603fc596808d011e05d40bb8385184631ac61e870d05c240ba3c4c75f0ec61d9463886390c560fac1eb87890d823184097857101f6076241ac3eb00aa47aa3c4c75f0eca481c56886390c561e2407b80fb1a1215c490847898c560fac1eb878903b105ce31983eb07be05cc0d34789821e2eb4107875f0ec61d94638920715a20d442c6875507be0f5c58186990dd623bc3c48835064a0e841ba8c22975b1d943af876318e2483c5d68059001603dc6a98b67025a04bc0dd8c610dae1b046918d6d2366377490ac36d1845354e3b0875f0eca31cc1ef8bad241e016400580f70c660fac0d38b2d0716481c5688b030d32043c3b18c7106a216340f2875507d20f941eb92150efe1f4c41f88f102961bbc375801b0c8a1aec1338335171606ec11d8d52a42b1d843af876518e60f7c5d6920f00b2002c07b863307d6069c596838b0bae481c56880f903ca018431587e7033a05742dd8c6a96071d7c3b286390c660fac1f283df01f203dc1818523034e2c0c62a4bada41e1d7c3b2920715a20f941ef8cff00b2002c5d6830324271d943b187610ebe18e431583e507ae0ccc35881bb022a318427491ed0ae12eb63b287630ec21d7c5e986b30ec21d7c3b28c730ec631c434e8baca4230454630520f8eca481c3b183e907ca004c006825f218619848d5520d8a520c24904cc5502062f4a8c9d19307990a263bf881f0511481e90292090eca1d7c3b18c710242481c092812301ee2d9c5968c6103761b5c3608d2302b646cc6115209a41231fa905c9131069482631c83eb07ca00340ab52078c660fac1ef920501ee069a902c3eb07ca18e40a952038c7a18cc2415169a2d20672900c63d0c6612128f4c8f911361f628f2cca5086235ea6e6c64b23c935ae09581549aa70ea41e64beb9b9a2fac6b784351aed2eb66b58d5307ca0f5c683833317592df63b2875f16fa191c8f44b7d8eca1d7c5be8c2ea2eb0fa41f29174984f192461351ff8c4603843c18896a3fb47ec44847838f061ed28fdc9130fe147e63b287610ebe2da43348b66a3ef1b2c8fac82b11c723fc47151f386da439a694c1f103ea34a28f8c2470415455e3b1875f22ad47be31c862b0ae243ec6a751ed8ec61d7c36a51eb80ae46428f0c7630ebe0f941eb8333066a455e2b586d2a1fb07cc87e50fb8eca1d8c3af91e09b9b2fac21d90fa9acf36346dd85391b9930f63b287610ebe30f48ab8c72905f359c6e683e507ae20ba8f4c64d17152df63248b7ca3cb008464f4ad395a61b0456651e38ec21d7c3b18c750eca31cc31e863908da30c4323801f193d47868e4866918e2477e3608c60a3931d8c3b0875f18ea1b0463251c58ec21d7c31583d707d607745b4876318ea1d5431e863908c633946bb8d891a0630c40dc842d0c461bbc8b58894a2af19b45dd4c3d8eca1d7c61e50fb88623622861c7650ec6199c3af8c7115a22e2c617864d0046327a6a7cd6d21f6355261ec6690cde2ee25e5c7650ec618f431c84650cbd))) (q (ReplayFast.packedGroup 6 0x3322394c449008917ee0b1815b16c511f631e863323c212241c2847d23da20ba23ec63307be0fac0d480c50ec21d7c3348d1923f22cc40ad8c24874f03143458da685c70fa41ef829c851705dc538807114ed05de036806f15f9037606287630ebe2cbc57a8a71184e2a42062c7650ebe18cc1f583df02ee03140d58b2c818b05dc3af87650c7a0fac1f483e507be0f5c062810f01ba03d48b18a8315a20e9c1c2806d0282320a0dfcc3d199106161f483df051503760bb863d0c66037417181e30ec21d7c3b28c730bae0e2c0c281bf033a17ec56880ff17a6031408781770c7a0fac1f483df00da01c45418bb901e20a7402e800f03fe002c909847385620882171c75f0eca17ec1718ad0837f1d7c3b285fb15a206fc34c82e381fe04945e941bf8fda1e1448687e70efe23c4449875f0eca11f462a85fb15a21d8463985d707161d8c638858d06a203fc5e9817714ae29543aa863d0c660fa41f283df07ae1bbc37587290c86122444f88a5070a1da43ba8c3d10960a740ff8b8b0c9a0fec0df8ccd196a146465982e3198906fe0bb87650ebe0614319863d09120e1468c83df07d230f414e800f0d761d8c63885fb15a21634062810f0ec231cc2eb81e30eaa18e43158473037e188c07d85410ae231820c2c0c5021e1d943af86330c560fac1eb815903b22d9c0ae818488fb1d7c3b280c5021e18e41f583e5020211f23e9c0a919cd1e2631c862b084615ba2fdc0c5021e481223ec15315a10f262738520818b03141d3c1770791031606281770eca1d7c1f483df070a0a745dc8c3d00e23322062c1770c7a18cc24487650ebe1d84639876318e20f941ef80c50d321a741818bd2837f05dc3b2875f0c7a0fac1f4806d150603c406dc05d00150316062877f120e1f9c3b0875f0eca31cc1c585d70eaa1c9406d87610ebe1d94639838b0bae078c0bb83df07ae06740ac8375242a32ca06dc75f0eca0e1406d800f02ee18f41f583e9032a01b454180f100ba002c68c80f719fd06f661e8384830b16f4635418380b62c1a092c3e507be0c0a06ec48916ad036e062877f0ec21d7c3b28c730ec631c406d86990d3a2f4c3b2875f01ba315431e83e907d605dc07a8a8310ca1d8463985d70c7218cc1f2812502ae14a456883f507fe0e1403684bf030611f206dc7650ebe03143bf80dd18aa18f41f483eb02ee03d454189070ec231cc1c585d70eaa18e41f2872902ae2b4407f8bd3024a036c23683ff070a01b40c1cc3d190607fc00e8b8a824b1d7c3b283eb07ca18e40ab8ad101fe2f4c31e83e902ee03d45418c2f218604940ff806b177103763b2875f0c720fac1f2810101b904963af87650c7a0fa41f5817701ea2a0c31c83e51906007c06ec15715a1036e3af87650c7a0fa41f5817701ea2a0c062877f10ca1d8463985d701b60fd41ff838500da12fc23c40db90ee1d7c3b2863d07d20fac0bb80f5150618e4319846501b601b42468b5681b718e431983eb07ca32ac0ab852101f215848f08138818b1d843af876518e60e2c0f181770ec631c43aa863d0c7218cc1f583e90fa623c406e8bd3018a2b442c683510296006c08080f518aa2a0c00e801f171630bc09281f703fe2ee4035818308da036c294418385860fd41ff8385097e208a092c75507d20f941ef830904d2036e34c86450ddd031631c83eb07ca054c47881770ebe1d8c3b28c710eaa18f41f583e9024a31842bf80c5150603d45be803900762e2c333834f198e1bb40ca80da818b1d7c3b1876518e2049463080dd17a606f4062834f030a2e2a062c75f0eca03745e9812518c220fc0f187610ebe1d94639838b0eaa23c43b18c710afe06f41e688930c720fac1f283df02ae0614062800f0f120c2434c86ee818b0fac1f2863902ae03543af87630eca31c42bf875507be0114062800b11320c0c34c86ea818b1d7c3b1876518e215fc3b08c730bae078c0bb87550c7a18ac0628b670bf60eac3118bc1097e12e45ab8c4d2402031c22484a6818b1d943af862b07d6049c0dd83a1074e308c5e080c5030506161f583e50c72055c00d875f0ec61d94638857f11261ec43b08c730bae078c3aa803f006630bc26186232332038c2fd8c6b013e2d9c0909191030a002a0dec7650ebe0f941ef82c705862e2c8e18bb8824b1d7c3b2883f0ec231cc1c581e30ec631c43aa8129024a04ac5b381bb068a0ea41e6875f0eca1fcc0f181770ec631c431e863907d60fa41f28157037e348c541803901e22df4333809f198e06540de4d238eca1d7c16382c3057a2e2c5dc8bc100660f1e136800a837f1d943af803b007e2a0c1638b8a81bb20fc3f987610ebe1d94639838b03c605dc3b18c710eaa18f41f583e9069603fc56881bf0c3215fc2c48c61185e4814094812b16ce06ec1d483cd038a027c0788a83078e03725d6c63907d60f940928152878f1d943af863907ca0f1c16380d91716071401f8b670252055206ec75f0eca1d8c63881bf0b1230bc2bf8c610c3203fc568834b107e1fcc3b08c730716078c0bb8755195604a40958b6703760ea41e681c5058e03745c5803f190506fe3af87650ec631c407f8ad106961d84639869d11e21ec40f187550c720fac1f286eb0dde04140ab815318aa006c3c48899001606fc5be8a831a462eb40724d2382ee1d943af84bf09862d5c61783ff2401) (q (ReplayFast.packedGroup 6 0x1d7c1f283d705150e163b1812f054f1d9432f412f8ec21d7c3b18c75018a0fac31c863307ca0f7c15381a70356015c1c2815715aa04bc6188647193e007c0a08a871a060204583412f8ec21d7c3b18c7507d60f9431c838502ae2b542c6835107be18cc15381ab00c2069c02b8699018a1d5431e846d23560fd48de800b02e605ec07b8b6918da04bc35d86eb0d6223c41ff8909187e219425e85c708f10e161ef863307d60a9c0d581a700ae056434c87610ebe1d8c63a80c50eaa18e431583e500360034005817901f605cc0bd80f7184a2da46368153025e0e8c0f085f515aa1aec1a8858d0dd61ac4477852112260fd43f8847d038230c408984490dd10b8e6138b8e854f1d7c3b0838517aa1d8c63a80c507d618f431c83e907ca14bc153815708da2b5461891e30c8e2fac54382e3193e03740798023028201545c78d0304d203e4101800a854f14bc3af8761070a2f5459881e30d321d8c63a80c50eaa18f431c83e507ae006c2d483510b1a1f9c323864918622e3c2318037007a037454380610596131407287af0f6e1ed4489889b11a2209447c87d70dd6052c35d810f0ff6002c41a8b69022604446328bff215e0cec10d8c51041e2f0c05483ab0cfa0a9a3fdc3e507be00248e180928fcf1d843af876318ea16a42c68351003614bc59881e30d321d541f5862b07ae0b8c377810111f2315c44d87d90296043c3f3800d0ff6002c07d84eb03b2346c636815d16d11fee3b0875f106a015c02a8b6916fe346a3f3c7e70ec21d7c3b18c750b5216341a8801b1662078c34c87550dde23e444d87d90296043c29782e31aee0e145ea863d0c720f941ef80dd0f0e331c2318d8901f60664618842b238a016c5a4824705fd1f9e3b0875f0ec631d434c85a906a216343aa86ef11ee234440b801b070a2f5406283e507be2e3c164824103ee0bfa2e9c477091a30fa2d4c01b0a5e1d843af8b3103c61a643b18c75018a1d541f5863d0c720f9456a81530b52118c01d803f01ba2a1c5c7806105961314324834f01ca0b8c3db85611136319447c91da8b530fac1f286390ebe1d8456a81530a5e0e145ea8b310d321d8c63a80c50eaa18f43198c310982191c2c482e301f216a45c782c9069e1bbc47988f5119a1a3c69e8c3d090630fa2d4c75f0ec22b54019800b00be01643c342e38ec21d7c31c86330a420b8c62b452f8ebe1d842978c31018a1d843af87630ba631d2297d1bd0ebe1d841c28bd51662078c34c876318ea03143aa83eb0c7a18e4319862b07ca14bc0ab846b15aa03741a8858d002a1f9c61f8821097a17548ba8b8f0c92309c64f8db90dde2a1c0a088f300f2340c47a800b112a03dc3118d1b0b5216e463647e78ec61d841ff86b08a5f1d843af876318ea14bc360c34f06a22e3c01f8ad48a5f112400d91bd0d321d843af876318ea03143aa86390c561b0456a858d0a5e19245c7803d150e0b2c26287fb0dd61aec2b68c650fce078c2ea806d01ca1ee43da884911a222743eb86230a82052a3fdc0c5098a0b2c3b0875f03c623cc47a87b301ca01b43f3c101187e0ffc62b452f8ec21d7c3b18c750d822b542c68449003646f40f18699018a1d5431c862b1b721bbc08088f311f2315c47a889b07fe22543ec8c3f029612f42ea810f0a5e1ba62b78c648d83112400d91bd03c61a643b0875f0ec631d40628755007600fc5438b8f059613143248db91b121b0437488f30d6223d41ff87b3187e01b407246c18ec21d7c31c862b0d7614e42b68c6488fb1304323858917d10e163b1876105d21aca145c33705150b8e6bb85011b710a2e23e8bfe84e73734618412f8ec21d7c3b18c750c7218ac1f283d70ae20cdc63281bb0d82045c68440dd85c60374139875f0c7a18cc1f583e907be06ac09780f70ff60e140df828b01e203d40e3800b0ebe0a2c008802d0fce208e2b081368ff705dc90041bf837e0e120bbc7630ec20f941ef800b080a005c17f86b8825f18cc31e82e3025e12241f583e50c72054c1ef863303561d7c31e83e9070a30f46828cc902ee1f9c3f680f51942050453347ed8022112420547e7987a36ec3af86390c6614846bc8501163e01c45d7412f85c646f4900812f070911f63b0875f239211f4632477f91361fb2171c0dd04e61d943b1863d0c7218cc31583eb07ca0b8c3bf91e1037647b441787fb001603dc07d87e702a6353c2b88b57091a2b1c0ff883f10961984411484b8892011a411c75f0c7a0fac1f480f51096208c53f484b8ec61d7c3608115171a2a1400e8c86907f1d8c3af8ad2904703143b1875f18c6309c5c147fb840a2b1a3f3c0f701f647ba3bfc2e30ec61d8435981ff0bf709bc110447d822a342206ec3df07ae0dd406e41a983522ca458a816915dd06a62fd8b5102ba307206ec6330c7a12241c280dd025f30f46d340dd8c6618f424483850ec61d8435886b30fce0f7c1f581a904e603143b2875f0c720fa4137829d040a07fc005866104421fec23e91e10a4203f409081bb23da102c097882f089243ec3348d1901ea03746ee877f18d91fee31583eb07ae1dd40ec847c8fcf18cc31585bc8f0f331c0ca8d1a8f0b0ffc246477f8b560654662477581f242f2139c05d04e51da63c387fa84e7017c139863d07d20fac078863307be06a43af8489070a30f43b48cc902ee29c23b4cd1d032a) (ReplayFast.packedGroup 6 0xf5c00d80870c8a191c3248c31171e0b24231803f007a00dc56a8a8703ca0d442c684c50ba603943db87b90f6a226c42488d1108a22743eb814b021e07745b4811318ca15bc0cd81b7034e06e607d881e836f03743b0875f07ca0f7c598810101fe315c5ea83ff061207fc04e419b8ec21d7c31583d707d6043c0ee8b690eaa18cc1ef8ca9035606dc0dc8b31079a066c31145d38ebe1d84062876318ea021c3238c310c922e3c01e8a870ba6091c1c245d380c203143af87610ec631d40438647186219245c7803f15aa125e06e87610ebe0fac31983e507be06ac184847d966203fc5ea40878ec21d7c3b18c7508fa1b0423e82c9092e1174410875f0ec2021c54381e70036205c44d87b701c603942e988d51092206c46788d111ee1d8c63a875510322e3c01f825b15aa163428386ee8ba7018406287610ebe1d5431e86330d1a1a3c3ed85d31add206611f820f0709205e3af8761010e2a1c23e84970592006c3b18c7510320e141078251171e0d3c11f408788fa125c22e87610ebe0fac31e83e901e200ec56a8817104a315c4178bbb010e0404598482f8ebe1d8461f80dd018a19b46e587d91af1209606e86390c6614a240bc7610ebe037431c86330112205a410c0dd0ec21d7c06283eb0c7a18e431983e9098a12f45438c3f01e200ec0448ad5102f2cc43fdc1010ff5125e23e82c9018a1d843af87550c7a18ac6728d890fb6125c34684b71041125e23e80dd1b860b2400d87610ebe1d8c63a83e507be233c46a88d11092206c24b8ad5007e2e3c1a7824103ee16a618482f917a9125e3eb88f718f636243b0875f0ec631d43aa86390c560d442c686ed02961aec2a1810f0b510b2606287610ebe0b241658b8f007a2a1a23ec01b01ba1d843af876318ea03143aa8c310982162423e8ad5092e370c6728d890fb21104430889b11a61f6c34690b105962e3c01c8a868fb71d843af863d0c56126441047d981ba1d843af86390c660fd428687fa892f1d7c3b0847d15aa1d8c3b2866704a200e454383858c7a18ac1f483d7070911f623e810f0ec21d7c3b18c751862162406284c100361d943aa81e506a2052c3ec87db1136212447c88630dde11041fa84970cce096c283c0dd0ec21d7c3b18c750c7218cc1f283df061214a45ea869f18ad125e3b0875f0ec631d43aa83511862162400d847d021e07940a580c509821f6c4248863087e227431e862b19ca141c31184971041141e06287610ebe30c4260801b0ec631d42c4810f03ca0d440a587db1092218c22083f50eaa1f6444d88f90dde037431c86330a0e1fea23ec7610ebe30c400d80dd07d618ac1eb81dd16d2481456a847d1b86339440b8d0288fb1d7c3b0920515aa30c400d87650ec6199c12d88250ec21d7c3b18c7506a2037406287550c7218cc1f283df06122f5417c847d07ea040c3fd48258ebe1d849028ad50c560f5c1f581dd16d230c400d80dd17fa33c466b88178372205a410c4ad18a1205e0f087610ebe1d8c63a8589018a191c26080dd0eaa18e4319862b06a2044c63285750d761bb447988f711ea234444a885f0c46110428583f50ff714a462b4385895a0adc3b0875f18a203145e1867d0ec21d7c6288bc3015633a2145c89b0f6d05de16584c501c104be0ee81b916d1037609786450d321d843af876318ea1d943aa83eb0c660f7c06e828b070a1fec0d58b31102e2b541a8858d0dde23cc47a87b302ee347c330417783c6006c06287610ebe0fa41ef8a8700820b2c262825b02ed205e0978c8f01b91fee09780dd0ec21d7c3fd8c8f15a91fee03080dd003604bc32286990ec21d7c3b18c75018a1d540f283510b1a1bbc47988f50f661fec8ec8a868ff71d8c06e812f070a1d9401e86608b5315d463242a78ec60a9a145c0dd003604bc32286990ec21d7c3b18c75018a1d943aa83eb0c660f7c003800d158e06ac59881e3051630c433384c10b1200cc0178ad5150e0d4416586ef11e623d43d980e500d634f45dd428b8ec21d7c1ef863307d600340d58b3103c6003c00d812f0c8a1a643b18c75018a1d541f4803500622b5454383510b1a0b2c26286ef11e623d43d9817781ca01ac14e8bba81bb0fac31e863907ca0f7c0ab8385051605dc563846501ba061400982fe830b1d7c3b08ad507d618e431983df2366069c598810118ae148407c8561001620d409b41778ec21d7c3b18c7507d60f9431c815715aa16341a88699025e19143aa86ef11f2226c3ec81e50516043c0a5838511e22424432863d0c660fa41ef83f50ff605dc1ff8c3f0b5206ac07a8b31150e03fc00e806d17aa2e3c0c281be8b53031425e87610ebe0fac31983df00c246cc0d38b310baa11e20bbc7610ebe0e143fd83eb07ca18e40ab8ad5051618cc1ef8c57081e040459881a7035601fc07b817685170e1431e8639051616a423287fb8806474a2d4c28b07ca0f7c06e80131aa50a2e1c287610ebe1d8c63a869907d60f9431c815715aa0d4409786450eaa163437788f311ea22540f280c50c660f7c2d480dd088e0a2c20e8c51096e1ac429084e709d231b400585f100ae188c0d385cb16610a2e3af876107d60f9431c815715aa1d8c14547e780ae16f22d4c3850ec21d7c1f583e50c72055c56a863d08ca46f42d446e98ec61d7c36945a98c7218ac2b7852f8ec61d7c145c6d30ec2)))) (q (q (ReplayFast.packedGroup 6 0x1c9e3608c4b0e163122360c7610ebe30146048709180d1a3e0ae8baa8d1b2eac3858bb28ba719fc33e80c48b5307cc8a8452f947a190a05dc1af0176000c3b787ac8a0f0e640db449785ae03c223ec6830c921b1a234c4d905be03ca233c4670c6e11a21c2c39d0e610b8e26384a68593133c2ed8640854f1d74346427389ae03c20dfc76106be1aac38141b783d606aa0d3c38b0e4d066e0088d3a82f71894314848882e7164430584c90c8105b631191fd038904be001914502d903762ca8152806f1d7c3b080370335021e14e827c806f06fc01b8055013e1d843af80c507d618cc1ef80870036039c0058a87025e079c16584c501c62cc43d781a702f205cc0bd891302b230945b48c6d0fe20e8c2fa81c2810f03741f283df0ebe1d8431c80870c6614a462b876318ea06dc3af876107d60f9431c815715aa037404386330a52315c0df83df194a04040a08b311a0e46cc0d341bf810e00340098384833746ec598812f810e03743b0875f0c7218cc1f283df0a52315c082819a810f00dc097805d010d04be06e87610ebe0fac31c863307ca0f7c0088015002e06ac184815708f9021e043800a824b204c10b4087824a1d843af83eb0c7218cc1f283df025e11740ab8ad5037e315c0808b31010e06aa0dfc0dd0c7218cc29184e901f214ba097c2a7024b03743b0875f0ec631d4062863d0c720f941ef812f037e315c09286470c9230c45c7846b007e2b54081819a824b1d7c3b081bf18ae1d8c63a80dd1b861a7c0928bd4837f0b8c24b812f006e027c06e87610ebe1d8c63a80c50c7a18e431986470c9230c45c7846b07fe100c01e801b059230fc0058a87097a079c07187b91092227429184e909d6319463685c7233104be06287610ebe1d8c63a81bf1862191c06e86390c6604bc24b8017081a002c8eb80c50ec21d7c3b18c751862191c1ef83d706ea346c6b287610ebe30941b68dc8837f00dc22481bf002e036c06e87610ebe0fac31c863307ca0f7c28380f701f6054c181852304e5141e06e87610ebe0fac31c863307ca0f7c0ab81a7060611f623e8ad4892f017401b42e381ba370c3b0875f07ca0f7c1818d6505ea2f520dfc7610ebe1d8c63a80c507d20f941348b8f0c9204ba03ec7650ec6446201bc07d006e06fc1718453088e0e1606e87610ebe0fac31c863307ca0f7c18481570a5209ce1398bd485c706fc03e803701ba1d843af876318ea031431c863307d20f941ef8309025e2f543248b8f04d2112401f852904e72b540818c56837f01f43b0875f0ec631d40628c310c8e0a9c097c0dd1b8634e43b0875f07ca0f7c2d4407f869e090203ec1f7006e03743b0875f0ec631d4062876507d618f41f483e507be01f454380f301e2003c0978c310c8e2ff40df865f00fd06fe205808b030b0c0c106412f81ba1d843af876318ea03142248453007a01fc5c786491b8501f601b80dd0ec21d7c3b18c75018a0fac31c863307be01f4007812f03562cc40c2844908a614a403f8c571b863334082864900d62f545c781ff177506163b0875f07be18cc1f5807d001e04bc0d58b31018a03543b18c750c720f946188043008a191c0a9825b0f0e03dc8da412f8036031426282cb03ce00dc20887610ebe1d8c63a806101ca1ee43da884911a2227443187d7025e30c43238589087d04be00d803701ba1d843af876318ea03143aa83eb0c7218cc31583d70892114c2948c570b0a01fc6758dc31af619242848b8f0c4600fc56a818506a204bc0a5407f8ec21d7c3b18c7501ba18e4319852918ae140c3ec8d751aee1b8486c8d7c80fb01f4009807e836f1a7c0cdc30317a901fe3b0875f00c201fc61883eb07ca18e40ab8ad501aa00dc06e876318ea031431980871662040462b8529088e06dc171407f8ebe1d841f583e50c72055c56a80dd0ec631d4062801f0a0e1f64652407d8ebe1d841f583e50c72055c56a81f701ba031431983df03562cc408080ff18ae2f54294807d00d601b45dd8c3f03fe0ffc5c78a3304e501f61fa87610ebe1d8c63a80c507ca0f5c6418507003a30c45c783ff195a06fa01bc7610ebe0fac31e863907d20f9401b80f3150e01f40ab8ad5092e066c03f846a833701f43af87610c7a0fa41f5803701e62a1c3b18c75018a30c4323819b19ca327c06b8cc683371d7c3b0863d07d20fac01b80f3150e01fe43b838480fb1d843af807d1662018431e83e907d600dc0798a870ec631d4062863907ca055c56a807f03360fd42838c310ba600740db8b8e8ba700dc6428c910fb6328a283c58d098a0b2c0f38647003e039422087b91092218a0cdc75f0ec20fac1f2863902ae2b5406e86330ff501fe06e87610ebe18f431c8015002611942838d6d186101f63b0875f00fe174c5b4807d0336002a2e9c7610ebe0fac31583d703ba076c8d9819b802a023c046882f177501fe3b0875f033630c431e83e907d600dc0798a87000e03743b0875f07d618e4319862b07ca0f7c0ab81a715aa46cc07d817b003e148c2b78c6d1936315c26e8c6480fb1d7c3b0863d07d20fac01b80f3150e0314315807d00fe129c5dd8c3f18a219b43e9419b806e18e431e8465002a021e06e87610ebe0fac31c863307ca0f7c0ab81a715aa015c00580fb031a0c0c62b810317a900de3b0875f0ec631d406283eb0c7a18e4319862b07be) (q (ReplayFast.packedGroup 6 0x1984214822715e900de09883a7030a06f46c78d971b261cdc01b87d9237a364438d8d8c837b18ac31e8417095a18cc0de805f04f616f46718a7f0d8236da0dec1310ec60e9c3b2865f030a1f6429780f90ba614ac33081bd04360c2c21488771a520fc420b800b16ee09f45418367082a214c47f882b05ce35822e9c6330c5613dc27985bd080646d20dec1850a5e04c407c8763074e1d9432f8c3b0cc2089413c826f001621842e98db70a5606f436d452f87ca0f5c19b852e8fb330ec5e546db874e061443b8d2907e2105c6748a7f2189174e1f5863907ca055c09c452f8c5618f420b84ad0c7215d454187d91b65105e0c281310c7a18cc31583e507ae01741588817066e03e456984a50fa616f20c2c85f07e20e9c3b287630c7a18ac252865f0cc210a41138db7030a209453f8dab082e214c42c88ff111e22844088d6103ea14bc6aa8ac704290616319862b030a16f402f88f707ae0f9419a863d094a18e42e941859b6e0f5c1f283350ec60e9c3b286610cbe18f431584a5026218e41f483df0db6209453f87db0d821fec13d827101f2470412f8465237a005c0c246db87ae0f9419a813107be2b4c07d8d611b660dd436d4af59a961c9e1f8872695a701743b183a70eca198432f81310c7a18e427a91c10016100c23248c191fe34a48a7452f8ebe1cdc29747db8ec206ec5f3870917c5174e2e985751b560f5c1f28335104236cc3fd81bb0edb1cdc6db46db9b6e352c18e87868ba71f6c00541aba1821ffa098cd8515a60e9c3b287630ebe18e4319862b0cbe19842db8429044e174c36986d50a5615bc099813106160cc40d586db1aae1c9e0f981248db71c9c6d541ab8ec60e9c3b286610cbe0fac31e86390c660f7c1eb827b06ea4704005818908ca00540d545d38ba618e4315856d0ed9174e6db8dab0c6618ac2db86390ada1b6c2e948618c7a18e48e08af48edb21846db83d707ca0cd46a58db30eda358236dcdb30a72367a1d3cd850ec61d7c31e862b07e21b6c1d386d30a56158c2529107162a2a0c20d885311fe22844608d60962b0fac31e862b07d20f941eb805d05622a4411080cf03b203ec005802f04d2004c07a4a9180ba0ac406948c183ea190a41fc1f522290e9e36d83a70ec61d7c31c862b0daa1b4c2b783311a95206e008846a8db71b6c6db47d995221d8c3af883e8db718cc31587d90c7a12946d583a71a96206c54186c10b7a017c47b86da90370f941eb805d0562205c57e881b025a0cda3eccdab074e1f6431e862b094a352c1ef83d706ea230454180fb00be1b6e6d18b150ec61d7c31e8639018a313c324864717021b6c6144a8394fe338a460c3e507ae205c3da833690370fac31e83e90562033c13e82210016020c01780f48fb30e9c31c86330c5615b46d585b71a96174c5418b1f1acd1ed602f82b10fa5174e31e862b094a0f7c1eb88c10f6a29fc2e9837519c636cc02f82b10e6e1f6240bc2b10449202e85c90b48ee31cdc3b846dba38211aa1d3cdb71b0a0e9c10791070db636ac40587278c6618ac2db863d094a1b0453f8d6119c6017440d86330c5616dc3af89011a3223c41b6867918391b06360876f0e4d202e315820f220e18f42528ad30db61d8c3af83671016174c6b0821906161b52405c3df07ae0dd402f836703e61d8c3af8643114223fc429880b08360a7c151852b0fa6205c66e47278ec21d7c3934b1f8d16031458ac7371b652bf602e80d2874f36dc6d58db30e6e0e9c6d14af588021192542d0c110551b6e3b1875f0c7218ac1f283d7066615bc36d480b8ec61d7c429880b08362a1485a4aef8f0e0d9c10c4a3383e228ca56ac54308352b4e1f883f31b0d2b1e6aa82a31ba502ee02880ba95231d8c3af8a9121c206ea548c6bd0d862f92543c6e10d912a16295830b0dad23a646288e883fb07c40fe4903918a240a41fc83f188d2a0e6c48dc50a7236e244cc763113129fe53f8daa913322645c3864716f529fe24c8d8494ef07d41734a7187e2105a533c083053928ce0fe87fd8c86440c3fe47db838e1f6c06649078e6e36aa480cd9f0b56346247bc6330c5616f4479c0fb0b6d20964128cee8f0f1e1c3b7876103761e1c3858bf491e31d943b080c518d21c2c60b48cf8e361a2c529485591522152466c0170411228e38d86430e2a454c45148c18ec21d7c6228c470e1231023dac7610ebe1ed43b78c150e12304a454c8e71185229639b8716837b36cc6d3873703791ed63b0875f0f6a303a3b8c7170ee2240244fc1f521cd22663b287631856319c3268b8490c707d48f9486187ae0f9419a87611bae35446e98d691b7a07cc18e853903762fc438587092229217e1eb83e5066a363c6cb8d931a861db46ac484b86da086240bc8170dad20fe5f086bf188520d629086b08ff71fec6798d4f063e35023d6c7650ec61d843d6482f8e2e4554272482587ae0f9419a8ce919b233b466e876d8e6e1db2410c0f7038e04f240dc0f7038e064240cc48f16f1205e18590e690270fc486447fb9a9e0c741918cf68fe3445c10b47db87d618e41f28135005a055a3eccdb31b0a1d7c31c862b0fa633fc2ba8543177d1f5e39b86868fa7071c06947b991fe23023dbcdd91b7e46f46be47b598b61c2c62e47af9152190a3d6cc6f1712193461647878ec206ec5eb870917b11dbe387870d006d) (ReplayFast.packedGroup 6 0x331e18e90b2998b1b843514cb589a245fa659c59b02a532be16c8694995b0ba41054cab863a32a610b822719453296474880e994730a41054ca19d7e10c46f34c9f9d9e10c46f44c9b89a60112648c1ad023d323e19186ca990f14e420c4c858bc21222641c4cb084531ee124822098eb459c3a34c7386b6099a638c25918db0bec1054c6b89a6125a632c0132195318e12d84530cc531862708c5d8852316e295842498af14ac20d4c55a2ee0872628c45d17c9027689483fc813302740028098989f434c0fc4ad386b21c0a19ec4f509de001c2958ad286730cf41e88338989b10bc1fc4c4b8466085a624c4470815311e28c840e987b30f427a4c458b2215d2621c8b723b9310628c8c3f89e630f6003840e9877093c1104c31a2560fe2617d14908350c9e1278327044530a617490b2984f132c34a4c25a2921062611c68b0ca530761268220982b06240f5819f0c81304e28184e0981300440224c0788ba10325ffc4f909c51ea63d4884e97fb0044224840c97eb0d442974bf18886108a5f5c44708452fa626684a497cf08b40fc4be5802210325f1c4c708152f8619190b497b3459408f4bd58b460faa5e9c7f9106d21be4378842979b111c2124a7d94fa10625e5c4f9081d2f0e00a840d0816163c2f086409783198c32f8363177f164c3814bbb86ce061a5dcc2f321652ece21484f908192ebe11685a896d310a45b4840c971f0ba41064b8d885e1062399c3970e652e2e21a84189713005c13f912308de19b420584290ca52e1e37086a49137226c3214b858816103c21484f91707106489884e0970305045bfc11d0f9644e25bec77716f720c48594b798e3219da5b4c4f909c12d9e1aa833696c70bec122820a96af42cc08184e096a30bd48594b498bd60e740db4b3184860882597d0b30d4a2cb642388289653004c58fc481081d2c5606b807495eb0ba41724ad3881a10a420c4ac785d21ad2541c431083129fe11c81f892270c2c11249098a56123c21348ffa23e201247ec2f111ad23d628182f511cf138488990b291b710a424784229127140444948d7a166234687a81fc918b015c88448c385e24342460d14f1173238c36448ad89fe1382455c86b122d229e38c86890ce1209e41387969143005c207489d87e6000a44dd11f09c1225e00b820c912b430420c489389c2449c1fe4891a1661f1c08e488f8892010a417c3f3105d222e1d2918c910f07d4875488586aa443a394c0110e51069e3ac81a690931d8c65743fd87de0ff2377c75b0ddd1bb63ad86ec8dcf1d6c373419d83c606723a2c7570e891d1e3ab87468e871d5c3a140df83ce037a1fdc3ef07f50fe61f783f88dd71d6c37541f983e207e220cc3f1083107ee0f881fa81cb079c07240e183ce03820a5c1e502951c963ac87248f3b21243ce4839909220e23f7c8490fdd1dee44d877a9077226c44547f991361fe2001c83b000520ce41d88328f9f20ec3e747c390761f0a3d4c83b0f511e5641d87948fc7223c3f147cd911e1f323e0c88f0f811e9e44787a68f27223c3c9479b91a21e6a437c8d110dd209e4688826910723d4441487d91ea21f242ec8f510b91e66484879890ff2424443486592122192029c91300a52186489888490bf231446d47e1918a1f823dfc8c50f7d216647388b88f4b239c3d2485391fe22b23c6c8ff0f19211e47e88d6908b23f44554643914e190a311c89d0c45210e44b862290832254311483d9126188a3cfc8910c450f3642283cc8f2f210c1e640538f2e014a3cdc79b00a51e663cc80528f3b1e7c029477b8f3a014a001c77b000513861f984e089cb0fcc27241c183c207020e1c1e10385038e0f380e28a0f07d487642e583ea0b9210bc1f3042d084e0f98212842b07cc10a441b87e2106a0e2c1e103890236046850685c7181417143858ec20e1224bc1ef092d09ce0f7827281bb07b406e4825802e10320bbc1e702ed205600791f08ff707c48cf47db8b2e46123ecc35b23351f4e26791808ea7004c43f47338ec21cca3a8c35b22bd03d60f780f481df07bc07740ed83de03b2079c1ef01e503c60f780f0834b07ac0d241a383d6068a0eec1e903b907660f481d88d2b1d9434a46938eca1a4a348c7650d21055e0f6815682a307b40a8415383da054a383c7630e0d1c163b187048e071d8c38147018ec61c020ebc1e903ad076e0f481da8e9f1d7c3a9474d8ebe1d42398c75f0e9d1cbe3af874c8e5b1d84398472b8ec21cba36dc7610e591b063b0872a88d307bc234423f847e0f3442085d391ea2052297c3cd0c4645b442344af8bd2120a256c83d079912a61e68849108d105e0e380cc882b0154073809687d703dc0e391b0874f039c066430183e64432173c0e7019506f602d87d2830b190c85d88c2826312bc31484a8806f06146cb8131006e0e9c37485630ec61d7c36a87650ec218f431583e507be129417388771a5635643308c3b0fb243bc6c6821b1b220c040de82f30e36337c53f8bcc85cf061485b8763006e1d7c36a830b074e1d946a181f30cc2089c3f8427b8546126405d418587e21d8c01b875f02621b541d386e90ac614ac3b2863d0c5612940c288770cc230ec3ec821b037a2a0c20d88c110a506f61f5863d0c560fa41eb805d1522033c0ec80f501f6450a0c2c763006e1d7c36a830b074e1ba429587650cbe))) (q (ReplayFast.packedGroup 6 0x1d84319862b07ca0f5c67f81bb1b561a2c0628c2d07d20cec86c8db70b6e1c2461543e98eca2f6c19191ed1b6506ee67f8da31a96369c3b2876307ca0f5c0dd841d1b561a2c06286e91b660cec1918bf70d7a2fba0ddc1bb0c560f5c213805d15fa033c0ec83e90c72002a1f4c63d07d246ac6dd475f9152363a0ddcdb71ac200dc6a583e507ae1d7c86c8db3066a0c740dd475f806e338c3c38d611a9618f431583e507ae36ac25582a3084e1d7c2b583348ebf18cc31585b70ebe36cc18e8aee8ebf1d8c3af8d888f0f35846a586330c560f941eb8cff06660c6c0dd85b70f0e0d9c53b882b217244446d541bb837600dc86c89071b65226660d815b164d20d63d580b88c731d8c3af86390c560f941eb80fb01ee15c4417c3330da9105600684148ffb09fc33a47dd83e21ff40fd47b7a2d621020c2c1850fad1b166c886c48f5b43dc3c4d0e52165147e6d18daf1ae61d943b187610c7a18e43198c6f0f5a1b842318db321b2367c28f84ff18a51dbe32581f88eab06bc02881710fba047a39dc1f3222e444239cc737105d1c7e35e8b1a8e3b0a54009820889bf0c2c40b43df863e23021c4c3f307de367c6b990d9215d05f61c4852e82eb003c12380468257003c870408d9b6e10a43b1876121da03146d3812b0e121c6c046817502fa0f7c3588dae87bf1d9431e8633090628b451591dd21b630d406287630ebe13e486886d318661af41fe8d7c82fb0f7c0be8daf21621d9452590f7223613e41fa91bd0e3a14ac26f8d9e8e3b03143b287630ebe316435e86d309c61eda0bec3f50c6618ac2db91bd02f90f7e31e8633081a05fe2038015091105f6319862b0b6e136c06287630ebe434436987b70e6e37420bac7650ec618f4319862b18ce30dc47b85bd09122314241408d9b4e04ac87680c50e161d943b1866f011a307c1388bb4811b04ac6d3866f21da031438487650c6618ac04681590b7a23c41388bb0811b369c322842921da11bc095866f0c9a05f4062808d0e7236cc38d87630ec218e43198d6d1b5e436441a408d9b4e191421490ed08de04ac337864d02fa346463b858909761c743aa883d011a45640ba417d8eca102c5bb8b7116d905d621490ed1b4e031409587090e3a1c7c32681750e3619143b187611ada36bc35890d1084905d623786450eca22645918b71033a11dc6b9408d9b4e04ac38e85890eaa12ec3cf91fb10d61934337871b21da031438484290eca18e4319862b07be02342db88f102ea36cc5ae873b0d7a070462c810f0ae102360958da70cde43b406287090eca18cc07d876f02fa05fc5d8808d00151dbe326846f1b4e04ac38d90ed018a1c2438584290c8a1d943b1876116e623c45b88db30d7a304486886b1181a0fdc6bd43df91f218cc31586bb0dd60d2c1ef90ef0b6d0f7e3b283e507be22645d891c317a104ae6d390ed018a10a43b287630ec21d7c3aa86330c56294c6378a510b122a042db8c690ede17cc48091dd1842056445b86710ce612ec2e3812b00e22cac0ba8b650f121b4a038c1e3070e01c48b447898eaa18f431581e1075a1e7c8fd81c30382027c08784ab0f1104ae3b287610c6618ac2db8c690b8e24040ac80c50be61d8c63787550c7236cc39d86bf0d7a2fe462f8571021e04ac0998acf16ca07945dbc1c10ed2188a540d0ed176e191421487ad21de2a025dbc7650ec20f7c1eb80fb11ee0dd4634876f18412a0601b87610eca031431e86330c560fa41f28bb704d2108c255805d0016004c1008489199603d45404bb7806e1d843b280c50c7a18cc31583e907be108c25580db219a00bc007829d0912332c540ca81176e01bc61c50fb8a561392362c7370d8943be86c80369887310c33b4b7196e2102a876cda70d1636aa5b8c3e907ca2dc2875c7830fed439e1178214a1c3091c10450d385f207ea868c6330c56432627385b69b0f361c17250c5845e07e4861d147042942f610a90bb8efa22d285bc30b216532b61138caca1630fcc6cf91bd1b5d42be1f98d9f1b6646f43708dae9bbb07c46df4dd9836e06226ebc3f9239607f26e9d14914e1373613f81f8999f0cdc1114ccb99961cdc6674dcb92061c5a6e4c2a30429371602887769b8731741fd4dbfa36e0fea6dec12d03b136ee01880f49b73474441e4d9780b6061c04080ca9b2707d43214d9191d243da6c7c1f3217d363618d889e962b013458a4d898ad61b5a6c3d11309c536163ff90b9042d35e642986549aef431c10b4d758f2a216a6b7c247044135b66d18d85085e35ca6b4c42f2371359e1ac87049acb18bc313859b0b2a461a6acc5d90b79355e00b840a9aab0b4c34a4d53877a076a6a8c03f06c2055a6a7c51b088a350e00a840c9a831a2c62186749a7b03ec27a4d3b8852198a69cc0d3019a34ae16880f49a53447c2724d23853e244a68fc46d0c5215c268ec00f0419346e29c841a9a1304fc0234d07849231ec111820b06a634161db83369a07189c2354cf78c221292679c59502ad33c639291d122f533be27c85a309e933b6185822298c7096c2298c630412108c16c8c2699d70c7410b4ce98646085a57acaf5041920ee29584f909e520de41d883699cf103c27c86a699cb09fc8914cdf891e106a66ec3db07c20c0a66cc31f14ed335e0ec80d2991f150c6474ccd87260b341f64cc98dc21952109c31d0425) (q (ReplayFast.packedGroup 6 0x24c61048393041524be2b5813889170924111448798520a4c1ed81f5090e309c34a8693139a134426c8a2919fe24c40378e8b0cde34341cb8a38890f30a40fa81f3090e08947ea82930916017413e838d072208345158013002e0cfa245c293125e001402c848a925f0a4c13e838d07220834009839e890f0f6c1e7848700ba0adc02c800518520a4c49789728917122c1cf497387b630a40fa8ed3202a3a14106812b072e0e540768e2119ea035c493492f98520a4c0fa901513a6122e1cb820c890f07d40f9848705623f3a243c2771a6630a414983db079e0adc0958d2719fe0a241cb839f945605ec66d89cd146e19ac51c433f891618c4243428986ee30a40fa820d002e28bc1cf8d3f067e0a2449d89331d090cfe0fa89c912e6249c0368e8485131d740f8866d058a25fc4978a0d142a27ec0f1806b05120cfa69fc5e7091528be1ce8a2b0bd2122a515c9d3145627243358a2e99ff0a4c67f4d2787b6349a699c1f52029349e07680f30026134c1068395013533fe3a98013072a08324e9c9d30cda19a44ec49d399fe274a68cc68b14a9343661481f503e6081c10682490026005c73e84771f9933fe3378a5099eb018467a866b145e263451c806b098e03c44a04cf580c228dc5158933098e03c449d4cf18daa1b742c9870699cb18443a748c7918e45e2671c795109d336e26384aa999b10c41fc4ccb8c0e1d3a661c6110e9932e621a8cb1828200aa64bc4f90d6931de2cf8d5098df0d541104c6987360c1a633c4f31ab213da62fcbad02393166128822098a7136416f8694987316441644c3786520c1a525ca4b14aa1c3c50d4c35877204cc619c60f03b930b61dc8613026212ac0ee84c902661092614c1f103ea3e4a5fcc50d07f5262612486649267262403589d2923f0d5c111491b829e09141ab821c879307d40f981eb03d207bc69f8bf90ea6307c6588c8d18520f2406b8c1119b50f266168c2903ea07cc69f8bf9183e323431d81ef03d207ac31a81ed123e246c0808141126633d407b800b026e062400b83c8985b30a40fa81f31a7e2fe460f8c8d03d607bc3a98cb11a1a065460a891f01ae336a614c1f503e634fc5fc8c1f191a07ac0f787531962017402f8cdb18523432253c41d094d307e0f781ed001e307a615c00f01b530a60ca80d7123d30860a080d71235307e1238040982b07bc0f48c10981b30341fe4c118562032a606d12709c5300e29d913297f307d40f88d26818b0fc40624bf797de132c8bf84a502620b7c30980ca97df132c169917e97b710bc3298a7117a345244594bc389aa1a425dac60f03ad2ec608f841b175b1f3c42d47a3827e0c2c09c407580ea00a43c687a294cf0b5c5334b7783e60c6c6bb4b7380aa039c0068415012a0e648c74b718da22b4a5b6c5930e09188630d861f0c421c2c1d28cf096cb03e42b184f290930d8c424433f87420cfc8bd4127824e054a5aac34b0d3a1baa59ec39b0e592cee2d0836502ad2cae16f80f4963708cc32a90bb042d2c662d081529627054c0ab819b0a4a14a407c85630bb213da577c56b084d25862d0870692b71164332495792b6255c1fb896095af176c2f084f4959f026c04a82d701e52a361278329044500de01b8ccc950300dc5e14907806e3052164c037059105ce01b8172920300dc65c48f7806e460a320c03722e10fb601b8640860f00dc1f64305860e0f6418248f1872a0c0a461c89916c123060ae8b1290ef01343bb47fda23e23723f8c3fb239607ea3c3c65319ca19d23b6c22704151d961f790d48ec7122400a84828ec318041d691888ebf1a2c3279179115222ba1f4c3e907f91ba68a7885318451a7e5728111151918f658c8b5502b6300a31ccad7167a058c59d463383ea230a315c0e700850fa60f891b687cb07cc3f843d7846608521c4c00d037104961bf852e818b07cc2a18323024902365998b6f02262a8203ec31b216500de01b863d0c6618ac1eb8d7300fa112400887ed084a108c24484ab01ce450c5d6804280fb0e241eb8d731b5601f46d1808d1b4e031464b83e907c9147e00b8ca287d307d46b043899b56369c03e8da30d161d943b18389149d0f9687b91dd21ca211461182270472088c699830b002e082c6148d6087af0f5c6998d6103ea0fbc6d58da700fa368c046864323ba213442283f9184611dc113871d19850f5e1eb8daf03e20fbc03e8da3011a36fc3b0876309f21ac21ebc1f107ea0fbc6d58da700fa368c345808d0d32190c8ee884d108a0fec611864f0d36089c28f407d80fa35cc1f780c510ee34cc0f887650ec6197c2148661044e369c3b0833b0c86201c42681f903f60fe41fd82e90cda19bc27c86b918de1a7c6d740c5806e031414f8d4b1b4e1d943b183d70cbe108c6d1848f011a36ac345917914421d7a1ebc0371b4e1d943b18dab07ca367c86c8db307ae0fbc6b9807d2162368c370868b149d0f961f983d7818a369c6d58037053e352c3b287631b1e21642d482270cc2368c86f868b04661c7464b8cc30892003c6b9820908ee1ff20ddc05b082d031601b8d4b03e6031403e8d7303760cee1f787ae8377352c3b18765018a1984113807d1ae606ec6d9877d042e0c746b041bb87de07cc3d7877d042e0c2c8f640c59b56368c0dd80c522ae36ca062cda70d161db406241bb9b4602346a58da70eca) (ReplayFast.packedGroup 6 0x14bc3c191fb01c6051c0e251078b02162c607841d1801230e0f481eb0e1e1c2c4614b4f83d207ac38488c191822d3a881d0bb10b629c2515d0b1145529f61f8842f14f943be09990ed8c1e0762870c57d0bee188a86fc35f0d5a1c1a16bc2d701e943660288002a1a3146c28e83eca17707cc00150b1884a132421350af83e2190a795c39305fd3af600884089d27176c2444e9190a61ffa746c16305c93a2622484249d07001c00291ac9cfb18543a649d38bb6209426789d29c530acc1558306963f005458f4dd18d620d7c35b4db9888a10326dbc511081936ce28084e29b5f1efc40143e987de0fa26d5c5e70d8136a685f88a922f1369e1f9911c97a70e8c1b78bd3038505f631a862d02fa136c2db4da3888e198a6cfcce1009a32fa6bec28503f131e614f87d68e7b0d9c17247178a760c6c47a4437885208de1138664846b44f4538417d9afa07bc0f481eb0096168c6cd8ce11b5201340288cbf1a2a1d4c07d8d2f1b6a061c1b38d5d18f2077c6d1846f1b3e003400a8c931ae20bc417288d1106220a4416884d21e6454c1fe83f903f61c5c38a85830a1210dc11b82350e7e1cf40be4d9f83de07ac0258d9f0125368e0f781eb0132367e13f82f111a323441724d7d83de012c0f480cd019618b431f8c151afa12926c8c2f105c935f614f81e903d6012c6cd8d47104633ec6c88cbf009e345407d818706ce35f26c8c82307c607bc0f583e703da1d4c6c8800d0082010c22982609b2307bc0f587531a5e33ec6a383e307ba0f9c0f68c9304be08b417f8d5d02820bc454f482383d207b407c88229b131bc43594d7da34e35726bdc71b188535de37886649ae744ec53b4d6da1b643cc1fd810303f535863a786d493f713344fd4a3786b628da6a8c3ef0eed352e2d584e49a7f061c2ef81b69a67114c2114d278082011c26b84968aef0b2c26282a68ae715dc31385729a330d54167821b04cd34361f7903099ff16ac2714cf58b2e163c2124cc38b7e16f43028c398ab2109a14dc6250c6212aa14cc29905360c1a61bc4e1224e0fea614c4a1094627441f684450849308602a82b501960ee411249d1883a27446ab85e11049303634b8c8322fd2fbe21184270b2211b252cc2d317de1a5c2114a558b261c02525c78b005128f61958224945f14ec2704a0d8f86213a4f2c4cb0d21255e123800f18f6082c09587d384460edc1a98036873f003c3e9835d145d0a266998289141a0e7c15782a912ae30a41e4869304462794183835313e528be020827302e928ae236842493e709bc10349e585261c741048207002e0e5c19f8a2a9327179c3964289941a0e7c15782a918520f24122821b05120c1a493ced30e63405c24c90028cff0f0430a81da873f07d480b839f1a660f245068c2905260a3c33f873112ae1a4c51e81f5124e1a2c809492783ea40744f98a4b123717743964731877630dc398467f844a28321cfcc29141a35bc51e895703ea09f4002805d00be01644458209041a0894121869301da246c80a8a2b124e0e7c0bd848f1326076c3a7867e9327123c1dc83bb0cff264c33f491b81da283461483c9072e0c1c396832b07761894318891b095627945174a3d941a30a41388277147a29441048243185209c45068277147a2944445838d07920c1c1d7822494a3080c1104a3d84ee09c44ab8a0d18520f240fa8207041a090c1228013002e1a4c112833f075e0c1c1c88a2b202928e61228207146f0d4c1114a2f83ea38a476c8e8d18423caa33fc1f51daa3b5c76c867f1a3128a6157830692af30a45068c7b1852283412489570cc2286c38e83c905520abc13783070412081c1cb8017067e28ac699495798522834124871d079228a4245812b0412081c00b835318f60cfc15482af1aaa0c1c318863709aa0bf40ab898915a614a41988956945330a4506826f18f5255e0fa8e211e523fdc0a08956943709241ac8222942b09ac63d4a0d83ea07cc7e749fb85a2030c07849f3943629543858a5093d713fc60649e593e619fe4f289eb0cfe28da4f2c67b0cf227924f9ca3d14aa19f44f949dd8b3a166441249d9877e330a4ebc3bb0e99274e30183ed0b22163c41249d182e6182c412858f07d9273e3018c38939b1a2c33a49c98c1e354a4c9c0ab0152264a4e3c19301aa1d4a4e1c38d060d25fe38d86a692f736e4392494d8d12198a4a0c00f18c524ee2f481b6926717940db488b841a0d6c10447d3801e095c10545fd88760fe2243c29500261c741ad820c851307d40f98fcf1852205c149848b131a0f6c0fa8289041a0e5c80a86931456121c076807b1a4d121e2438c2905260a24106839703ea0e3440b901509160f6c34989270972079c5158cff02f60e5417e8225131a0f641e782790e9e002c4bd84cf0fa6122431785db02ae1c1c36a8933127619ac4e389c3129a27744eb89d1139e16342fe86bf111524ee0fa897f14b23a2474786e11d2124ce0fa8a4b12663a4a493c927127625024bdc1f5202a28ac19f848f1852108c41289c90bc225fc24486370a4603ec4bd89cd124e24ee335893a851330a41118225102e0a4c245898d07b607d400280130406349c13b90150d260a224bdc1f51daa3af46f48ed1086a06544bd49cd81ae387c24c8e2893933a0c74684991cc926360078247126125fe4ec898d00d625024b9c5e107d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1bba00ec1ef03d629ac50c8ca7003e0074584865d15e1069e0f581e9075a2b9a0bbc1bf0c7e0f9c0bb8695182d05de0f681bf157a069c60c83a903d62c340f78a7b03d22d2c0ef83dd0c6a05dc396889882ef0b2c1a8838b036206d40d983cd051605da0d8c38b0bae1314165858d06a214bc31181b118fa05da0d3c3a9037e07b455e81eb161a07bc53d81e91696051c31d83e303be0f7431a8383034e0d341a1834916ea2f5c5e4910715e6305c0d484c50c020f1439587031092226435d8c010bae162c3b043c583da2af40f58b0d03d22d2c0ef86990d5a1aac60588990ba2161c4bd43a9828e32020d3c1bf07520e0c1e281ed157a07ac58681ef14f607a45a581470c760f8c0ef83dd0c6a0f9c1e6917b16060a2c30f91d10ba630043468b75003a040460585cf0e561c1c44c86450cae175c0d38241182e07dc262866b01ca2eac030829c8d1b06fc1d48383078a051c34643a983d22d2c0f583ad075206a45798bd6870707ac0df8b0d03d22d2c1ee863507060e2c5e4890b11311a360f68abd03d62c340f78a7b03d22d2c31d81df079a45ec8e8861f180221242e781011815187e1458a6c8b9f1a6435488990bae1c921e2c1ef14f60b1c1658b75220e305a0dfc14703de07a40ef81eb0d1a173c0ad837d14e606fc30c861f0c36161c2c0858b0b1a2d645ad8b5316be0f1431e81a90d3a1abc25482c705962cdc5458b5c8d5f18ec0f4834d06922cdc5a286ad10911a7631d83e303d2246448787450d761c0c34c86a90d5d18f631683d50d9a1d321e2c1e903d60e841d28b4715e606a20dfc1e90b9e056c0f78a7306fa1a341f181df03d60f740df8b37003a0b1c1a683c503521d0c5ae875d098a18f41d08b4715e62d7c324819501ca03fc3d98b4522d6174c377807f0d32232a31ec34d058e00741e6828b11a90f16346834d03de07a40ad8a73058e00741be81df0c7e0f9c3ab83a5079a065414580e5098a18f20dfc1e90b9e056c0f78a730d1a051c0ef81eb07ba18d4469869d078a0d0c1a88349168e2d7c5a2910716ba131457981a9037e1aec3688b5b0bf21d1448b886b0e3e242e355872a837f07a40f5815b15e606a40f78a73098a0df431d83e303be06fc3828ad30e3e2d8432286991bb61c94485890d239a21ac3a0857695e718b41ea86cf0e991a760f481eb0d3a0e94573c1a9152f18b41ea874e8ea30f7431a872c8d3b173c0ad81ef03d229cc31f83e70d3a0b2c31e469d8b9e056c46981ef03d229cc1be868d028e18ec0ef84a9079a243c1458a6d16a61d445a2869d16be212434c86ab0e3e1abe3928b608d3b173c0ad81e90ea22d1434681ef14e6077c469837d079a0a2c5368b5315162d74254890f07ba18d434e872b0d5e04045ac47518b9e03fc346469d8b9e0df40ad814703d207ac38f8b61034e1c9434e866b0d322d143a88638951718fc1f3865b22fd29b600f84c311ab065407248d383d21d743ad8b5d220e2d7a31ec69516b9173e31a83dd03d6173c3968b268b9f07a40f58ae707461a341bf85cf164a0d442c6875903d607bc53681e915ce051c31681df0c7e0f9c1ea8dcf0c7a1d340d4860111a619148bf8b2305961a2c63a48d383d207ac57386010eb207bc53681df0e862c8c16584c5095214bc47d87210ddd1d0e31f83e70d2918f63ac81eb03de29b40ef863f0d7618f432286ed11f612a416182cb15f632bc591463d8d76051c6e7875903d607bc53681df0c7e0f9c8bf8dc716460b2c324866b09522bcc57d88fb0dd62d5434c87511601173e1bf875903d207ac57383a303de29b434681470c760f8c0ef863f07ce234c0d48dcf0c7a45fc38287071b8e2c8c35d86990d160b2c3a189151232474425487250692173c58086ad163918f60a38dcf03d607bc53681e911aa2c8c334866b0c7a2bec50c8ca7003e007458b865d15e528660f7863f0c6a07b450c865d08ba452c0204a1983de0f741f381ed0092010c12d8dc091ab07ac0f78a6d03da441c32b8af30092007465348d38c5a0f543a681e903d62b9c346814703da1b3c3668b050276044468541478c5a0f543a781468a9321044418548918707a40f58b4d02ba2c42460c1e903d623023dbc1e903d607b4545815d152d05de0ca81768e3f056c2eb8b608d1b07a40f581ed153a056c54742a78eb60d442c687b70dd9051e31a83dd0e5a07bc0f481eb0c7e06a44618b4f14f6051c15382c305961a346578c16854f07ac586863507ba1cb460d85d7071607a45a58601075a07b455e81ef14f61d5c0ef863f07ce0a9c1e684a9123223ec8ad86bb11a6305c8bf86450e3e306432b8c010986162c297471f83d62c3431a83dd0e5a306c2eb81e9169618040f68abd03de29ec50c87570792077c35e858d181e21ac37784c309721c6c600871f180a10746c548d383be12a446a81ed157a07bc53d863b07c613142bb852f0c8a16343828c18854f07a45a58601075a07b455e81ef14f61d5c31d83e303be0d341a1835106922dd45eb8c191792441c60b84c5054e1c1486f86bb0da2302c8ad8c0f0af622aa153c6450cba0a9c60088d30b1621aa883c63f07ce071632c917e828f18d41ee872d03d207ac0d488c3169e2c3460d85d707162d2c30083ad03da2af40f78a7b0eae18b40ef863f07ce1a5460b82cb098a19e460284a50956027c88388430f3e) (q (ReplayFast.packedGroup 6 0xbe4572519585e207ea8c8c31b045a36140fd518d80a24352684c2271a11462628984eea30b058c0864dc587e237128c1c22f03f546061858bb0a2eb08bc8ba4c6f98de08925eccbd9105545ee0738092a2ef089c67551758636085a8b8c329044945b609f810aa2d308bc611516789fe2b9a8b1c2b10b9d3e5e110822506aa09a27c2cf9704663e12589c4ff16251dbe32190bf23ba213442c90f30ede0fe2600cc010ce920fe439883f22ca059408f5107a20e1ffa8afc31f23ed455e1988222a1d30db4874515585e21eb28a3c2f90a06451a6d7cdaf0215454617a810aa2970db45395147821636bc869514588622fe289dc80721a544ae28083faa253089c23951278862448e2808dc6a23b16540a8511381ce001c8895115886229c2889c62b0e471c8c022510f8c4a18c4252510d85f214340858a0d07f934366868040a20f1e3485d50f1801243ba60bcc1721a543be0738dd50c120332870c5ab1b4d437e280823919c7050421d874319c600aa6eac0091ba91dbe3b78674a17710d411c8cb09cfb14ec20d441584fe10526edc1610219375607390e31b9f03341de81d88ee71dcc5174dc787f6479c6c54dc1885e43cc86d884503f2313433686529b1714ec20c4d0d829e054c2cf80449a17163c2904ccf8c4a18bc2b74ca78126025c2f4918e990318146ac4c6198c20fea63ac561084930c61af8706983310ec11c87f0966310bc5984b67872a0e4c5b38c189837217c3534c1987b60e541c980f30125305e3c98804982b09341834c1189a6120a607c71b0e29302e0fe8677180321644004bf5885e0fbc6df4bd7835629c25e4d11309c12f1e8fa8a86978b216c20c4bab8aca12aa5bac3d307c209346674b71877e1b525b3c09b09a6024a5a2c3af060d2d061128b6704412bfe226804287630ebc1d84ad9879e0f6c1ec833704d2088a1d6caff075a2b640b18b44875b05a41d64aff95fe2f240ae8b4087630ec41124b61871e463a5afc63105362fba5aed0b316b304540854b558c4a189c2944b538c6218dc2944b3f909e0fea555cbc5167e044c5554b438c12075a557ca95168604445574b4f86ae054a54ac117022a2a525a5c4f3169613da5a6c2d101e52d2e2ec8528968f153422784248f1307ec3c48802967b0efc3a74b378bba1b02598c4311be12cb642f86a49657213c588c80710662c42593c2f316212c961fd864d0d492c8e59686a6963b0e4436d4b19a1b61d0a58bc80510622c4658881fa96270bcc27083a910e243cc86d81fd0cde0ff2588c22719da42ca587c251008d2c361b18706961710c41fd4b098a72226a2aac44f0aaa1092582c6df0d492c0e1918217194a2a1a580c79511692bce14f821495e30fec8f3841895db114c212407d85e601f2293c56b08491496293862f0a492bae17981fa95d30c6c3d64ae785e62b960f883ef21ee1ebc1f4885f100e1a9c33781fc95c725ec3d74ae1845e10bc3f84adf86161b6256ec30b15b71b7c36c4ad586161cd436e4ad3886208b43f84abd86da16ac41f45bb8b7600723fec7fd0d492a5e1b685ab1b0d2a2e28682f907de43dc3d783e90f7e201c237810d0ff6064c13f809a8517079414547ad83ea1eb21efc1f507bd226e1f9889a95130fbc618414783ca051a53dc1f5235d29ce0f890f094db166c589476183c21d82038c5d500e1241e02b8906854f07941534a6b896a4382534c1f521b10e7e123839e945307c487b4a1983e21dda346c4c70d1925ee1f890ba92c300348d94957855e0882487c2a9166118ae006862a851b0fc456a42658b1a0a32131c26507c2098a486c4591b6d049e1ab81269217017460a48d580ba3042469c3b51995232e1dc90ee9187166486f48c1878239f244cc3f11a19212660f89568fa3167442447b786ca25823d9c59316e11e5e26c8b2a8ef30d9458c47518bce2cf21c2c5eb07091d0e21d83fa8e4b088c1128245048628a2391c36102a51c7e26680f08d5f0e6c355c5e30e591a7617e82068d1b132420546578a3218f62798621800e10322e0c3d307c20cca23dc5cd08f516fe2e086250b7d187e2818da68c03150c20c45d3915220322e7c33104490f262c486470dd90f161ae8302869307941a4917a864b052c192920b0fa10a361a886ec84831e5c1468240875b056c58043a985e61de42704383908e1a9a1bfc55f09ed0a2e2c68bf483bf1cdc36541bf8b921c342d841b58de2197a0d9c6f10cc106a627c81a785d21ada0bbc7b90d0500760f581e90316007468a414786a216348ca401d834e07ac0bb801d02d207bc0f4816314d21d0c57484c505961d740f68a89028e0f7431f863503661cac57685c906fe2a5c0d483a51b9e19a457081b50b0e162c5718bc715bd06d60f481ed03d62a2431d81df0f3e14bc488834306a21d1456d8aeb0d762b4a0d9c1a703d605dc00e816903de07a40b18a690e862ba426282cb0eba07b4544814703be1a643a88aed0b920dfc392890d10d6161c2c0858d15c62b9457586ad0c7a2b640d483490c41069e0bb81eb03d218b41ea85f30e9e06a200ec17703d207ac00e8add02c226641e490d4803b18d41ee872d03de07ac0bb815d14d61d0c58784c5059607a454b81a90eae069c2fa87b7028e077c46085c91b9e375433586690d162be45858dc7003a230c1a8858d0a5e21ac39181b191f2) (ReplayFast.packedGroup 6 0x493e87490869a0b36844e186831a094936378820d0d5f1ad435786b29a0b0a24003924107de3412925c44b0d2949261838e2924870dcc13e4d05800e34148085241a0fa366c3e98fe4a3cb0dc414b827c9b43270c7d74d1584921f4c111820b041224c41ea863f07c60c0c65781b3066d0b364c68d6f048e04ac111820b059a0edc51b8306938f24c4181497f85ea25fa4e1c9c301f63d6c4e18683138d318e3b68216938f0a2407d800707de478c8f091db1a2a34143e98f5693871a0c8f289c301f2001c1f790131e52318c71081410512001c86a91dd009e1e2c3dd8e85052a1c74106822705d200944e3810693870fbc4e18da08fa731ec124820b0fa6082290aca37006d368607c8289000e43540278e6d052a08347a282e921d1270e14480f9000e0fbc4e18da11a0a341c7f7831f10c63fc26d0d08f063e218c84849c38512001c2af84250852270c6d091bb98f6092413782089b430a242af84250852270c07c83ef237648547408ea915eb0c6c43149c3800e0fbc9208da1000e0024487909106da46ec57a8e9f00a20a542438ef1041a205c158832d138609f257ac00707de46ec89c8e9f21ca0a5457a52419a0a3f9a90ac71d090e197436c86d307760cca8f6c6d90da6482421351e585120fbc3d78f9323ca29a47658fbb10c60c2c18d88171f15445e0fa8d05a22e490a661c221146e3412341ccc30d0649048f681f5202147b6924800723da17ee2fd8208a3db089c12383ef23da485472152499fca40441f787af0efa001c8ed924386361eb46568216a4831a0c7d7523d8d6e1ac45b6c35f16d9330e66186832021330e3418cc3210148d691e85cf24862bbc3098d5299870fbc0fa80071f5e421c87482e9041a09fc14a92351a811a0e6618683202d330e661868323d9330e34180f919863cfc1f7909d063e218c84f4cc38d0603e479f855f084a10a41448fb52482330c7f552478b3a28aa661c55f084a10a414480fb0c8a001c1fa83ef23ba436c1fd84f909de484c1238a2b0c5e330a909c20b2426088a920c3ef1b1a0c6c8ee864321aa1eb486d87cd02ca0fec08181189eb33c5418d8f58a41b1c640d34683a48247bc345828907de477485f88a9108a48343d780fb0c8a002480d90d91da6407439b86830d020a7c24780d30846109c46088cb08522f0c40b86e917f608447e752418d160a241f791dd108a42fc454920d0f5e20cc07c9249248e492c9268f4506da218c39b90f906161a0c9208f24a49b0fbc3d78833000e336418f836d0f5a0ba4106827f052a350423b8ea8a497492c18f91daa4970fbc14487af1066477445b88450d1603ec0038b510f5a0ba4106820b04fe089c33986510e321b7c3598f78a48f1a2c14483ef23ba42fc4548845241a491c345828907de477442290bf115248343d780f91e8643649258ef9214a3fbc26f8862a49736341b690a4a4930fbc14487af1f7247848f2883319b20db47dd520d8abe483286bc31b21ad491e7bd80fb21093eae17a8faaa48b20a44238b86a4872bbc91e80c90b9d48a60f8822f24510efe1df8ce4a39f052c8e7819ca4830a7c112476f87de11dc142876ea47b0cc42b5923d0a4d48fe1b38a76a47b088c63b813a96fb0c6c5be523b871a0c0a405c29f10152c964158831105242e44268847164a085a6b9c31b1ae548e621287d10db148de17a87aca16f0bd485b523588ee3a72919c50d220148c60a0810aa45f10ec65851c7844e471a916c239232948ae2af8426a453431c6e45227894612841f652258aca488e2518426a44307c48764439887214141fd521f8c1e03328d5d1ab14ed48760f88764a437064c0865219809e399a3d4c04f08ee06543d483fca42f204410b4eeb9dd61a2c773520d884a4834213512da402444a5aec3ef225905c63f081709127224c1fe884f0f8620cc5ae4dc3a3ba226c86d8dc2a42b10ec37452138616484617487aca41f21ec4278c60a31b213488f8c608d730c6c888467189f20fbc8ee88b7108a43cc34586e90ca207ec1fb86df05d21ae4338449d90de1272876c3ef23191ae638c86b887670ecc876520d8852123c32786810dbe1cd4369520b8db248261dd8ce4a40f0c7c0ef444f889e48162a98424a40710d40a0823300554806317863709062dca8fec50309c547e679480f9202147ce79480f71eb547c61ac8706989f08bc62751efa02203ec7ad48679e3203dc7a8485d90ba219a8f6d08101f63dda8f5d0ff14ed2f665ec8a76a3d3047c0b48a76a3cf3d0407c9082a3cb3ebc07c8f189b7f07d42808dbea3c741f407d8f72a3c33ebc07d8f50a3bf13fc44d51dba3b603ec07c8f12a3b73dc407b8f38a3b3078c0f2810684cb09948f4814aa3af057c1724d6987e235a28e9c7a7100947468a48d8a9b9f373c06747a98f5201da8e5c61303b1315e2478c56a39345d41178809238f43cc8ca502d85f240b28e2c04f00051fee14287fa8ee707d41f88772a387362c8988a2ea37b1eec41448a383ea16ac1b688a2960b211c58251bb88ee013c54451b9809e25ea8dbc2d922fd43d687a82e4a363140c51751af885e44aa626c477189946b6027877680fb01f487f91748f571eac05b51ab82e21f8e3f18830a34f20c4172519f8a860c7c5d8519b845a36166c2919484f70fc413d5199902242d285ec68b046642f43294ae58a1a))) (q (ReplayFast.packedGroup 6 0xb0466347139e8a03dc7be42ef80a60bbc28092570b4e403a177c28905de14ec280889a8b4b10bc1178726869310a419dc6df0cc90bbe92b80530a02001c1f7833b1f5a0bbc88b8fe28677140414483ef05e2477444d87ad0f762d62177cd95000e0b343e98e41141a41aa084c31b195101c61138af280a7014c038816123e5014e58b807102c2001c1f7810910ce014c6df926d085e484c124925a80a7058428080710212219c1448b17067620cc3be87c3000e0fbc57186431b7e42fc6d3884d085a10c48a985a507fa49cc23b805306d20b04085810d21660d0c8e742c185d20b84631405385ca014c174925082130a2458b833b100e1f0c038850102c20bc48ca81fd1622042c08691d9070e0b0409f926d067620cc17882e506d642cc40391950682089c280800707de2b4c6df889b1b4e10a4216842b0a6a16940238c950a5d014e44f82e50e260ba43b682ef1b920c542d480530f320a843f28349033a042258bc07102c2495c58b4bc98a722f2487c4b179e6603dc7b240718a02169c0389257200501c603885010b4f14ec953407180e2169c58b4d1584160834122829899770cb415a8224962f140492b8fdd1f4a001c166810f1c6e345450690548b4f01c42d3489383c2079408c45a7800e0fbc88b92571f4901c60b092a90a020bc4449846f24ae001c00492ab08e211dc7ee8b170f82447c085810d1b6613840a281150326169c47e807104fe026c65d52aba4ae415a954c50105e2224c23781610512495c003800907de0c6c85988fd106209fc3e0884d223e1ddc085810d07f636cc0348145032612ec2d3809b197601c2953c28911352c9617a8b2516a11d6626891f68e271d5c3ac8712a547089494ec6d50db2183459e495792ae0c1a948c66523ef0b7434a4db5a3ee29da682c53909c105860b0929d05121404951833b162236d47dd41619a0a4a747f89291253a0a2400383ef15c643dc02787bf22363eec75482950a0236cc1068161254b0ba408652a3a53a4072682d29d203a0a241f790f721ca0bc468282e4a523495c144850125214a8629c8738a53f140487051c587de471294ec5ab25294a6e37886b0a53313e494bd0e512060b949068714a52b36cc88d828907de43da949c97b167d4a46870905ea51f09442394b038a7a2c0a388c7370e214a360268e84a5170efc79e5289877e3dd2943c63116e54a1665281dea5070b6c07952818c1a1cba93fc2f11b5d34ee1138d3aa35b0fbc8d650fd85d2089c87e527d9e8603dc7bd527b9062331a93cc53d063e07d489c8a7b0f96439408f816919b149de18f853d15791a16344868490eb21d48905275863a4442863d0c72221270e1f789c2a4e73cf407b8f74a4e3050408e526d9eae49a607b8f24a4c305ac86a4d07800e341a92ac24904112c461788b10962f0bc458b47c78f8e42ca927c227196147be18d919385e242cc8c2c833241d45a68de810a9ae707d46b94b6796ce0c0a630c4ff18c143a6113871c9e1f14348414daf83ea49a26d0c3bf20fe07d46d045bb87aa18d41ee83750b75300607b9234952f0bd454b4ae9844e4652545cc0103f11bae8c986ea8d0736bc0fd441583f2105474243bf95d20efc34181f107de001c0048f0f21d203e47948fcf202e28a486a87af23ba23a4027877d108a3a1480e8a8b203245a480d873706461b2c10b852b045e08b4212901308a638828b4d0170abe109c2129261085245a48094f0fa1d22ba434181f1077e03e40ac81f707de00243d7880721b23b4c40b847305620d5411381f91e1e09fc19b83b104f943a634181f115d236848084f598c1a1d3a78acdcd04f92ba634181f107de1ebc34181f107de0bc41df90e924da2ba407c883321663d1418d8ff09a0b0fbc3d787c30a0246146d34ae98d060bc41df81f107de341492743bf95d2136c1df91ee9e1f157c9129254877f2ba407c80fb0d060fbc178926d077e3c3c7ac87ac9e1f3c3c78a831d0f590efe574868305e200242af9271084e213c403883303fa0b94859827f06ce0c2c13e83bf0db93d6618f8f58a4e303ec34181f7000e00242af8427084a10a41fd83f909f21434237847709de3de473786050b7a177c2ee809b0d6e37447954ae99a0a2ba480851db8de22b3c35985e30a412ba668291db0d060fbc178926d15d23f92937c2f108e6205c113830b0f1149b69358682a3b734148ed526b85e207c41f7926996221eba682c5011a09495692a8424a4bb01440d7925d2271499e2d88837906e0dba63cc48f18f119c60f8822f0ce149969308426a4c70ba456741718b560db402881af02e244e2682c68303e23412930d25f0de21074905d20b0da5497e37881b50cca0b7461346b58de21ad4358839705fd2b1e36f8ac6a4bb1f2c08f4ce3a1ee23a40ef4a0d99c628343a14ce3800e338a92dcf3b01ee3dca6dac007059a36d472787d321222c661f78b1923b90b3660f82cc99c705046718cad02151e1e3458786a4b3001c68a46838d06495e1448da0a4ab205c23982b1065a1d3c0ec88d505b600f4369865d1f2d2b3e37886b4833f067c5675253885232c2907c501241d494610682951d45490614a820c9b871bc43694da18a0234161f78dc2938729a490746839a0a270c341800724823682682cd05138636841f781f3000e476c80890d5009e3a7414a820d05d2) (q (ReplayFast.packedGroup 6 0x61c2de4bc587e22f1291fc40509e933561788cd494f729ec3bb85a3106248fc00e52f18b4600723b0c6bd0ec14b9611682148b7716ec07b92f125c94bd6223840ca5e7000c43d52f180be16ee31685baa5df008c0854bc580062f1259fc003167d2b0654c8117158136b66ae82f51b594bb602d81889927050464952eb8492087a55bcab7156a1af455c4b1b8dc22c6a543ca8725d323a487b52e794e2000c42d52e58c5a07a40f586350b6e062290bc3f31b3531561f183e718a90a26144921690ef0a2443b52ab85124aaa584c2891611477e14491dea38b0a248e24ce38512338a8d6c28923592b8e1448ae28ecb0a243b24b1985122c6292ec28924b9313e1448c4e8edf0a243b750d9851243626b4c2891ad137161448dc49b2b0a246ca4a7d851229f230fc2890c3d35ee1448d7a98870a2462150d5851243526d3c2891b4d36a61448da88dd30a24374418585120612362c2890d8935061448d408ee30a243b84b7f85122dfa5c0c28917011dae144876a8ecf0a243b350dd8512437289cc28922711ebe14487aea1ef0a2487b51dd8512477285fc289217d190e1448642a29f0a248a740038512000a05dc2890175204e1448812825f0a240974d5185123542971c3f50c7e18d424152e1847208cc6924a8985122a223bbc2890eed2d761448b5ca5bf18b40f781e90c7e129406652dd85aa099a96dc9dd0fa2111c618925aa5b31cdc34052d78892111c13352d586c20372969c59b02a14b462f0852298d3005c92d820d048631a2967c60b0ae14b364ee870497a310d432a8bd108314b2e9638225077a0c1a578c42f15e14b263dd92308d0f126434348b190be22c2963c223059e0892962c6db12364abc39652c38b2a166c27952c18b362d3a95fc2db01e94af60ff86b6a577163c2f183eca5730ee409c81d68a4b0c246ab852491f7171c41e887f0b6121a643488fa8113134c04485e909114ade1108332a39f13648e74399873209f295ac059052a09f2959c28f04a6082290bc877242d4ac61ca81b6a55f145c27a4d6b86ae35aa956c3ab03852d161a98b44a5570fcc3bb51698a060bd48b48b50952f140c54b5141989608cc8a0922e95572abc55552a988aa198a94fc5d90c0e0fb2861c22d218607ea597c31b165d3a3674684e2a4f340ec2d59046a4ef3d44933cfbb0b563eba930cc2d0c26354c1124c5398a6033a92dc017041549467f48fd908ee3a02924cfe51fe216ac7ab52478bba16f2909c4cb1aa947d62ed85bca397032c8e580cea3cb0de41a384aca39f0b7c0784d6d8f1608b46b6802aa30b42cc41590c10c01449e1db82d3060d2fd62ce870086bf1adc358859d06be1c120f8c1f117e9440e28c84f2a1fb0d7409c50ed8bb2139c68543418bb2163c30183ec847f0d0411f50d7a1ae1032870c3b9026d1bfe37f85a1027204dc1dc8334a1af103c4e784f492e71034205858f12e5320e2258c830cbd431e14281fc83e707cc02690c6995f32bc331408f811e24ea6e4c11f09ca0e8c2fa92669b7f10c411687269b2f016c92448a387e6228a68ac0131a2909ee0f9827a9b2b0fc43bb4a7b87e629ea69dc3f12205318e26a8d548ec31d5c3b04c15800e365a1cfc3e1073d274e4e988a0913b07cc44e4bd980ae4792447c011111d07d600680e7008905c61ad825e82d7168c0c8416782e214ec0fa8a7d17b205c40b38c151de201440b54c158a76205c1858abd2121270e10690fd041105c60b889c2964b0b746064671805e3e5a0b8c67100a60fbc592810f18c63054028817124f24292631c05d0562205c239800b06aa0cdc1e783b1077209f446a820114cd305677c92771df52c961f78d3b164a19c40ac810f03ea014c1f78c151df6489402e84731976002c84f822703b2426446a86e9005e10ec7274b2582ce19c40ac810f00a60fd41f7909102e23bc4912805d102e11cc65d800b0616076455e8a9111aa14ac905802f248e1092338c67103ea43b2338c1f500a60fbc5ec8d9506da3fc477d831b00ba002c84f8b252146426486a8c63009e19c475480131f752c9618d84ff1649365660a8ff10636461453b4c1583ea4a7a5ecc1671fce424418d85ab06da29dc418911f1b65270e4e183ef02e2417a4e1c9c307de3b8c40b830b10c6417a57ac1f521ad270e1f7905f15ea3f72389c4d5195d059e1f789c302ce1c4c8938bd8921711cc4858cbb049e30525ecc53b1c9e05c455e84df1bdd1c4e1f789c303ea059c29d8251195211cc185925d157a3bea177c4d50b2211920b3c3ef1386059c1778051009e3b347408713224e3862389c05321990bbe4e1816b8a021dca0b3c53b06361c4c177816b02ce2f62389c31b0a7607d489c8a7b0e2635ca69dca69241d05c60fa8170995309441114b7d83ea2df25e4c25b001e082a56fc52b15bd270e2808bc920be32a47f889c31a763bea654c3ef195134ee158926f18f63eea654c31b18c707d46d39261113d2f260fa90e092af1a144ab4b59a2f221545384b179f623b2c9478e0c962304fc09d4af390ae216c8728a0d8efa32aa3ccc5390f31255e86090b914e234ec10a489b89fe2e0a41fc98d183e091c095828f12ad1f4e872877d02111c4e3e58169023d0bbe29d883f09c9058635b86b105d21b7c85991f50d91014e0b0805305de1c4a3cccbc909c221cc43d90b91066) (ReplayFast.packedGroup 6 0x76a634c2f51f6d315623b8e8498530bc480c4c1f85e240b247dc5f1096623ea5f1c2cb01c52f3e1ae814e96ff109c858860505c12da630285d90a22190417083e317c5025609b813d0b36025254ac1c7026d15568d287750ac215543028a95216216cc1704b5b86362d5e85a8b45a29a047a33fc05f00ba19fa590c61507821d3a58acb3d0dad0a4614882a904f92c3e415887316ad05de3458177229d2b2e29c8007105620c4860911f16d12b2684a82f31f652b162f5839d231d2aa62638a9f88aa102a54ac4f3190213da547c51900392a0620583e788fe0f9a00ec01d09e529ee10a8a61a27a106a00ec01d21ad274e00e921492e700744b949d1803a31a24e7c01d2575241e00e91269203007494f4341803a0d0240fc01d16891dce00e92ca8e4b007468a469f803a365a320c01d244d18fe00e90d08c7700743924635803a30a214cc01d053118ce00e8e288c5b00744e745bb803a274a1f6c01d13a100de00e803687cf007454042c9803a0b220b9c01d02e50f8e00e890087ab00748ce4307803a1902170c01d07d90b5e00e8306824732a45878123258107be04582d6839f016c0e78d3883db4c0c1fe41eb801a207a0f4c1c7104205f609b809586ae055a046c44918e9007600e92e300ae07bc0f58095002a024c0f481ed02fa18fc316863b01f6241c2d1808d07e235743bb8831030e0d9c14a8d911a5d07b66ae83e7012a07ac0f7801d25c6015c00a8093052a33ec0f683d506360b841788d2487ab485c0be877710620f9c67d8a7b14ee14ec1b392f101190b86971809503d607bc00e8057002a024c0f4830b05c20f5404685a3044a09ac0c541eda5c602540f581ef003a015c00a8093242e05f43bb883107ce0f8c14a8f2b19f607a40f68b7b05ca2a541b392f125ed0f9e04a81eb03de007490b92e300ae0054049829504fe05f469a86331ac50f760fe91d316290f56208862d09b616ec31d856f19f614ec0be83f10eee20c40f481eb03da35743b98a7b05ca041434f401d803a18fc31a8488803b0f54971817d19f607a40f5801d011a168c0c58367242e35743bb88311ae629dc6a3830b1a6d0076971805f02fa025467d81e903d60fc4001887b003a168c0c480071b362b14207401d99f6366c29d801c87ab4b8c02f817d012a07a40f580fb25f2061c2d18367011a0fc43bb88311aba0b946d682f10a322284697417d87aa4b8c0f481eb009605f40c4800703de2aa497181e903d605f4138818a87ab0f5402592de87ab4b8c0f481eb009605f40c581ef07aa09dc06543d595922a3c0f6809503de223c97181e903d605f40c585bb0c5a0f8c1ee863f07ce0f542558d9f052a09ac6ae8beb05fe09a495b822519122a7c5498a6101423352564c17d25c607a40f5804b0312001c0f78aa98126367a547c1ed012a07bc590408d951e02346c048f381f613ca046d2e300be0234295862d0c7e322a046c1ed012a07bc447852b25c60f8c0f483e701962f3446a8aa911e6099c135808d119a3222554c5bb07c607bc0f483d511aa0cca54ec77710623362547cd8125c6007407d809519f616ec1f181ef07aa07b444792f902fa2a3c6498d5d12ca157c6d88337063e2dfa547ccfb012a007497180fb25f205f402f88f306ce1ddc4188d5d19b20b946d88dad0abe440a532c447080d0076971862d03de07a40f5863503da16dc00e8acb151e299454e805b1a9a032c003826b22de2aa40358cbe953b2b2c31686350b6e33840f781ed14ca07a454e862d0c7e02a42558ac8959707b404a81ef0b7618b431d8acb0ade2c864478c9319f52b2e31686350b6e00741b38cfb0b760f8c0f481eb07ba0f540f68acb16b62c840888bed0666050407f8101179e315460f82fe811b32740464d3784ee089264ecda519f5322e2558426991334dc64e8c89045e322a046ccfb03d207b40464da59b4a045c08a915c9b4b33ec0f481ed1546044459a4d87850a29fa6b8d2fb1cf93266003923e991b001c275840e98ab32646c38c8c958b13e45174a9b803e02da3c0c00f0f01025631f863509060252531c52b14550256971805f012a0d9c47940959ae24b8c02f81e903d62b140be8a9b030e33ec6ae83ef03de07a46b98d4711aa33843bb883114ee0b9418582f1012a34bc6d28cbf183e11dc6498a6295374b8c54d8d70958b017c0f481eb03122a6e07d80531b3502560f781eb01324c3c04a826b18a9298e0f681ef14c607a454d88d50c5a18fc05484ab158923ce31681e903d618d400e88f3030d4b8e31683dd0c6a0f541ba930099f716ec67d4b6996d2321a04ad2e301294c4640387aea61f07ac0f78752a61b10a44124b7f92a62dfa985c04f0eed4c262378d56a35346a410b530787de4c161fd9303909a190a980c5bd003930de2808c36a5fb08b40fd52ed87e24bf410a409583de07ac00680948b7716ec6ae52e18a024a9a6a6c1e903d64bb269bcd3725c2353269bc22d046634da97ec77710214bde1f992f6a3331ddc8cc52fba182453a97bd2f309c9208e89087df21b916ee2dd88231b0216ec07c92fb25fa07a40f68135061600140be862d03d207ac31a8d95106229dc1b392f696f71ddc5bd52fda5f616ec07c92fd0015225644a882aa5ff0bc43c452fd8c5a18d402f85bca5f700741ee85bb01f20f541ba92f983d207ac02f8188a5ef)))) (q (q (ReplayFast.packedGroup 6 0x2e741c88b95079e1bb40ce87e50fd247ec43087d5097e2ce430781d5173e043c2c0814a897f17b41cd8391072e2e541d181c1022616c45cf43ad80760e5c1cd834f073a0e441ec837707b603cc25f8055013e0b8457b800b2286021423287851732183c30185590e9a0eb429087f322b210fa25fc03b05c201541cb839b073a2bdc003809b097e03fa3fac6990d811e1691184648e9b17b45ca860f0c062ce41d687498746070a25fcaa124461f6a1a7c3d90b3e0d3a01dc39d07360e5c57b8391172a0f641bb862f0bce178c2ee8b991742058c21f87eb0f0603fc0ab8c77003600ec5b58a7500da12fc16380e4887f067403680ff14ea0d3e01d815682db0a2c1cd839701b205b45cd8391172a0e8c1ce8af702b6078c1bb87f30ff2456448b819d154e10fc5cb861b05c2179c2f18b99173a01b41a78a748c37165c2cf80fe887f0a2c1cd8397073a2bdc3b480d90eb6078c1ed858906cb188c26089d885170e6c1cb80d902da2e6c1c88b9507460e7457b815b07b6170c30d85d10baa172c5ce8b99174218141a082e1173e166c2cb8aa5172e044c1a881c10fea1f546b9801b003e29d407a808500f6002c27585b681b30e6c1c88397172a0e8c1ce8af702b60f3c314863701b217542e58b9917420b2426984d1098e2e5c53a8ba31736191c05481c30fee47342bb867902871d3c5d340d989620e6c1c88397172a0e7457b815b0eb6078c1ec8719087e03648fd879f0b1215fc2c68b97173e2a9426780dd06ca2e6206cc4b10c622e541d1815b0eb6078c0e180d922b220f42c4857f172e2e7c0b984d7173602a453a40d9972a0e8c0ad81c3038212c421f84f90eb627041bb819d009a07843bb8aa511ba0a2c2c681431b2e036447c8a7509b2135c5d18b970c8e1a9c377443f8eb6078c5ce85850c461da40f080fe82db10fc0b645b187360e441cb8b95073a2bdc0ad8341139e2e8430684ad974e1c3c2d8443f872e0e6c21f8b9f073a2bdc2e887490b1e2e720b6c397073610fc5cf8391172a0e8c1ce8af702b61d6c0f183d9095a2e7407f858501ba0784087834f02da29d2256c397073610fc5cf8391172a0e8c1ce8af702b61d6c1ec83770bc60d042c789cf174218345d384ad0b1a2a9406e810f0aba2212256c39b07220e5c5ca870f07460e7457b815b06ee0f6c5a789fb0e8d10fe1cd8391072e2e541d1839d15ee056c3ad81e307b20ddc1ed857f087e1fcc8fd876922b21d340ce8a6b0f3e01845cb84b9096e12cc53a8ba3173203d425685e70f091d361ed83d9072e0e6c1ce8af707222e540ad83a3087e1fd4441857f079e17445ce87490c4e166c2cb8aa5172e044c209854b0d761af43a68ba68e930e6c1cb839d15ee172c5d085c30e920b8221fc57f0eb6078c0e181c1013e02a4087811314ea2a940798039003600ec5b58b970c9a12d4209843f17ba210c2e88cb317392d3e0f18915122e45643fc886b033a070c25c8061013e343a3a4c39b07220e5c5ca83a3073a2bdc0ad86030c0e2e7c5d386bd17ca1d2448b87f90382043c08b811317262d3c5524be587360e5c1ed89fa954f17b430886050c162e9c5d08b9f0e1e1af43a249fb8cf2276634a8ba2910b07043f9915923f61d6c0f1819d0a4222143cf85890b1a2e5c55283ff02ae2e6401d806d14e9221625a84b3172e0ffc5cc477f8d521c0a1b2c10f07360e441cb8b95074607043f991590ed247ec31b84b10c620e7457b81e306ee17540ce806d14ea136426b84cd17462e5c5cd875d14d61e7c5cf85890b162e9455286a906ca158c29146ed82b6058c59c8ba10c12076a1a7c3770fe645640ce80610ed247ec1cd8397020a13e407f83d907b60d3c0a98157007600b45cb85830dda188c3ae8ba309b2473c0c18aa70bce2f9424646ed87360e5c1ed84b1097613045cc8ba3095b179c65a8c5109190d3e31b85a10b3e165407a8ba5172e2e7c01c875b16d629ac1a78b9b095a27ec15d8b9083c32e541d1815b03c20f641bb83db0382070c087809f02a6053c3bc80dd0c6e15e42cf8ba5173e2e5c3ad81171726221453a803901e22dac030834f0c9a06743f4877f0fde45ac1e68a6b0dda0aec5cd86bb0d7a2e444ec8ba6910b1d6c5ca83a302b607841bb80a709862e4441e9159033a0364297834f110a2daa6cfc4bb107a45640ce806100da343e0788a74954f03fc0828b990fe647ec8ac819d00c203d401d8ebd172e12ec1fb85831a1e1e7a07fc0ff154a04045ce40ff820a03fc553416d83c212e4054816c9b37055c17083570c1604f20b6c5ff02d92dbe30a81d8966b3a0c0c14b338bc22a8e26782e0954317843ed83ff099e0b842ac8d0a83df134c0f743658b420d943814a938d861d12088ca9302222a8c08b8aa0822304440898b6e95272cd454981151665365e0f2858d10d53606366860d0e992f8e2628be297cb13e42148be49ae7044c0a54d6d8ab613da545c68b1515358e3458c230cea216445749d3802e0884111925b04120edc4e94d5d8a220b826a6c4c908d5351e1f892fb190d34e61918543023934de26692be9a6b0f6c1e782b704f934be8af8cd89a4b372c87b4d158b3a13241704cfb9c2a386c1798e0899c33d0478c82f31e5133567c2822d04723f4a65fce1d085e387a64ec43508763fd2649d2fb14e1322e2188d6c9913168c0c74c81a572) (q (ReplayFast.packedGroup 6 0x6c0a9810f079e0ddc5ca80df173a174425881e30eba038c0368b99099e131c5cb8b9b01ca1e7c42191fb10f22f740f08b3902522e7c209843d0a02151a072c5f70bfe2e7c0948b3881c70b2c5ce85d10c5212c431880e50f6245640ce815902b6058c59c8ba1025204848c340df973a174431b86190b0616142c3857b172e2e945528b9f099e132426b84d51b022e645cd8a7517462e9c1d2867901be10fc0ad81c11671037e3f287eb122247348ad85770d76191438240bf807618dc1cd839707b202fc5d184d509a22e5c06f85890b162e9455286a90efe29b43db40df873a0e6c1cb8af7007602fc5d184d11732175426c8a7500da13545cb863709620e445ca83d906ee0f3c0c680d910da037c1fa847881bf0f3c1bb839707360e445ca839d15ee00ec25880bf1746136453a84d1173201b42ea83d90c6e13545cb818d01b2132c5cd863103c62d4c29086a9174a1d6c3118a6b0be22e7c2738ba081b31fbc63e819d01be027c1a640bf879e0e5c1cd803b0c5202fc0a140c1800e102a05fc39b07220e5c5ca839d15ee02fc5d081630b9600ec31b863107b20e9438785f301822e94354877f0d761d1448a887f0b5e136c29140c18be60e6c1c88397172a1c3c1d2839d15ee172c3ae803b0962078c1ec80d91672030448b886b1b2e15fc55281c1173d03063a287470d7a1afc33c867b173e2e4c5cd8b91019230d205fc03b0c621b041cd8397007605b42638b9b099e134c0718ba50eba18dc314863107220e741ec83770b6e16f4275851909ce0cfc5cf81270fce45bc00685f7030e055c55280c1017e2e9a0b6c39b072e038c01d86290c620e7457b8b990baa4324093c39b072e2e9401d8629079e2e7c0a1857f0eba00ec2588631073a0e6c1cb8af703c60e445ca83a50d7a17e40e2918b0c8e19e45cb84c91735038e01d86310d521b0201dc39707360e7457b803b0ba2172c5ce8ba101c62e943548b3681c70e6c1c8839701c62e9c1ce8af70076172c5d085d1173a0d0430e86170b860ddc1ed828b1672182417085970b362a944ec80bf86a22e5c5cf86bd172a0e9432383c9028e23bc16582bf122229d45c8915b017e19e45cd84250261038e1cd8397073a2bdc01d85cb17420f3c66540c1879e0e6c1cb839d15ee172c6658ba080770e6c1cb803b174e038c093403b87360e5c0d88ba301c600ec5cb80c105c205b42cc8ba50c8e070a0b6c0e301820b841cd839700762e5c0d88ba3073a2bdc0b68ba50c8e0a9a0b6c5a101fd0306071816d07360e5c01d8b97073a2bdc1c88b9506ee0f6c2f385e30bba2e645ce8ba10b060302153c39b072e00ec5cb858901c605b41ce8af707222e541bb83db054e0b842f385dd173203045d042a787360e5c0e1803b172e16240d88ba30982038c0b6839d15ee078c31781c5173e165407f41c58bf21af443588f90fea1b9a0e1c39b072e00ec5cb81b11746130407185e3139e0b845cf859b0bf21af41538aa4838304a406e40c18976078c0b1870f11f617cc6cf8b9b0c46027c3f787690e92067459c806d018229d20d8c3db0d2905b61cb839b0eae2e9c093c3cf0e9d038e1cb839b07222e541ce8af7036217b401d8b9703c60ddc1ed80e314ea049c59c83a302da24640e08365072e0e6c1c88b95073a2bdc0d886270c4a2e5c3ab8ba707aa181c3068b9b03162e7c209841f1a21070631385ed07360e441cb8b9507b2160c2c4857d173a2e945cf877f0c06183435d8ba1174e1c3c3a2416d86ee0f6c3f78769033a1d24030809f01e1049e0d881e302d9038e1cb839b07222e541ce8af7036200ec5cb81e307b20ddc26181c1024e2a942c580e3167205b630486150c26183c5d08ba717362e7c3878757074a29ac41c836e81c7189c2f686250746038c0548b9b07aa182c5d38b9f0eae044c5db40e383861fdc8fd87830f3e0f2c0714127873a0e6c1cb8af707222e5401d8b9707b2070426185ed03c60f6c0938b3903c20d3c3fb816d0f062e945f180e317460b1c0e28b6a824f189c2f686090c2a183c0938ba1174e2e7c5c9870f0eae0e942be88ab15250d3e26186270bda18940f180a903c22e6c8fd83d50c162e9c5cf87570afa1e7a0e0c627031b006c00f8157154900ee1bb839707360e445ca839d15ee00ec0c68a75069e0b840d881c1033a01b45cc806102f507065ca8af705c206c42f687e5122247ec43083ad091a2ce41d180a903822e6c0b983d50c0a2e7c5d38ba10e1e1d1429e85ae891b17b43048615095a2e821d6c7e510c247ec48887ef172a2bdc0d885ed03c61d345cf87491672182430a861317422e9c5cd8757074a1c3c3a284b90b5e14b4311434f872e0e6c1ce861b15ed0d360ac86ec83ab196c34b418d873a0e6c1cb8af70c360e5c1cd834f073a2bdc0c680fe8363056c0b18b390c122e820c6c39b072e0f6c0ea80f5007a2dac139803b069e2a940c686c1072e0d3401d82e10bda0e741cd8af703c60f6c34c86a90a322e94246875b0b1a2e640d886450dde23e443584bd13b106c623184a3187106361a6803b05c217b41cd839707b614840c683ff03361a643548b9922fe2e945d1875b0c92163425e8d970361075601d82e1072e0e6c1a78aa5073a2bdc03083ad003600c401e80e716d60d340808b9d03aa07ac02b80fb23aa026a0eac39b072e0ddc1ce8af70202) (ReplayFast.packedGroup 6 0x86c12f4c25866204f2232c6f10366199426a846497f30044744844917cb2f8c261842297c71a345f84bdd83861b725ebc23903f50f7600883dc86870fc4973432586860c92382c3f10e0917c61a985f0977f140c0b14bb7993a32fa06cc5f701b107a607b81e8839f18a40e74ba787e243da0cec35303390ef660083bc974b146461e42cd80220b32148c05905212a5607b8a94974718148fa4ba1801e4aca5cfc00f05992e761c8891a8aef176c2bb4b338b2e2cca571c3f115c52e6e37886b1072e2b3a5ccc6d90c1a1b525cbc0f7026d2e5626b803d2505296652c822086df10d4119836f17152e4e29d8a7c895b0fcc2564b91800e1bba5b7c40b0e8a06d4378862925212da68608b6908312dae36e86d5199e15bc307859305c12da685c9165023a008c10b4b5985e23f3a5a9c0071fb23e7c8dd903c969f0a145f34b4d84d2098c1aa82249673176c30285b701f647d2351c4992125051e3ad81468aa7182c17085530949141e28382f30d4620a2591c55305c1275e2808b0884cb0c6c18e826491032bdc80582f91f2121fe43f888090d7275c43582f91ce52c6e8fd91e495ef0bc47d54aa987e64aac6c94aa787e64212483c31f02c106761c683af120e067495b4aa58bb6180c1704aa1904a0bfa2dcc5db0c0a16e2549c86d1c6608bc70b48a7a536229c0da4a8596460b92540cc250fc929d63d888ef8b6a0b821dec5270ad60cc42e79157027a19741de88ee86530cb419482d693af0bd443546cf8d9e275a536c00709861092535c68b08522f0c4dc86e8946f213488f8c6090eb16ac43a8cfe93f7066c628845d0f022f2412d808b00920d761ae8cb293b3015407391ca939f10bc61149199b42002a48bc31b228107be0f792bf09ae102a48ac361029d24461c286b291f7150c0a0843518be180247cc017222d23be577856b19ca1b5a2f6c5ed0fad1bbe22386ee91db10a498448b187e24352455c009000a2a3a442c3bd1865220e313862f0b6d21b67058fa104663e1a133c60122921f92130c36304ce347413046a3908e1a8a435ce7905e23a3a047c395011d0f9e316860307cd21a62c884cf0ab64a6c2f382e090c3005c8dd456f8c5218dc2b7485585f22e1c117913b11bd20e688086a70f86237a411c0151501207e2178bf890372fd46db87008ff30b747cb46e78ac21b9a3fbc0050c0a182406946a9800e0cc435447f58de206d433282dd04bd1fce1f991dc8fdf0a8c6d447eb95de15ac2e18b650eea2da437347e987e635c23f3c51909e91f961f886428f7b1b6436a83b51eb11dfe1c683b1258e1dfa3d8c4f709ea1eae2ac87858a2a0b823c1c04f10451dfe51b82d68ebb22844128757899e122239ec10d03261cf40c7474d802e4bd23a3c44305c11d1620681b509a218fa382c643093230ba377c42508462aa426146ed884a4b3c21146e799ea28ac2aac0f90aa91afe2ec82e0871f14642038c99081906de59a83eb071e06da35ec22724b507960f281e723b2009c3c687bc8d5304e459d86d88b1310a401340c3899a030a03fc78b0f8900ee3268589007621a403f46978f9e23b233cc2b51479187630185bc8c3710bc6494619863e461230bc2450652087a2ffc49916b117e61918b568be706f462b88208be30cdc1e783028bdb215420d404584a201122e5c04d01ae1eac3b545c3800e16c62af85af89ee13cc2cdc427216218142ec8cf505c1162e21386dd0c220ed43a7458781c243ac3a44585871a207a2c1c5f70b02079425a84130a8f1e7c43c85468aef181426382e08a5b167438145218cca492c33044c38c1625ca260c01115da31443f68d330b1e17843058aa905c112fe223855f084912f63788acf0bc61aca25dcb2b17f112b697984e082c70bd49228cc68247001c85980bd105613e43c69253081902f685991bd24610116110845d002231440cd8123008a134c00580bd00f6058a24fc3bf2195123600b889704120ba411392311962110627c930c851b0a345428cd8887f06440c4838f12750fde23b8ccc8187030c5a643ed8dc235e48a741c5838a08521eec047196620921e5c2db01d90f2618e8c4a87831b8466288b10ca90eb621a8bd714fd0e962118425098e0fb2078c2db01e10e7619885cf1aa604f21b7cd7500550d960658d3701a50d46023804109ae118a1a7c477069b0a14605434b9d221952165c31d16350afe23b82be858f0a141ee42bf850a375a153c42f087638e2145c6a503c7211c8ee41e183aa3d0c2b0905c83ab157c2b18f32838b02ac01441c3884e42c41ea41c1851a150c42b88e9240d06c61e08b6e833b0b741aa82d6831b0e341d7837482db164420e8d4c82c70b4407841438c0a12aa094c5151879049e1168121863a361207fd1191b460d8c5df8bcc81cb103c40d840681c7164417040df8c0e16da05fc2dd03a9026622c840c80770d2c377403987360e5c1c8839d07b20ddc1e78b9515ee078c01d84b10c6e02fc5ce85d101be026453a84d909ae13342698ba3172e2e6c5cc875d07ee03fc0a9815701ca006c01c884316d62f743258440813302fc01d839707360e741c8809881b3104c24f409981aa0f3c1bb83d9172a2bdc06f8b9d0ba218dc25881e301fe054c0ab801b01c62e8c26a84cb09a22e5c75e8b9b173202641fb80e500da32dc06c862281c703fc1ec863702ae))) (q (ReplayFast.packedGroup 6 0x1b8452d460d87e23ccc1f7903120be00e496a81410c1a15d431b89728c1b1894301860d071e259c4b786c10e1225b2079c039044e0fbc1f880f320be40c482b905d002a0c248b58823081a157496a8519231e3cca8ccc71b12d945ae1f783f120622434295842908aa0b842ae916b1e65463e360905b23171c6c8c2c14112d945ae1f8900322bb0c7c03f43098a2a2c7a079c039044e0fbc29585610ab203cc8228f2d061210a47e9ce7900ff49c403f8cb0861300e42ac80f30611289e4758a238f9a49c2184c3ef208e00e42b08f2d208a15642a6801b044e14ac94090410e6e289c6528fd90846093c2558155099a25bc00f894481e7111c411403987de0fcc1f8908720a6382c07984c11c86420401c908525021cdc1848a23164b00543774a239e460f2c4a24309888e289c2608b912286108c69b84a1128a43d400f8b3b12dd00e61f983ef1c160fc482980f30982390c223907f210e15ac2b28f3910463a7496a81411446108c377925f0942005c84190f51f5e1c6c17c86f9050a25b401c830912a1288e07983ef1c160fc41f99053088e1594411856b0982390c79183cb144503ce1f883f320a641f47e980f3164a15c61f9908520fe45ac84340f39fa60fcc1f78e0b07e2414c8ae91852316182c0798571227a1284317858f02fd462e1f983f10846414a079c3f31c860fbc70583f120a6182c89e80f30c96288a8c2c22707e641f47e9908507de382c83f83f120a6421c2b38423227a123c00a80171d3a3ebc6be87ff0f7242048bfc68b25b145761f78e0b07e60fc4829801117fa163c8ae8567227945ae840928122bf1a2c39b8a56a2bb0fcc1f886ed20a53f4e1f78e0b07e20fcc82985651fa61124008913c9fa70fc41f990530ad63ce483e907f1c864b5484089e502823f4a8adc5e70d621b7c32a915991661e4c658513d97c625ca079c3cb05b600545f180f294470fcc79c8a21a5aa2602325c3ef1c1600540088f228a4718c431b8523224d19263248a4f1446192c4dd46498c9226bc32389b88c9319343248a20a2770fbc8228d2f1fed26764ce80a9225f24fc34d8942933b269434d89a6924706bc4ce892301562652893c443080e131c5f85119a1123ec41428e9e9647159459150f5888e3272875c3f1050a016474b50d7881e18b420650d188ae0b82864c3f11eca3a5c0d28971832a25c2816c0390e55402e223838e9fb70fbc00680131c5e3e7c3e3d27105e21f1a3abcba50eae0e3a66bcdcf01ea34ac1e98cd69fa71a2c4b44fab845e04827d0c19513153e4680087371ff93e1e39b86450dc21c0452e4f858e6e284a73cc3ef063e3fda60bc9450e6e41021a5c40717ea4474207801508522284037834b182e08e48468f3b05f2050473c8950869738347268e4b1c8a0be43708305140901be0378e0d1c9a392c1a58e4480df01bc60bcfb71f623c647dc86e1028225aa037cc1700de3d0479d834b8696434a037c141196225744a5878d257e1ffc48e81f921a601bc7524c1787e207848508c1719613d6679c81831ee13cbe0ca8f729303050448e497592ea01ac03689ca92eb260403789749e470fcc74e8e4301ae3bba1a5c6e106952f1e5e38b509d7b25b4384896e9d23047434b86c89cf322841824dbba10a156482e42d18306016c0de80cd05a236ea6a3d2a71766351a1c1c50d070647726e9c7e50932374a549d271225e304a436ca9310da39e411c8fda9d1f139489792709beb3c8c6fa82331e5d2c9632d8b24994b0c8c6748ca50d953a3665a91b707b6329a347c3ef26060fe20adc63902b61a3a73cc22d10d939ce1198652810f0edc1d783d3079e021a719c243048a0b5a392c243048a1c94714c2fd05ad316e65881410852316c08e4c5d87da31745434b058da62c148ee4e1b881a4b442054e179ae647ca70acd8b176628ba705c3f32075382602888b0915b1cdc0bb47fd89fe1ff44564dd78ace181421341ab97ae06ac5c54bd184722f426e5c04b1b2936f663084f69b6f181c6e18b549b6314e43f2911f1a9533ee29d811e8813005423f84088adf108c2b74c6b852e016469a408b811631aa2a3c5f7082615f42a34c2f80b6034a018c03109ae03d25d8c355185d2d5e26980ee8c2f093c37c86610c2e318c4c440b187a633ea057c3f1015e2d5c08f8bb10f9602c489c40af87e236c442d841b016602bc8cc4db18efa25ec05690b49b5b1b8497486c681bf23040c381910bbe037a4bcc19512f13696289854f09dd2c3e587811c9b3f11142a684249b2f247c0a748db84460894113829f11b51b6e01c86da9b27014450c4cfb85b6472a161c111155608e41178cfa80c7018c16191fe91ff434c47f8c129b03194436f87bc9af311149024d75976a075c3098426923f0d8448f4d73a02235c62d5901c91b736a446d86e89a9b08946378f9707a60cda68ec481081127965e189e508452d160d78b449a230c2c5bd4d0f85e243d48ca4ce5809a44e2667d31123292b6e2958ada99970a7c8e54cbf8a064a9a65bce8d021932ce17a80bc8eb30ca431d465f8cca1d6432f4c9da522197a64cc4f90852229a649cceb063a089c36386df0ccd31863788dc30db20eec6654c5785e62f5a61cc3b91b79129e26384a7098530ce2ed817b0b79301e19f848922fe178460344a78c16129a2dcc605166613cc2dc4c2f859e) (q (ReplayFast.packedGroup 6 0xfc482b905f01d600441238fdd110a1c6438d900320b60c6c95e89c281e30fc40758e9712b215d42538fa502f62282075c06f007e00e43158055028a03ac073859101e615d4305921e807f00e42ca836101e200fc0ab814501d64b54079c55d0496265a01fc3610b2a055c01c92d50ac60fc407880f31d2e0044253803f125631442f140f38ac24b52078c13f00720fbc2958899208e15842af8f2d208a410473c81df0d2e0472037c039044e0fbc29580f300de226481f8e950a9a15842af8f2d208a03c409f836102aa39e408e87c50f9643cc4078d7d19d23e7c1238fd881e303cc0b680f1007201bc44c83ef0abe41142b08f2d01e63a5476e82270796107473c86591c5e010c0078f9f25fe3fda32cc0d713010f2e0b6806f07de00e444c855f208a03cc74a8edd208e40fc940904123ee196439b8a5701ae1a2c7178d33207905b603783ef007222642af90450ac23cb40798e951dba089c0b68e2f0796223e06b8658893b0fc424e465987de41148239281182d05b61f79047207e2264295844d011e133473c8aff2082003c0ef8f9f11c243cc6be408f88462262037c039011e15342b0806f0f564b540b6888f09a61fb20b6c08f0072153403787ab0886158496a85190a2a1b040b680f3079629345a28bc1188a2a8c0a0865914aa28844b586e1214a1c6c84b465988861962622c96d003e28925e0c443181619665e086591905302e7278e470e36393452a916b1c892d164a1891d15460504727871b1c8d2a8e79e871b1e89293677b8e4b1d4a28fc06b891c80df00e404785590ac215340b680f3044e14ac5fe83cb149a10a4223844305c22a6c5fa806f0bce4b545518e4b1d4a28fc5a2891c95472a8c6228c0b1c8931165a28e6d1d4e45747424c0b9c9a37dc7108b6d863e2f1a5a2c0d71df23ae48ae8ed2954744bc49a406f82da023c5268447007215642a6844305c22a6c5fa80f317fa10a42b0822711424b540374a9ba47a179c2ee8ba4949b023c01c84070ab2336c2114a3f9e8205047254a21a122422438d908c878325b452d8943144a294c00f86471c89023e0b680f30072089c1f8905d1442023c0088c5120aa0d6c495905b0bc629543708429007e28fc4b58103078124ae623801d081a05ec07c8c4486b70fc482b905f0e321c6c91e905a811f28841f880f31d2e3b8c82b905f02da38dc1e580d7126a0d6c4a1871b20b61adc3588b6d1676197448e840d080e0404047892086b724d41c28921020a0404495891d06b633ca510c3f101e63a5c771905720be05b401c85190a2a416c360871b094e38dc1e5899b81ae250a253c3f120ae417c01c851920b61c6c28a86c1094e1fe61f8905b20ba11745fa899a894f00441f8905720be00e428c905b0e36178c205825b08de3e9423cc28505f2302a0b6c03907e2157c2ad85630a9e075482f90571dc605b428c8515087a416c17086c100221c6c22b840b094e134c51d8943015202ac23c89a682db0fc407980390abe415c82f816d00221fe44ced05b0e3622124b8c393140d22161f88e97081e103400e84cf091203ec2f385e91eca21760ca898e8ff30fc42af8e971dc607542b18c47081a0074267848901f617a47b28bb5035e25c20b6c3f101e600e42af8e971dc607542b18e370796035c51040f380720fbc1f880f30abe156c2b1854f03aa417c81890571dc6092c82d871b028a10f48db86310d822904204845502da2e543e88a3b128626740558479910a27c221ec3f11c6e415c82f905b0e360fbc818851525a61b048c2414587e200e42af905720be156c2a783ef2062092c82d871b03aa158c030801b0ff2139c28a82e10d824b54258847f08ae29344b68a31144a05142e3843d10ba11e23fcc3f107de40c42fcc01506124344206424b802a1464623830915461032079c03907e203cc3fc800d0bf2092c0758fa512b215742a880f9151e265e4cb91b6933745ac82a499788fe115c0cd85e292b30fc482e82271e66248e1f89003063e4bfa075c54d0ac21564224895905c203ac96a888e849703cc3fc800d0072089c1f7852b1132411481f8edd0ac23cb44918fd9071209441258bb51ec240f460681af13461a2c820492387de248a2fcc0f30ff2003401c822707de14ac12385f91132411476e8fd90ac23cb4491c1b9064633a45a28f608bf303cc3fc825b048e003401c83f10a560c244cb85910892115c01e81731dc641747ee82e10372183c2ae8f651e6606bc491829f0bf1265e4128d570b1e146427384e908fe1ec42f147f980720fbc1f88e371c5e46f43fc47c988fe355a079c03901e646748e687c90ff31fe44acc0150a2a34723fcc0150a9a1564170840909d231fa3e4d1cd007203cc8ce856100360fbc29590451e5a40f43e4801304c64b540a08e7912b23a444a9864704361fe44b447c981e60fbc76e8039233a15847969045239a15340dc8bb51ec206bc4cd801b000214ac2118e79091e265c08f8d6b0f92252429b8a9aa39b00e4079919d0ac2089c1f7852b085246f48228fd31e5946f62ac854d088646de18482e0a33b006c01c83ef07e2417c818905720ba415400a860d0b2211ac318847f188e295482d86c1233918361f883ef206200e430680f9151e178e1f8905520ba415c1f7903120be295482d871b0dc2296c36085e30bce101a8cec71b22d7) (ReplayFast.packedGroup 6 0x1a5e2ed85e109e1191e07c82e10a2213ca042c0f90c4a074c02e80cd010a034a20bc0f9082d10263b183b3081201ec20bc40101b5102620485610aba1d8c1d9803907e218c426784d3181238dc33b87e71156105c2de44098ec60fc420481e103aa3ccc7a28f3d17d615640788f3b09a21cbc8af8f3e88131d8c2048beb17e203c2276c6490d2d10263b18647081213b4323803907e218c4314863708fe13443c285750eba06cc7d2848520aa38dc0a882390f8b05044a544ed8ec60ecc276807a8f0b0fc431884cf09a619dc2428e368c8f00e420283ff0a3210f464d807a88130ecc276807b081230cc27a44ed8c5a13d21d9c3f109da13a407c862101f6133c2c880f1088e11748018f651c6e417c799815106da05044b389550c8e251c0ae83b312911d8e1f783f120623fdc91590450ec614ac2ac8561067e3cb402a831f1fb6002c8d184e90f0a373c2f38c108f0b0fbc1f890310ac23cb4823903f0a9a1564295922b208a03ec4838dd5208638bc0a8918a8ec70fbc366c3f1084e40c233bc3f120be00e482b905b0d821c6c33b469794420f0233bc943144a008601089bc890b00448d1408589a6002c0428485002234aa33ac9490152257a2a2c3f307e217dc2a243978ea21cb41cb88968cb30504306464d8a3213ba16fccb505be3a32323c5e916c118ae4b4896f0cf6253a306cebd12cd17e617a85eb863602f22f1c93d125a191c49f459594ba291c3618a0e8b1f29744f7867b149d129e44b888b247511e6288844d8c4213c21e5c1af134d0d86267846286b71de435841a78e12269a078c07b0b2203c423583ff0c5a10041f983f120a6417c82b81a70ab60b842fc8ad70bd2179c74b888501f61c6c7b2905b032a1ac44c386cd0e1226420d3c3f107fe18b41f990532006417c1ad905d034e1f9c54d923d01f203ec3968f331eca0f3c1ec8391063e0db419b8a0a834f36ac3fc40f180f60ffc200859100722ff407885590abe158417085e71536206c88e81a706c2391451091851e750d8688e803906c2302c11c823302aa274c7f783391e4a3f3c370831f141d0d867258239046605544e98fec834f26d44de89bb12961a6c51f40f180f610741ff8bfd085200e41f980f115de2c8c2f38e4320fa421c83f8f39031226f48ad871b2105062611c82331f5e274c7f240f187e641f4348857080f703c420284c3084603c42f0858f05c2183c20284c3068200e41f983f1034e414c82f9057071e13a42ae81010d82416c79981f50e363b8c51d89a7015206bc4a18f65011201ec0c441a7990a03c60788423034d0a763459080834f18846a183f107e6414c56b848881e303c4305882508de00e41f983f11f5e414c83f829d227a00543b18e9d0bce0a140d381fd1002216433a86891b464204345907c853b03c41f9907f210e20947d7860b0072420c38d829d05c21b042c9895b137a289452d864d20f90a7623783f3090211e474e40f18c422b5c07841559f763c647068fb7028225b438d8fb281e31d8c20640eb8b1e1e1204cd1612479023e33489d480df0db4687403f927a01b44c5403981320fbc01c88990abe41142b08f2d208e40fc01f806f044e14ac0478631250241048fb8737194a25bc52b8fd90d1640f412881411c5d023e1f788990abe41142b08f2d0ab21534295864105c2023c214844d1fa638ba04cc0f10c5e18dc2c8858f02fe0fc4075803901e2153471b854f0b1e164404c860c81e300e40aa851506c203ac0aa863100720c24037829d0c4a03c420e83cb0802468c02e8cd6879700e40aa8515053a157c2238a9b0c6203c4075834a853b00e40aa85150c62189407880eb044e0fc482b8e371e6615d48db8e97053a3e946be87ff0f1a1454658842906c3188456b8406853b0fc482b905f002e2094450888508d61c6c434905a82ab03c4075806f0072089c1f983f10a56055414e8e371e660f2c1b08825114210a423f9003236e156c8ae8dba86c30f2c03780f107e200e4075829d1e6638dc82b905f007e089c7d2918f07e60fc41b0824a879703c41f8803900de03ac0aa829d1e6638dc82b803f044e14ac74b875d1f4a35f43ff878d22ca0f2c17084a7115605046588025023610a406a81ad080e131c06644a787e2415c8c7905e87970fcc1f883618ab6248c6dd429d8ab205b63208bf105c1055607880eb00de00e428c81010f5619045f8414595463d02080c3f1087a3cca078c06f00720fc42b080f920be415c078851909ce145482d86c10e36450c74b81b71eca069442e40f180de00e407c80f10c62450c1f880390ac2415c82f803f028a416c360871b12da29040808103131e4ac4503414580de00e42b180f90aba1584075803f115624ac3f380170b7a071c09a8bb106c903c61f880eb0072158471b905f0ac603e42ae806f236e0b84079801701e2416c54d87e715ae17748b0840681e30fc482b82271d2e3e946be880110b21ffc3c682850e360be433b846f080e10a401480f105aa0a741cd897081e325d42f589da81d701bc01c801101e203ac079c0f901b503c600885910b1e1032075c06f007e03cc01c80eb0a2a1eac170855b01e103ae1f88bfd01d63cca079c01108ae03a402140eb87e203ac74b905720be004401c822701e63e946be8285100a1e9c4ce800107e2311c00e846f01f6433c7b240f38072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec412871b08fe3e9474b82f3069902a604480fb09e61a6406c83f10112417c2da806b05c6360c04283f309f20ffc1d3847f05ea415c59b8e9701521c6c46e8a25149228ec3e09151021a04540cc858281b3036404283f10c5a139c82b807b104a11fc7d28e9701df0a1447e40d987e2021404480fb2206416c5a882f51052211c27980a987e2417c27c80a90d4d02ae185813c81130fc406c80ef010a02241ff90031eca01ac771800120be0db4055905b0c9a440c2d185db0b7a03e43048f33035e46ac4cc899f022a2e741ad894881570fc406c80ef010a02241ff90031eca417c1b682f505ca20b48a980ab0b4613ba055c3f1181e415a044c0ef07e203647b280850cae416c0449003089a13e482f82f507e20db454280a98e36415a044c08501de195c05580d9034a18241f8905f00d60b8c82d8f651dc6360c6bf83f320ae2cdc38d8a25149228ec4d384b5015206bc2a38943032e02244c741a58bb60e9c3109186815703641f8808508fe3a5c26984c70c5218c47b2806b1dc606940ca8983124202a405590c91aa625da077c3f101b2021401c80ef00f618c4314847f09a616f43ab86770597302471b40ef87e2036482f90571eca01ac7718085099e164431680f108ba0ecc71b87e720b61c6c16584810bce3a5c077899a85970fc482f905720b61c6c17086c10c1e15744d381af1e65036604280d90596133c22380f0859701ac04282df01b22ed42af8559007201ec31884d10b7a368c1c78a550d8219247788f731e7628841e540d9810a01ac21384c701b2050c263837f09de0ffc53640d9810a2f340428427098e01ac16f80d90956189c744815081b30214213806b05be0b2c75c8cdb00d63be477880850c4e184c302864d0e023bdc37080d88597021474482ca89d73d0c26185948597109c035808505be109421483ff08020f8c2788d750c9a2fd42758a3f019a3d0c79d8f131bee3ca47a284c305960bd41b68f25140a287c2f8877e819b15bc06684098dc21022066c0cd148d15be0a08e4489d70fcc4b58949098606bc7bd91e30dc23de2261cf431e761b847a0440982823932202d08b1c92405c84d82cb1fd50b7e8d280f90ac210941ff85b909e1021604284c700d60a6c241408587de021436641f5801a31fa0d3c4cf083d02161f783f12062021426384cf084503ce33a891c810b0fbc1f9903b07e240c42b08f2d0abe4114823833f0a5601ac76e84830bce3fdc18f8fdb03723d846ba836d035e34bc0d3875480d70fbc1f88085098e01ac079903105be00e420e855f0a9a158419f8483208e07d49408aa51e5a179c71781510cb10b7e07983ef00d602141f8903109460b7c59984f307de03cc035808507e240c425182df16662ce427742df87de0fc40798117884a40c2079c06b010a131c1f882df081213ac27c840507fe144428c83a70986416c309900305ea045c0228fdd0ade03cc799456f86362d44415883121721f0410b8d0922a1045e1f884f91c6e15bc7998151028202f44b28117129115be07c809489d710240358085098e129430584ea88130b7c04284c7088e01ec5e642df80d6021426383f101e20b7c82a84a3074e18f420084450c8215dc24085e70bd219348d18e9f14423cbc4c743a78bc2357216fc085098e03c403583a7081217841ff85110a3219042bb84f701f20b7c1f88e97001203ec5fb8f65034a3e82204c085098e03c40358409094a13ae30284ee8813021403584c701e213ac31e43a7810a131c078806b08120ffc1d384eb8946111416484ee893b3cfc7248659213d10f634590971f0e42621d3c3f1074d102604284c701e201ac1f8863d0bc2144432083a7a0b21a2c82b406b810a131c1f783f307e2414c705806b00f6109206cca4712d6033608989a480d70fcc04283f120a642041f78e0b098e11bc2228449088e1904721907d090217a483f86911d3a1a2c4c5806b044e0622035c68b085229ac6b18d3700d624f2042c3ef07e60fc404290531c162fac06684cf01e2109a066c3ef1c160fcc1f8905317d61084066856b07e641f41f78e0b01e213442b840cd87de382c1f983f120a62fac210856f01e102163b18409010a191c06684050bc20ffc288851901b2036c16fc3f11e66444c21e40d987e2400c28c905b05ea13e46c18d7f013e3a5c06d80fb09d63d940d281951072260c4c2897d130e17dc2be84b501b2172443740cd88121d8c31e83f10c8e1024267876305be116482f845d0852021480183a705923a4c1f885b51eca015482b905f1c6e3ccc0a88141019a416c59b9198874f0fc482b8e371e66193482d815105ea1c6c0a0872112a103361f8864d0b46182482f80cd06da035494b8791004d0b7e3b18401099e02141f886471e66360c6bf840920aa0e9c82d88ab0c9a440c07d8f6520ae3a4c16f90ef08d638dc31385790b3e05046e7896512be25a404485f7096e1a2c4a3819709390e9e267808507e2191c799900308121d8c34d845b09de0b24749860900aa0e9a34dc699099e0fc42358e370b3a167c17a814112c625ac4a8869b0e431ccc4b646478812109a20bd08d1c9642547f690bd213502162048427010a1d8c204841707e203e4881905b2006360c6bf8697021e0fcc32384b108fe134c82b8e9703763d9427984f9034a065417a8983130a25f441c87210a8d) (q (ReplayFast.packedGroup 6 0x184c07c868b134631dc75c8a45022625a201fc001004203c4450829d07e614542f2907d20fe1d4c3458e9d007e28b2163c017179a098a14ec29d01e20b1c002801500221e5c17184d505ba008414f83f11fba0a8c77180cf05bf0b7c06542dd81e20b74171c2e308460b8c1638007053a0fcc265834b028612ac1a6860b09ee3f921a6c0f1004200041f982a31dde101c04287ab08490d2e16382e3184e0b641f083db099603c400b801500020fcc2518691179a101c075863f1f5e420c83f8e9d0a4a0be414289c085c703c41638011002a1e5c002829d00420a7c1f88fdd05463b8c06780cb09960b7e30984a4858f03c4000840b01e20b1c16ec44717850b1e00080f1081e165c26a829d07e60fc48298fdd0a2a0b84163819b17850b1e1f8802105463b8c07883f320a6146408082c581f215740e98094853b0a7c14e803904410a7614f822101e20a7c00083f307e2089c05f8d57084a3e948298c4120b6434c40190e5044a0c2c5a8900281e3008414f83ef07e60fc4818903b01e214ac01c855f0ac240fc8238221208a3cb439b8fd906460a8c3658edd11d623943e688a9023e06b457e848f083a45fc340894d207903c61f783f320760fc48188021053e03c41108fd905463b7402e829d0b8648ac91291a30016411c9058ff71ec203e43bc836d1e5a0c6c16286dd18720d642e08333184e0ebc31589990226285a162c74f0d9e0ed4505429d87de008414f83f1206203c41108fd905463b7414e88c115fa128c397429d87de3fdc1f7904507e240c41f9903b00420a7c07882211fb20c7414e855506723e14823429d87de411414f80f104423f6401082a31dba40f414e8737208d0a761f790451fb20c741f9903b137e284c119822f067238bc7cf80f9185503c61f78021053e03c47ec82a31dba0a7402e83ef07e240c47ec83f320760b1c82282c51fed0b1e2e192250da6109436e91a30016167432e8c39145600f406542c580ba089c1f783f3207633ac18e8809101e43cc8728a7706ce09f4823827f06da07e47b08f9f0402468a14ec3ef004203c47ec82a31dba0fc4818829f1fee109402e83ef07e640ec1f89031053a0c6c18e8f2d208a03e48e087ea853b10a402e83ef044e2c8406580d5007a46a471740f1844e0fbc1f9903b07e240c414f8225084a42c41858ff70b5e001c07d92ff1f3e35bc8dd846d0c5e189c2cb85bd09dd00861f78021208101ae07c913e804300841f89058804301ac010407b8bb216da035c07b0892110c2148001010a0a7c03580b7188205f407888a109f21454170815d034e02e4112830b2136392479f8cb3202d03c6000829f00d601ec2218449016e05f404280f1169a098c1e983e1084e089414e812909de0b841ea815d0da60cda14ec0010b3630fa078c001053e01ac03d8443089202dc0be80f1211505f6620808517ea1c1c2e18359081e1b7428a81c281e30884000806b0886112405b8c41010a03c428a817d034f070c369417d89f23ed484d909d10aa3faa0aec0f9012a18243ba40f1800201ac05b8c3e8173101484e40b7800202142ac855f0ac203ac17080a995360d2a03dc001010a01ec0358407081614642e1870101121924845408980721092042c511088a101a03dc06b13c901d60be813c80e7170c207406b8002111c2038beb179a33d401c8da309961eac010c3f3210100061f983f10042414c000808500f62f32000c07b07e600841f89053010a3a24042802107e641f4000807300ea120483f822700f60fcc03580211dde0fc48298085084a109c2148307172a123c309908118461a2c457893d134622a4053917880eb00841f9808520fe390c0c4829d137101ce054869080030fcc0108e4320fa01ac5ab8f2300e6000416e8cb480e70fcc0108089010900060358b5700f600847918937010a03c41ff89350af61004214893d07e63a74721907d1dde36746cc83f120a611bc1f78001044e00a403a878f0f260b143d28537116601cc32a85d1070e109c24783e3016e02e449c85f5075605742d6888d111212a443e86e50a1d03c601083f300f60fc42129052815301ec1f983f10042414c26381a680f70fcc1f8802120a60214035803900f611fc26884d31b461ca483e8e431e4602260c489248043021404480a90042133c22380f101b1008601080a9010a01ac16380390abe01ec23f84d109a6368c39482e31dee3a9452a82de85c7146489342dfa11a392c06b85e2804302a4044808500420364163402180720082163c0a9011203ec042869711e6144453a80a9098e107a0d2d01d0e36405206cc0fb0d2e133c1ff844511de13c2010c699015202142af807b0042133c2688da314aa192451040218d3202a4042855f01b201ec31884cf09a2134c5fe86c1144a368c4a18021181501ee04280f1088e01ea06cc0a90ac215342af80850bc20ffc3d586c109a2134c6d1872914aa4b4c1e040a987e2400c1f880d90072021404480fb01521f9c82d82c700be0692163c08507e20ba4179925b1f4906961f8905f010a022407d80a90fce416c82b871b033213e427a41998d4e2a1446e83670f82065e90d818e81b3022407d84f701530fc4801806b07e23b8c04480fb010a11bc054905b220614641f3801d0b763a5c00890571f4a0bc41638e3681530fc482f808508de02a431684e720ae) (ReplayFast.packedGroup 6 0xc0c1e882b713d2253c089899481930c141a582c315563edc17a8f92817f110c21240b98002029c3f680850ac2023c8d28613017242c417040b9814e000404287ed011e46942b08c41004218c428a829b0252228406488f7060a279c4ef810512ed023e2b080f900e902260ab815106ae01aa039c07301720004053803918822f343f68263060a109c0448c770886021405f8189021e2b646a68d1905560b843098aab0e5609bc0aa808f183d0aae05c800100722f343f6826300e606240878d4d084e0ac414d4073800200e45e680a7010a31045868073034f14540d34189800200e45e680b9014e31041828085161a05140aec0f90b5d051667084c3140902e60538001010a00e45e68c41161a355c45084430a2a069c0a287ed05c20574214802101723cf479f8f251e7642f46fb40b98002355c2148039179a1fb40538c41028a228422180850a2a0b840ae8c77044e1b040108417067202e41638189149225b408a8a108313008410a880f21ca069418d8b50828b0aac00080a7010a00e43f68bcd1882355c22188a10a2a0624170815d18ee2c3412184270b3630340e186350c26069c52686c1093a0514066896912da10f451041458986051452d42ab80b20aaa16ec9a11486044c4b342ab8002005c45080a7010a355c28a91bf031300e45ca8641084d029e155818905ba02fc5ca80a685bb0fcc1f8808920a5029e1f9800107e2414c1f78e0b031200e45e6907d0fda390c84082ab0042029c3258f23103a09fc14a8faf20fe109c53f848f0ffe1ee48bc40a787e60fc482983ef1c16062401c8bcd2102029c49e418987e60ecc721908105560fbc70583f120a6008400082dd08d20624624864b17d6484c494418987e6420416e83ef1c16008483e869303120b4c4d542dd87de382c1f983f120a6368c83e80a705b90ece1f78e0b07e60fc482980010fd90aae1f983f120a60fbc705802121020f041558bcd17d600e424786851b450aae1f9907d21020fbc70583f120a60084000907f014e1fb472183cb05560ac41d98fe5046642f44dc84291aae098a1e5c3f320fa0f04840802120fe45e4247805d18a60f2a1e0c3f321020fc482988bf119243cc3be83c1079627941f983f120a60fbc7058001088e2e445e68beb1aae101c8a1860b09423ebc31f8e9d20fe1fec84143cb87e60fc482983ef1c1600844f680a7088e2f3401c866287830fbc70583f307e2414c010800105560ac47f28215044e0ecc6d1907d0312439c7218faf0892355a1d9c3f307e2414c1f78e0b1aaa12845f5869280db01b44bb43878ad604f21adc3910d550d362d1929684d709ac50e41738a3231040b98406811f000404782e30cd619bc51642e3800228c43368a52853b005404d41e186da0b92078c001070d00fe35b905a80430d6c01f834d07e23e9417180f1053e000480183b3053a00841828c41188e00e400a8e97050a235c185821d1fba0c6c18e81e0853b00fc1a683f105e23e92010c35b007e0a74078802100020fc4501867d0cf61a2c4ff8a0920aa33dc1dac455080d0ece1a682e3007e0a74078800107e2145428c830515ee0e1e4fe8a030cd219b48168a0686b700fc1f89056869b00fc1f89057007e0fc417180f10002005c623905b114214546ab829d0042417c360871b14a619f433d8a3b14be132467b42e3807e0fcc1f89052811f00044ed808f139502de6ab88a1059a21842cb846a807f03c414e803f1b460a7c110800105c602143f680b71aae102c20380150b86145428c87010c923f9c844908d1c8a3ec488c822d05f240b44dc89b10cd226f205bc00101e200fc17187ed010a0a746d1829f0442008422180b7188205f41a68fe71c8a0a8c778805d06b613bc201851500160b8432081a701f2034c847815106723cec30a83230ade2ada1adc001191a2cdc0058a21002e26f41168fb0869b000407882e3053a00fc6d1829f0fda110c05b817d188202141108c3f0a2a0b840ae8151034e0ce40e1829d00420a7c315858f09d6102451f434b9fce3ec47228f3b045a1f12171c0f100021fb4078829d007e368c01083f3014e41f472182dd831226e2053c3f320fa1a2c83f403f807200fc14f8225084e48241f9800101e200e43f682dd1c8600fc5e6907d084e109422280a70c820a7c112830b044e0a740108c770c56050479c85cf20222a9c6b392ff0b1e3ebc37088a10a3a420a16ec039084e029c0788425088a19040008515187d029e01f829f044a00e42128427216203c422280a700021fb414e802107e6050c14d84ab1dde37bc1ea84ef18ee057431581411d71029e010809f185a2e5414d83d505ba19ec4a280a713510b7614e893d014e268a163ce191e4a3f9c7f49159184500fe01083f3007e0b1c7f282a300ba3bba163c03f01e2000401c87ed179a098c6ab84450886228414e8021053e310428a8c7705c205741638e191e4a05040e1862a858f0a7401082a300ba3bcc3608ef71df6233c778403f81e2000401c87ed179a098c6ab8443007e0b6c95f848725ad00fe00080f100721fb4163800b084e03c400080390fda2f341318d57088a110c450829d00420a7c1f9803f1fca31040be851501f203ec7f68c77034e18d41ea8f251aea0334315403f80420a8c07880011aae11142218039053a00841f9803f0c6a0b847788eef1de6))) (q (ReplayFast.packedGroup 6 0x50c27b40c387de007c0558f9f014e03ec7fb8f61208e0bc41b688d0815702ac04280c2815702ac0fb83ef07e2007c818803f1fb2029c01080fb16a6496482089e51fee3d8481f868b208e0db44f6826b13a9030e1f7801f007e3f645cf83ef003e3a5401f8fd9121e0fc481880a71c5e030401c855f08e63b74076888e81830fbc00f83f1206216bc05340ab87de007c1f89031014e01b62b0815c807f0fbc00f80a7007e3e7c0558f2d01f201b4042c059175101b605383ef07e2007c81880ab1e5a03e401f8f9f010a03045d08c2b01863fdc05380f914f2017c00783ef003e3a5401080730002270c136829313c624a40d1806c81830fbc00f80ab1e5a02141f7801f014e03e41f890310dce13ca055c3ef003e00fc7cf802100e602ac4f089c504da0a4c14a80c114f20fbc00f8e2f021e029c0a0895325860542061c2730e3e1082060c3ef003e3a5405380fb034625e47b0403f810a00841f7801f00e642d440490f307e240c401f90c517ce40f42298e2e8157043c1f7801f041e0fc481880a70672170c0558f61017f03ec8da40ab87de007c0398021216a203c8728ff714ee0db4823408580420fbc00f8073216a203c47483f12062029c295855f208e41140ef904080e70fbc1f8801f2062029c039855f0ac241141918f2c80e70fbc00f8073208a0c747fb407387de007c0558073010902de3038d5881570fbc1f8801f2062149c042cf2d06363fda039c0a701f20fbc1f8801f20621fac5b28aef06fe42c422886050d7d00fe1f783f1022e007e03983f120ae00fc03983f1003e417a01fc07307e2029c01f851920b60bd4801401f814e00fc28a85190d82008403983f120b61c6c4f884f9003e000435388dd11be1f04403810d032602147d280171aae1fe408080f901560f1c4ed40ab800201cc1f8803f09f2029c28c905b0e361a9c46f880711ba1f040868193010a3e946ab88d910a614543608a3104fe2e2417188cd0cb64152042c07307e2029c01f851920b600040fe87fb04fe43ac14e8e96807f01cc1f8800111423e9400f905d014e400c01f905b05e6021411380390f120c7c1828f33140203e405586c311822822042c3f100e6400c00088a11f4a00fc82d82f3060a26b40428fdd045a02fc0088e36810b01cc1f89057200600044508fa5007e416c17980a720be1c6c04280b709dd02161f8807320b60bcc82f801f20ba14ac67690b31056238c0ef9058807f01cc1f8800111423e9400f905d014e31046238039002a415c74b828511fa0c2c18e82231fb9007e03980a700420fc400f852b0072075482f80851fba400c5ad831b035a42d410c880f06ce0db48728f65216603ec02f818703220ba41c284e724b63e94179803e817f0004207408580e60fc400f9057014e153c2ad80390002400c0428519049622841118e971f4a0c2c077408580e60fc400f905720be416c38d9003014e0bd4042836d1eca03ec02f80bf09f2139c0cc40bf814e01cc1f8905f200602141b68f6501f6416c17a90570e36000445084f5016f0c1459b8a06810b01cc1f8905b20060bd482b905f0e36000454284f911420c145038b1d13ed007e0538073004200041f88c4120b6007c042800701f2103c79990030a2a0bd405f8fdd016e0c144ef905705521a5407840bf80420c6c85a80b9a1fe2d42042c01f0002029c62084f709e61444480808501531b4c8f886dc810b01cc1f880a709ee007c27985110a2a0b842da8f6520be24040008c410042066c36e830b010a0cc47ee884b2005021608080a6803f029c05484f3003e13e404240a98c6e18a403983f1014e000400480c101f203ec26484d708ae3ccc0a88dcf03ae38dc0a080f31dc5021603983f10002029c620905b0042066c22a8e370816355c00a8fa51d2e0be4054822721a61ffc40190b910be08543528fdd0dbe0212054c2f907e2199436f86a520ae237c40387fa803f13e42588001014e310403983f120aa007c26484571c6e02a405c88c324b63e944408239135902e603983f10002029c620905b0d76360c6bf8021010a3f7411983d7136226ec4db89b31022202437185f70a8a1f04879887921a61e7c7d285d5254a496a054c3f120aa18dc82d8021161a02147ee83d70152203a042c3f120061b6417a830b066202f4799401f80e60fc482a84f90c6e00040538c4120b6355c7d282f9010a007c11390d3100602a68729003216e1b6200fc07307e200046ab8fa50c92136400f813f02161efc4018bd70595007e1f880491c6e08e449289af003e252a042c3f120aa13e482d86bb0dbe2c3438387b711860d643528951140227e44d689f511be400c2c08023045e045441982e507420c92039c0a700e6170c2af84bf00020214207840b02fa069a039c001014e1fb404280b9017e156403987ab05c2101c22380a880e701cc5f840bf884e01ce053800100e6145461f80730002029c28a841d080d01ce00080a7010a01cc3f680b902a205cc05f8559083a1b0417084cd0996368c38084ec817f00040538173010a190403987ed017205445e68701017e0b841ea81430c2603244e98a5904422b6418280c3028a0b7439580cd12ba25a44b58949123a25bc30689650b8e13142bf8760819b033451f40c98002029c0428bcd0e0201cc3f680b902a2008419c84eb0192005c92d893119ba) (q (ReplayFast.packedGroup 6 0xd2e0008f7b04620d2a1f3c30b09150f8e12492eb0de2199463181b287bf089c6674231861602e429580ad1eca205c7bb87051d8502e62958f711eae02e47b982311eb60f8c7bc8bc707be3dea1f1c3e71ec214ac7ab80b91ee608c47ad83ef1ea202b47b283e31ee214642dd801d067a03e442b885b0fa63c4a1f7c22f1b090f9e7ad823101723dcc0568f651eae14ac2178b8d0b4a1c9c42b8f51044e439465183e3801e005c7008f61087608cc393423184623d5a1b7c14106dd0a2e000923684633dc41458f5a81733d5c05c8f791eb63dc411883df8ac60f9a118cf711eb60a2c29582311ef50a2e18e831b1ef6158c7894237a18242e420c8437042d0576000828a81bb00043d640b99ee202e47a882371ef603747b08519114221a441240dd8a5602e47a88f5b1ee208dc7bd85631e260c6c378855b0a9e02b41ef825b01ba199428b815c81bb08dc7bd80b91ea202b42958f710a9e3d6c2b18f1306360f7c12d81b30f02003c56782fb01ba1c4c02343df87ea3d9470084650862089c393423781723d447b8852b015a3d9411b8f610a3222ac00b8c510b76002c700833d01f2215c78987cb078f050469c42379eb602b47b28001063a08dc7009211179108de00092fb150502e67b8852b01723dec2b1854f0ab63c4c7ad831b046e3d8428c8c512336380211bc6f11ee202b47b28dbf1c020f1c28b82e11b0a117c11b43c780024844567415d88be0b82091c1211eb502e600080ad1eca14ac7ad831d0f5e43dc8a7877d11d2430410b86c90832089c1a440ad80023dc40568f7302ba3d8405c83c7084a3a241eb84291eb638047bc83df1ea2274c11383ed1ef616c43f592391e260c2c17a812287bf380462b82390ffe1e344298cc91ef61fac6588f12878f05747b080ad1ee63dc429585610abe0eac7898f7b1ef22db47ad40b99ee202b40ae8f611eae0f1c7b98e891c020f5c7bc8f5b01723dec3f583e681730c7405c83c887af19346208d9f0aee109a1e3c0010abe3dec2b08f13064614ac7b983c70757157c2ac854d0a322a6c89382e082bb02b47b883f5075605741eb8425173e28ac2cb928909e50f5e0ae83ab015a3dcc7b8852b0ac2157c7898f7b1eb60c7c1f18001063e2e7c70083df0c861eb421d86df109a0ba464b83fa82bb0eac0568f711eae0f5c0ae8f7287cf0aa478941638a1a058a0aec0011eb605747898917222e003c70043d79eae3d6c7b885611e26157c7bd83230a560f5c1d543e3978e3de21ebc001222e43dc00787cb24e238021d5cf5b1ea202b47b98f71000249fc7ab83ab000208bc1eb8f7905e61f721ebc22f25fe04848e4830b1ef63c4c36c86dd16ca42c43ba86f3120103c607884228797190421043c7950e3de21e0c7cb24e102b60568f5a869714ac1a5423180020d2a056c2311ea202b47b083b3802e1bba056c2311ea23dc42aa80ad1eae09242458c7b23760edc2e1833706b226246318660864b0bd419242a980020c6c91b40ad80023dc41188f510aaa3c4c0568f7b0b86445a056c00104623d444a08e011ee2155478986bb0f5e190c3be8ce9055202b2118cf7104620eae2af8f7b0ac23c4c1bfc001063e45521a5cf7d19c63dda118cf7115da380411882f3179a3d841a58f7b0fd63c4c8c88f57084a10a425d434b9ee22f347b0823105e62bb470085551e260c7c192c50d017908c67b88f7904623d845c8910284633dc494485ae815b00047b885551ef6089c05685af04463d6c683830b22aa3d42056c0011ee2155478981411a26345c7ab832304620b1c5f08f5b05c61f343bb927102320b0c2a083ab015a20cc9568cd9163642ca171c0010c8503461fa831b18963dcc0a0801b1eca085c85a8431044e03444188b511ef20b747bd8601175a34e216ec465059718bc31385bd1b490346000829f086205048a487930f9a1ddc88a8027023202b424780d5035a034476142c78efa0b0e00087ae85571b641dd8c7106650aa63e691490a5649c454183231eca157c7bd429da4623c4a139c00100964352136c331195109ae15185fe846b000487b421988b64342050c0a1004d075e10b88110f261f3462d41a785e21a0a0d1c56101f213c20ccd1eb042d0626391804282fb13e42564155863a0c6c7a14153839a034a071c60301c505163138156822f164c37986fe822700042d441018c6e054a079cd3f032103c62a6864081830c6c06040ef8c221cba061c60b05c103065308216815700046ee40a7990204da039c435046a0f5a01fc053077e3684810403980024352010c0011a8223b4374401f800213fc1454001803e0fbc82083ef003e029c00080fb1ec23fdc823836d000e00fc13f83f12062008401c855f23da109c21286df091e10a481f875f207a499432e904304121c6c2838f9e80730fbc00f80a7000203ec7b08ff7208e0db407c8f2d07e240c401090450e6e336489d882b0a561ee4213848f0fad000601f83ef07e2007c81880a70002411c0398fd9018200e42af85590ac240fc1108223208a1cbc1579041066e1cdc1ec8a35258a02aa039c02100e642d440788e9101a22a41f7801f1fee08641f89031014e0db47b0805f0016170c82290410fae24240ef40ab8cde297a01fc3ef003e3fdc06183ef003e02ac7cf83f1206200fc7ec80a711fa0c2c11188170072033621390b10193) (ReplayFast.packedGroup 6 0x140447343119ec23d447bd8f571eb60c748c9804085bb010417c88ff0ffa089c19d42ab95da14ac95340d19c023d8400080d1062202f606880bc8173000405c42a98ad624bc51585a10db107b600083e4836313e4567413d800208b41f24125889e476a068c501008102f600080410173463432140ad851e0b5a024c00108ee07b2020c0bd01a202b402082cd1ead01060008f5b017a03440078041222e3c4a020c0011eb602f47b880411ef20bd4068800f01f2002c0258d111ee2049405e80d1001e03e400580b90092010409e81390f6e19fc36b4049815a034405e8f7106320122020cf5b017a02b47b880d1001e02e488188ab0a32193432b8c4101f245f422d82190aee3c4c304831b13861d4435886b7257a1de417480412166022c415880b01a502b605e80d1015a2e7c7ab40ad80023d6c0568f13017a03440079116815b02b47b28f6103623dcc21780bd01a2003c7b8812501f22d9427c82318016012c94941b1817a03440078f71024a02e4424825b1eae06c478982a91ef21bc41558dc2836303e427b8dbd046211845a540d180023dc40928f5b017a02e405680d1016e3c4c16e8861064a3de417a923706161b6436e89dd0f6e30c40d88aaa864b005c3268657188245f42678d030b790b7605c81251ee2034405b8f131c0202b47b28f6108620b742338141064a3dcc7ad8001028210c430d8d6914fa453c86a889f096614fc3c69165245e009c08c823b014a01942c3432586161b6436e877903622b0216ece011ec23dc405c812501a202dc7898f5b017a02b412482dd1ef20f9c19240b781f22d9419884f7016e1b72068ce011eae03441ae8f1300023d6c47c80bc86bb3804068831980023d6c0928f71017203e48818f7905ea2d9427c84f7016e2c12068cf5706323c4c7b08f5b015a3dc416380d085530aa47ad43199ec200047b8812516ca13e405683119eca10c498241259eb602f405c80ad1eca3dc47bd812506320c440228247131a3dcc92d82e906ba3c4c18f85430c322f1c21486571ef10d7607c910306060f141a98138862302f418c8125001e3d6c7bd80ad1eca02e47b88f57063a0c447898543138601247b98bc71ef214646208751120d01265e48c5106ba012218cc1251eb63dec05e80ad1eca3d8418c8f13074e3d5c4248f73085e18641748814874f3dec0568f6506323c4c2a18f5b063e3d8405e8125001e0e9c7b9842f171a031442b822721ca328a1d3c31f001e2f2412d82e90c3242cc214882b008e459409f8d38863300047b080bd024a003c05c80ad1eca3dc407c800b00960c444248f7309e610bc27c8b3e862300047b880bd024a003c07c800b00963d6c7bd8f5705830c743b5877716f642e441882c121f104967ad8f7b017a02b47b28e01074e0fbc7ab81251e260c7c2a188fb24e23dcc8b282491056147a092c001017a005c0568f651c023d6c05c8f711a26345c07c91bb22063dcc0058f79086a012c37082f50686000c89c8bc516f617dc45a88df21ca14c418883191992193c5c38cc505ca08ec25b850b02490fbe05e83a7002e38047ad8f7b015a3d9418e83ef1e26150c5b4882b0212288c40843ef80023d6c7bd831d017a0e9c00b80b91ee203e48818f7905ea2dec1e0c04b00150e9e7bd8f611c0202b47b284311eb60e9c78981a7863e069a1d3cf7101f202e427984f7012a18246ac41a78a860f04300404984b6066c22e89fb02f60e9c2698048829300049819144817b3dc47a88f5b034e03e41788f13017a3dcc8e483f31ead02f67b881a701f23c4c05e8f5b02923d840228f57083e0c6c1f74149883e3de42868148883f02e420b86f10db20c2c7ad82ef1ea1069e00080bd1eb63dc47a880b9015a3d9427984f9034e3dcc17881ab1ec20044005804b1b2a42ba0d5cae1085e3d5c59583fa834f02e47b8841709e613e47ad8f511b7a3de4179828b15ba05720a4cf5b1ea22b9c7ba40bd9eb63d440568f651ee2380405e8f730472052407c9195220e3c4a0a4c0ad1eca380405e8f73086a3d4411c8f5b1ee2105c35d80b91a26345c27984f905e246540d381ab18321ffc4028803028205247b090c10f1a1f0442f910314e200a40868f790bee12e42a485d70d4d02f60008f511c023d6c7b880bd01f20bc4789841f1b5e3d5a21ec64d0cae31046e186070591107e7ad8f51053b0c6c8cd40bd882e38047ad8f711ea202e40568f6509e613e4178829d1ec2440c2888305086e3d5c20f8f1302a202f41858aaf03621b7220fc3270662107a21bc001045a333a14ec43116162b4c3f8884f1eae089c3e191570539107e07c82230272055c63b8d6508f1105e1a88f51080a3d6a204c4310155101617883f3800236ba1a8cf7b1ea23d5c7ad834b863a0bbe17880dc8463011c6b28b4a817302b47b28f710a5602e411883f30696158c2a78f1305de3dcc2028e01001e091c16683511ec204fc62f8b8c880b0bbc7b980ad1eca3dc41a585631e2608c4295840885df10141a580b907e602b412488490c2e122c3d982ef002e271c92d44059ee20d2c2b18f13015a3d942a780b907e608c42958b9f1c0210147b9840997160f061e08856880b2e7c124886108c90bbe124866105de2622201c00d1cde0bc403481fc87ff2f4456381aa87e73d6c7a882f1000208c43d643f185e603721f7c28b1ef1)))) (q (q (ReplayFast.packedGroup 6 0xda195c0011ef60ef405e80d113a6089c1248f7306563de41f68429074b0e946ab432b9ef601047ad832b1e2614f418f80011e26034405e83bd173e380400b804109b603f41e08b80865703441de80bd13a60f7c1958e3305fa0a4c44b43df800203441de80bd13a609247b983e71ee90ef67b08001017a01040688b9f1c020ef47b9843b23ba436c89543bd81a202f402091bb002639bc28080491ee90ca629e81f0817b00040208643229243dc88d80bd065238045fc80111eca0ef470a8f12877b00047ad8f5101a2105c1ef9156865300047ad8f5106523dcc11c8cce865300047a880bd082e0ca47bc83bd1eca034487b87af2236201c2048f1322ae089c5758f5a881346c402043bd81a201147008041179a0ef42958f1305f2304c28192c910e10ca6000804101a2105c05e81231eb63d9487b911b06520c2c19887ad1e2606c617481b1145d0ca6000864322921bc436c852b254e106427c842925362e6c4c9840682471bc45e6812319062a342b2824d065218fc5cd43e791b63dda17bc5391a8d07c651381de82472fac11092131b4502f67a880d100823d8405e8f7502463de427f82f71eca07c47b983e71e26455c12884091c010f9e17b8f65008214ec5898f5a824700047b08f75024611047b283e71ee637048ee43e7824603441f3841e88833d8409184411eee00047b98f750082136c374876f087639bc7ad8e01001a09cc48c444181a201043788a8d1eb611041268329173613e48c6880523290ca619482d716e20892220c3f30441048e0688041044e455c78981231eca107c5c98f72883f03448ab8f1300821bc433284292245100e8e887e482470104068822702450fce0d986f105a614821f3c2511c0210c400087af0156201c27c926303f50bde02080d1146e20144188b271eb5048e111830b07cd02f67ba8f7b02463ddc000804101a247743218845229202f47b2853905ee273c3828e011ee64a3c76143ef8a024632091c2271eee048c7be43e7a3263d6a1aec0010442088c14f830b030a24246714349a2920bde29c8a8283c7089c1108223053e0c2c23e41238002010406890bf1152048c29585391eca088463c8426824700040688ced19c503460208f7d01a23de428187f3108e3dd438d86a705ea3d6a068c0011eae0104068812306920bdc0f1835d1ee63dd42d4829f03da0c2c3f988451eee008434582a304fe194476186df00ba1ef413e435d8692096c1f341e380023df41a480d1044e233413f925b05d23d5c09182f706ba3d947ad8f7503c63dcc5d390bf0f5a439442c821108063ddc34581770e1619ca17bc0411c020fbc17b8f730fe61e2c3dd83f31eed100e068834924b60ba41728f5a87e700047ba83490246034401086e904fe10a421a848d1eca149c78942f78002010470083ef1efa19147ba8f571a263ddc0f183f31ef2140c38d90f703da16a4953885f05421a9c35082f7232d0fce7ab8041024603441a480170de249345b787d908b2111c22a8f5b1eca270c18586d9173214ac31f82e1170a179c94d43ef9eae089c1198f731efa078e0008f7506920344466827f24b60ba400b83e71ef2078c1e243e7824603441a488cd07cb06cc37887130cc90f160008d7b0e3611bc673434980023d6c7ab8f5106923dcc1178cce86bb0044224835c86930d247a880d11eae010462884c109f23d947ad83c51ef20bcc1f28f130a760c6c47343e59ea23d6c1e28f7905e601047ab834901a2314427c845d0c8a004400d84db07ca089c70d8d8521a6451c2bc830d1006099459643e58022011c0a68e1a878b3d6c7ab834901a2048c22e819b00223d4437887450cca2e64113830b1b090dbe29d836e874f001c1aec42517c615944b943518de21fd433283d106aa2e646b043499ea23d6c7ab84371c01048e000812301a20d440208f571ef63d6c1888f6517fa1fb42f084c11ee611245df8f790a360d242958421091e19047bb8ec30fde3dd21a4c12301a20d440208f571ef63d6c1888f6517fa13e418e88e709c20ba4439925b217245da192c32303d9048e0208f7b1eae034470081231eb60c741888f65064a3dcc19dc23303d90c4600b8af306210c961d980d08623005c3cc8441190d048e7ab8e011ef63d44116812285b314f41919271229a33a2118c499054629ea0d5c00126222d3a068cf5700823d8402980d1062206ac2808f5b06763d941188f7905ea1c5c78982d91ee6207c578884f0a561f0c06e87a322a10b6602987811792096c1c98325060614ac1a990fc84630cec7b280410a02003c02982d91ee610bc11842d9801e01043c08bc904b61bc463883930366199416c842905ae371c5c18f130a560cbc36c433b8002010400780530016012c001920e864b226c1a487fc85bb000488b41ab9ec23d441928f6503563de416e852b067600040208f7909fe3d44029830b1eb60c6c7898139027e454488687bf100644e420183c085bb010427f82f915c23dcc16e889a86770a2c7ad41ab80823d6c178850101ba06ac1858f730de21b642958b8309c210a443891c70cc90c967b0804100a63d6c178850123de464c9078f1306161f0c8b6892e85bb10a416e43198de21ef2188cf571ec203441888f5b001e0104029800b00963dec160c00105810c467a883111ec23dec7ab8f5b063a01047b2853905e2) (q (ReplayFast.packedGroup 6 0x1472205cb9f234a1584858840b0f2328ac31384aa8a43004c0dc43598852089c1f6408f9282122c8dd85c306b22d1c8d28c2d011d0d66245824904420edc5ba833706b214823c7c7a109391e262688c068e07191453546e7809a1b9a0adc19302b5153628c8a9a898343b46db40b1859e02c2091c12309810e5e2f38396868b366c0a84265868a0992094c0fb0251027618385af0a9a0272205c561084e109406c840a81ff03fc87a8c2707c21c0a3c2c4bf02e51e0e18f84f08eff42c43bf45a58b4a0b8a3bfc64902861a5c25540cd8ac203322accf490952395a094ca750b661ec206cc561011a367c06c808f0c2604a2064c5612162469407c80c8860f03ec2d992ae82530c1c2d9812889972f345f585190ab2449c2554173979a2fac2ac829b19b612ac265817301fd167e0c1856b0a4e2a5401a859f03d11dde1198b028eeb12845f8477190ae43043e58b0e86c30d8494384628ed7158c5b281390e4313e48b646ab82820092346c27f0d550b7e34682de880714ec2018721254d1d9e1858527006a24ba336c5390cd91d8e02d9136854b209c152476188ba444a3afd00501f23c9a390c4290e4103c680a83bf1fed02762ac80f080d30c6c178852511fa42cc034809c8bcb2cd42f281b685a3071c16843c7878e3ca23aed1c505851d5611688fe8ea7013c74a473b88ba00445b74733809a3a5a397c04d1d291cae14f81128e5310a46bb416b835a05aa393c63503f51c8e42384688e4313e4310471f9596331a2dcc5b919d1025604a84f28e1714ac2d747019e7e45d4845441f89320a8c20f45938546164a37fc2f1196d1ba602892188dc710d437146e781ae10d411986e594961272057c53b063602ba371c233098d1b5e2958a948d9f03dc89b46cd886a39ca364d1311b65076e1e881da8d8b376c8fe46c3835a04ea360c31d0a8d165e24c85968d7f08bc6be45d79a0a2ecc64341c5845a445421881c489c7175c27146a188ee1a82355c63503f11a9621d84c68d430a14545450f80a2143a34dc54d23111a5e2ad8b5509dd1a4631a90d28d0b0c74145468385461f5a33bc62b222900f665d8473102e0ac402e833100790f56054829b07a90d560228123179a1bbc5f58523002a2c8c33b829a85cf11cc40b82b100ba0d546a6833707720b9c043440b9b3e46940469261011d074e46581d318cd00f605891cb1f2e00bc01e80e701d2102c642840c8cff247c134467b88e60ac402e8bf91f2e0f4c1ed82d506ea09f233bc473102e128495f88cb11a919d618f80dc8ce3191c2c7466f863e1142336cd290fc919ae17c84588cd3150c28e43df87be0eaa32dc2390b290ab61568c1c895b12b41714659896211a41b390f31e2909461288c5908a634cc9098662816f158c05b465591aa0ac402e847305b619c4005464f861611420d1c561234a31d485881430852068a325c8b908b503c6170844b01e119262af92648c8f0c2c06e464390a6116a31ecc570c6b201c161462ba182116a30ec2a30225186e30380a88c2f18c42de461588fe102a308c32d234d1306260844706a1183627c8b648bff14645cd929b1326246c61e45f58de22bbc2b5920a8bc7446c5ff92968baf446c23c45d585e242ca2e5c4bd0e59172686d84688b7708bc32a45b9865a2042000c00118b90e0e00083828b5b000430d45a9800222b22d2c0011b2516860008ce48b3700046d6459780021fba2cac001199d164e0008bae8b1f000446d458d80021e0a2c3c0012295160e00088f88afb00042e5457980022a721f6c00107d915c60008d248adf000439d4177800205da2a3c00116f51516000930a851300041444541800221da298c00115e914960008b7c8a3f00046c641f3800207ca28ec00119c5143e00092288a17000492e45078002313a27fc00121b113c6000886289db000453444eb8002310a26cc0011b51135e0008b768993000451444c780021ba20c2c001030913160008d8e8977000436244b780023502258c0010ee112b60008a18895300045c044a380021daa24ec0010ecd11f600090dc88f3000489c446980024772230c001217d116e000914e8007000400140bb800202ea22cc001146504be000812e88af000444344518002227a226c001221511062b180f91b79107e3dc8956882f03e4881440989f2369a132c58d04c90f9e28c838f0cae101c30191f487c713e400e43df888e14648058beb1746101a1e0c53925ed0ef628c91030fce2a6c30e43ab87560f5a1c3c22d03ad0cb600087768657000453941a988522a020d1c0ab09f2068a09ac719035103c6078842481a308bc0f640bd826a272409c404181a20ef405e832b059a380402083871eca0cb47bc83c106160cc4789853b15250f0600083871eca03441de80bd06560b3470083c1044e09247b9843507bd0cb61c38f6501a20ef405e832b059a380400b804116c60f8c198832d1e260f9c1248e331ee60bf421a889713a2470c27c92bc87cf00041f18f5b061602f41de921124b50f8e000832b070e3d9406883bd017a0b3470083e31ee610d41e0822707bf477432188452292195456d8b8a878303441de80bd119a09bc10f43878002034405e83bd0656005c02084db018e1ebc07e83c10005031e60083310b9e2bbc1c3800b018e4982195cf7b06563d9402080bd077a005c17b4037856a) (ReplayFast.packedGroup 6 0x28e0068ed31df6028c7668ef5063e00043db82dc8147003477d8ed3063e00040478b9f1dea0364051400d801a022405d8f290176003404480bf07aa3d0a05fc0bb001a022405f8f25063a02ec00680891e8a1e1479d8f3f02ae1cdc2cd8f40817f02ec000800d01121e1479d89d3074a0eac113842907da3d0205dc00d07aa000400b80bb20360b741618fef0f2a274c1d282cd044e10a46588e4c8177003400081570f0a02ec1918583203a405c80c879f202502ee3c28157000202347e790192026274c1ac83a4811b0c7c0ab8001002e1144046836d017e0102053c20b12621be4181400d817600340648f3e801b02ec006812f014e03247a1412f835e0a8c13780bb0f6604bc0c2426f817606bc000800d1282427c80e8f450fd61ecc85240bb835e0034137901701761ae2137c001035e024c18d834504dd06be000800d011e06bc2aa8f24835f0034000808f1f9e029c7f58fef063e06bc0d1c0dd02e7004c14a8b8e801b05cc006806d0f5e16c2006c1a3001a4274000861d05c6089c38e85411d4d05ce0d1800d06ba0dfc7fb817320290dfe00085c305ba00321aed09d0126406a0edc28b1e81058e7a081631e75068e00681a3202e404c80e82a30b5240520d1c00d0002068c18e80010f66422c79f80f9058607b41198e49001e002c276805f0081068e19181a305c60b0c226877d06ce2f84888829f256a150475141a38176405a0a1cdf703ea39b2006c00d02863f647f78fe902e70efc2d84143800211b4822800108da406c16182e309da3544020804d0a423a9a046c28b21450036036800d011a3fac7928fe71f9e3fb43d08ff0811b1aec0008b9f014614ac0468f3f1e8a130c25d40a38f22109a046c001011a010429080a3202e404c80c901d0dc212ea006c00d1fd63c947e78ff10e6e0c7c22d82350cde147406e88e312060db429582e90d8e010436f80fb03b61aca006c001173e003429581431e7e3cb47a28f3b1bee10ec1ae8227098e3cf20a1c08d00821484051928d0071028e18f82e300721f34026811d02823782046c0510d2e1d947fb400d884e28ac85881430d3500060068785011a000400683d51df23b2c7788ecd045e0b0c3be8ce901123ae2000c08d001a00041ea8ef88003023400683ab1dee3bc477a808d001a022475c8efb06ba089c0008ed2811b05cc00681a3001a1e140518173001a3ec47da80bb0c3a3c64119808d1c1905ce051800d07aa05cc3c2908f045e187484e4173801a1e14051800d01120eac0b98f290f663cfa0b9c0bb202e422c03e909a812f025c02040a3814605cc00681a387aa3ee20b9c6bb0146003404481731f620eac7db8fbb1f263c6418f879f1f69028e051800d07aa05cc00683d520360eac850908f0c7a2fe472640a38d7600340b980a301f600340d18fcf1fce0dfc7928561011a440c70c863d1fd9068e07d800d118a1014066d28d095902960268ea881471694020406b9fe2161c7f6400d83463b4c00681a300d6001c0668f28801b068c80b81a300d6170c80d800d01763f3a006c06b0346170c80d901d06ba089c171832d05c61e4c946800d1c421aac05280a30309068e0d18fb5034601ac003856f019a3cfa2b7c1a300d6170c1bf909c8347068c76581a300d6001c2b780cd1d710d3e179871b069d15be0d1806b0b860dfc77c41a380d6068c2b78007019a3c622b7c5c31f720c7c00387991f75068e03585c3000e068c2b780cd02a9068e3e284051fb2068c79247c580d6170c202837f1fdd1ede00387988f670c742b747ad85e21b061b6852d85ca439411a450f8a5a198227fc4ed058506e61b6861080d7136c03581b901f603e402084ff23f23f3c80b8ed31f26143c05d90130d73029c80d44ff89fe3c6475c92211e5913fe27f8ecd1d9615e618d82ee89ff13fc7da80931f1513fe02884a308f242e487284ff0a170db46c844ff9fe21ae484f44af80be1b02137cea30447013401c41af858600e43be804d0d723a02097c48f234a3ca205dc3230add024e18d856e80d7136c04980bb1f2639d47658fbb009a01ac07c91e11e3206541b681af025d01ae2d8800b1f72017c020836d0af23c648d292610c9e01aa05dc1b901f6010420280ba837309cc00540bb9da6025e27f82c28127136c63f80f9012647e42028f18812731fc0dc804101263e7c1df8fb28127024c21284272162123c14d87b100a202ec196829f100a08842418227172a373440e4093801214ac3d8850b0f5a0c2c2478223044a108c5ca826f012e024c26784ae8f633b741df8ef28f5f4a2c79647019fd6405c3808fb48f5b142c69180ba8f57110c3e44791a1621e423b9c36725690f5e0ee8c35079e1dca1eac55f097e0f5c6bc90b107aa109a3d1c31d0eff07b465680dc8d83010435ec36d0899000618f80008a4b004c14a84d7863a270a1a2c013052a270a09bc20b25ba0832044c08d01f2158485891a50112367c14d8613068a04da265c6c119d60ba435e434789ae089c10582e90a490a961bc83470549076e38c84f70b461c420abc4cb07550366295851c814f12fc2af877f084d02268d28c7501f215840468d9f01b2029c04481db02ad1a5e18f850a88db16c407d855f216210945cf869707560b2c23646978abe42c4212922b0abe47b4255814325b61a5a3d0c31f0f3f1cdc2cd47998e16))) (q (ReplayFast.packedGroup 6 0x40ec6d081eb030a3a720a1c05f0d9d03c65fc80f102c63fdc02981f51d0a00046b991c510f636ca078c16324ae03c2094c289195a151a078c129208e0db4000927901e104a60b1815900020a946d0816703ea04a414e8143246a3a047f8850106da21d20a1c2a50252058c0008da103ea050c74082bb9fd209462808048828700040ac8b9f1f7249dc7dd836d09623ed2094c163054a059c0008da102b20aec09481f7000236840fa8f251d02149c214835d057e3fa2094c01b246a050c128812885770aec2028fee85770564000840504a649247f8836d0ae10a967ec904706da410481f8251207a193c2c7429d9e4a2e7c78c42979fb22e7c7cf40f1889a411428f84510ae23cb4185873501e1058e5fc8001207600040b1901084df0b5c0edc2af14790616000907f04a21dbc83e41638002368417181f5235a3a72078c56b0db902a611784c6814f20cc506408786da393a041d0451fb240f47fb8fab1f3d01b67d58e12801b017454a882106ae021c19a400180da0004041855f244a48ac2e185b1084a468c905859d001a029c32483df14562e7c07887af05ba058a053c59d014d003600080830abe1094912922b241634542ce86df0b620024054800d0fa212fc576847301e21ebc0c283bf212a3fa4564850d165d06167ec8f9f053a38ba0b1cfe9077e3f62053c00d0fa2029a054c6f50a2e13bc2ee86b705fe3cac1e7838d0e9e09f436e82b106650036054800d0e0d04a679d876f1e7903fe2a2804081b30c8c0f8409d85f20e0a041c0832036027400082a500ba020c06c83b3025206147e78f290002005c8d183b31d0a404c71080410466013c2dc40d980020274152833901063f3c06c80ff168e054407790171e52388480e832304dd03fe041809d00020a947e780d902c63ca206cc00101e230aa04ec0832036027404180ff01b23e4c0b2d0151d0a06ac71040d98002017409490171e523fdc191808f01b2407207fc09d010603fc7c98f291c420c8c1c34163864638847fb9141202503fe000805d025203c4866409d8106000404e8f210562205c1bf81af18de03fc19b82c30762201c14b409d810600040b18083000202747e780ff06fd0276000809d01063f3c40b830b02ca3fdc80b90151c4207c41df870a82cb0174158881718de40048178337093e0f3c1d88c2114ce09f204ec083000202740b1c1af1f9d0276000805d0252020c86680fb2402444c229837f1faa0efc7e64083813a020c107833902c605947a1418580ba1484009829504120614106416582ca2d1c4a0815112820ecc18d8345067e425c75390451c9a050423b8ab282cb0c6c84781ed05ba08cc0078e4c82c7020c04e8f4306360bbc7dc4083813a000404182a51fdd020e041809d1fdd020e000809d00ba0ac42398817035e31bc113830b066e0ec4610827d04fe020c8d1804105861144403836d03f23f2a04ec16301fe059415d820f06720d644a08b4702a20c7417180dd089a2134174821303b60cfc04e8379074639b423b8f3c87472acc08183fc86b30aec0b28163063a03742268f4519c20db404e80408577059400082bb054a3c9215dc16500020b0c15d830b102e3c9215dc833100e0594000816301fe29dc1b382bb1e4a0a5e02e82b108e6205c637827d044e0cdc13f8297184207e45338f17093e3c6a15dc16500023c940d7c05d0562205c6378087066d05960b180ff035e059418f800100ba113416181ed06ce1f3c3be822717c20a7c13e82bb06b201041b68e4f027a3eea1acc00101f6468c2d780190a56324460a42bb9a66114c2508cae835f00040b181af054a0ce407780ff063e03741748213067e094c9288bde8427004c92041af863e114406e82c306ba201c1b3800100ba0ac4239881718de09f4113833704fe021c6108083234601041b681f91f75058e000837f06b206bc15d831d00020174161877d02c604a400b91a301ba0ba444b925b026e0a5411381ef07a2332c10943799e620db47884163863a0b0c3be90b5053e07b4113800100ba114406e836705d209f41058293000e003c96285af1bea14ac32586df0d66058a0d7c3590576059618e8001013e0b7422682c3046a037400383790f9e000c47488930b5e14ac0b281ae85770d6418e800106fe0ce416180dd0efa2794077870105e23eec7d98fb10e6e0aea0b2c6cb03be047c3a0816517a50d66000837f06b23c921bfc2a505cd0d761788f8a86b30c7c000835d054a0d621aec31f00020b9c1acc3391fd63fa44f280ef04a63f9c15dc68b17f50a9602e82b108e6205c5cf8c6f066e0ec41dc92b506c904a60008449226e2ff428a851109d20f2a07fc001168e1dd409480fe81b30364576426f8e6e050455c40ff87be00045a3877501fe2faa129cfeb0e6e3fc2077d28101de109a0d7c31b089a192c0f682e301ba116c3ad87cd2172047c85a83a305760a920c2c0b118e5055e13f848c825f094c88240c9863613c204ec0fb013a000205fc2270852131a05dc50d0091028e62a9014811f405474290130ede3e4a046c04f0071022639b8d2e801b0f443a74001801a000477c83d5001a000477c855f0f6216ba000c00d1da60004044808d1d71000600680a31d7215540068ef1001a3b4c0518eb9011e3b3418e8efb01f2000422d90b9189637bc00784af0015023e000808f0815) (q (ReplayFast.packedGroup 6 0x468c24288c51c1a15dc78c854303e100b67da8031005a014c7d741678a720a7c2f6402d805a3eba03dc04d155100b601685150fd21454018807b1d9616b40b3845b1f62107c7c541678b5a0b8c8a48f191f6244541368e0c817b163401c407b9d9609cc382402d9f5e3e4c018802d02ce010429d8b9323be02f429d8fb11f6e1bc403d8f8b0636037e11b882b10e606c4859407b8562036c485824f17361fdc03d40bd8a76043c02e859b1f720ac40b5848f15223eec7d881cd01be30ec19b402d864e09d478c805d001600c47dd8fb31f161f9426282350586452488f91530efa00b4020927706da228c2b88715017a3eda016c05d0822071c19881bd0196123c88784cd222a154c706802d15290cc614f8277216a0fac18585a321f6208213ac09f041e09d2193c0311e320c9c7dd823511d23ee4236831d1f150c9e02e881708e6002c1858fbb064e13c40204327856201740e387b511aa123c01784d31a6d00c60188fb484f3123c0d68a90806300c47c942738a723ee2018cf9f04e600c2137c32704dd09ce7d7840304e509d678c8ecb22c63e2a139cfaf1f66219c9338fbb11463edc1b685e3174d03067d88f8b0dc6383205ec7090bc500c67d78031017a14543f44031817a09cc7cf8faf00ba44dc29d8031180649dc13a82791c1a3e2c7d88233018109e632a8817035a460213acc030b46093c70682751f1500c629d805d226e123c70680311f6206d63158b8a8063017489b8e0d0a7609d47c582b12286036c4858817019e0f6c185879700622a4c0da8fb684eb14ec18d8b6908b5093e02e82b112160dc41cc818e817b3e7c05e8272828b017c89b40bd8ade3c647d78515082204c405e805f008249dc2df81451f760db46028275177a3e2c1518eca828b09e42e740bda21244dc28a83c124ee44cc29583d5226e0cc42e79157073a155c05e824f02890f0689b83c107a916be026841f09450f562d783d508b6107c76545af9c1a16bc7318e7100e639da2d7c2231d950f0689b83310b9e0f042958c250272072c59d8b148adf3c6402e913722863ebc2b785af00823eec2d8c3791ce916be208843f0b4644cc295888303d115be2478fbb1cea0de402081bb837a06ec0e78d2b0c6216dc0db45578662173c8ab92c70cfe02f20a6c14d0aae2a521eac56f00710a3602684ac84e70f54139416b9806467c146816906ce010402f816a8a2b1264765416b980605ac8cf43d59f5e3e7c208810f0ae614ec7dc831f07aa1454765833900ba166c93b85bf17d9166e08783391f7214ec7dd80df863e104408785730e6e02245f9836701bd145608783d507a23b2a1eac49903823eea1e8d143035d0f062cd85151d9509ce7cf83d51f5e499c1398159001600541e08fcb06da0f421e0c3c10b53013c73a45a58b560db495043d580823c642d28fb90b52450c7658fbb07aa3e2a2d4c4110072166c00685af036e18942d445af8c0616dc2d4c62f0ad9169678c805f0822231400580390aee166e765858d809a39d22bbc05f056210fc3da81c701961fdc5f4456f9d92013473840898a8602222b0c42f0a4d157e218852788b6430420c883b260d0f5693a85d307a900ce2b1833122ae00cc29345558bca13d2019c0330271149e2b186a88a433b248668e708a2b126440944e98862374a273c43106b1134e0e385cf0196020474185a3226a384436491148987134c2bb81ba81d7115407540d98a86036225fc56309ed12be2889143087e139c0f444ad81ae20d4251443f81ee17940e3805b087e06dc2038631221e0b421bcc36d06f107c618f81f089431bec64e446d8a72077a229c31b1b1614ec3b8440ba53233fa1f6c50312fd0f7e008845d03361cec32f86f71c350f5624c868287a33d4c2c68e7a8797126468d43bf8e0e33c43138b3c875721ec2eb43a3809e11e21bcc5ab0b190dd62d1858c86cb1264028834286bb10bc1acc501260d0d5e69581ba866b013c19a433f885e4c1a039c499054601ca19ac233086a25ec69d92ed116a19f4739432988520e9a0cfc01500ae12040cf42bf8de628aa099c2b1102e06bc099816285570c7c194429787d6071c6eb8296854b0014377429d86e2376214bc5b70bbe061a0f5c4730562017451e8f9707b60b5416d827d11aa071c1ba416386ca0882078c37104f9023e1b3852c80d30004034901102c6023c00780f1236a0102047c00100d24044047816380a62fe47fb408f80d203c402081eb0002404402f800b00223fdc280808f0556404a047c0690c8a023a041cff9007f000401f406997f201a4078804102c6003c00080831b4203dc144c2dd1e59058e03481f701e2010404180011b420a5a041c00f236901a65fc816301e201040348083030b495c7cf408381e201040b1806924ae03c4020816300d2017c0419045030a40f457684530a5615ac796831b25fe23d41138d772085061611791c925fe3cb4185852701ee24bc01a800a81070bc40b19047041e1aec18e8cc7010620ac4188aed11c6447c29586cb09ca1c3c2264069800240ec7d78da100be07ac0058e9d069642140c2907d15da114c2b58f39063601a497f850d044e35dc8414185800208bc8e492ff0ece3ce20b1c16301e2010400081851fb23e2c1ae8da103d6483c7408807218e3fa20c2c40524ae0a5a0b1c0f1008200047f28faf0002) (ReplayFast.packedGroup 6 0x61432a81ad023e0ac40348225061638840648f28830b00bc02e800b023e061491282b100d2242c1278bd90b6e00642ed85d914c907a6937800c830b0ac46378225035e05be19b837302dd047e01782b1044a0c2c0348221044e06148b1811f026607a413c8297a04649bc7de4279873200320f4c04103d2405c93781eb1f9107a6006926f1ae607a480e4133805e01a48a18132823f01741b88296805f00bc120926f202100be017824124de405a017c00d023e010402e82b107f616ac13c80db087e32ec8e5881708e600bc185926f20063ca41bf8e20887f16ac0f4427980820fec2d5916303d30174158847324de089c32c901a823f00340f48817061649bc8018f290a761fa416187cf04f2047a0f4c05d05621ed40e3910f0196133425286270c0a182c13980e703d10fee937901c87ab01a47108ff71e52140486f901307aa10a461b83fb0a56213c93287c320320be491843d5889e01a47108425084614ac32084e110e21eec91882e905f212f480c43d1a03614f479443c1a5c23fda1cec50b0fc644821ccd2ff20210e0e2028ff686ff14ec7474375846a43941b68a7715aa15c21b2c50f0cc50d5e8768c6086ab32ec8b88225256e3e5c16d80ce866310bc2188e4480eb1894317856d00e90ca694290b4864f18a40ec42eb81f212fa162c50116310a462819150849b0044547416f85622f6460a8291039a31bc16b400d805a05bc00641f3805a05be0008fa4801b09040348f9302de00347d78fbb00823b2c082c05106da16ac27692ab08f221ec41887e1020a33fa0b7cf93001a49dc7d7816f252a3e7a0f5c36d102e0c2c55e8a770a5620c4212884d085244ac7cf416f801a090402092771f7605bc0f5867b2286098c1b68e0d1f163ec41198fb30e0612c41d38fb883d73eec00685b1008105be1b68a9702dd04ce02e867b179a0d5409941e3a2422414452416f979a14ac7db873902463ee2082c16f020a0782006c00d00d209020c2c47303d6093413740a186360cea049cb1f25362e6c396400d848200340c28fae801b3e4c7d7800d048202847068f8b1d96078c73a80152366024a0f1c2a3009a07cc29884ad063a3c642478aef1f7102867dd8e0d1d96078c78c814105563ee41628015118a1bbc7d983a71f62163c214803908d20b8c185878b0f9a028408c42c59d9639d402680d709461e34013842908460e9c16241e39d9603dc4628e75009a035c2d088e9058a2bbc7dc873703c50b16247829b0afa06b4139829d8c0a16da139c05f053a06420f1c4a30f72108c5f584291f62078c372400d9f263ebc13982411f7638347c5800d0b3e3c640a0831b03ae45a41198fb702463ec2006cf8b00be05647dc8737063a0aac4338f19118a071c00682c50a56159c2d185b70bbe2eec39c42c587d600341b3852b1b6909ce12082b104421dd47d9822704e600548a181830dde3ec41bf82758652131a139c2b1044a0c2c7068221257e23540d681c71e3203260a080c8848300b47d24237881a36e458f92250e8d07c62ef85b683630d5c0de414d8e360e0a074c5990da5032608c87cd05c500b60168fb48103017c04081c701d20302018c36d0a8a469a016cf93005a00c406480fb03e23b2a064c02d006205347dd802d01f203ec0208f1901923e2a0a6c0fb1f76022602084df09e100c60a68031011207d40d88eca83e338240204089829a02220d8c4e91c1903a63da81c70aaa181446a80e9094905367c9814d006200b40d88fbb1a6234b47c58f190636147c22d855f0a4e03740f6836906d642e421782eb216a0a8412041c18a86481a0a6c1c1013e00c41fa802d036207c411b82730ac62d9425f8b4b0bb22d540a685bc84e73edc3428fb8846f14847c780bb1f1907c67db81491c1907060168031038243340f88b65088213e41719307109a10bc1fe8e7708ee3f020f8c1b10382006c34c845b0a4e42e44718fbb1f163ee401dc737063a33ac06e90b50d8e0a8401d41c18abe38320d8c09f1f660b8c426855f1c1a2c5c8668c4d1ce9058e20680eb899e3a4a022c2b1115603e489b91430182440c4658224807b011401e40e3802a03ec00e851101c613dc2da91b708fe2a7a071c55b01d6208a060c2b102c502060e38183152223542668081094a16d459a407f81f60f448d191430aed00c601680311f3e3e4c7dd807f1d9603040208dc506ca20c421481e107ce31a2060c0fb0181024e0498f1881833ecc0448015151e00747db84f9046a1c6c17a8c1a80ff00b403f805d01823c647dd8f9300820db422b8fb70a32038c28f8f8a81c70ac401e91710d69030607c8b65097e44dc1628d5880ff00b420881b11e323ecc2428e0d01f63e4c03f8f8b01820c6c1458fb7060e1f9c881835108aa038a03fcf93056211cc40b9171044e0c2c1458fb70a32440c35a852b1f6210d403f41b1890a03ec2578b64806300b40188f9f1f263eec7dc851503823c6407c8089017b005463f4089817a3b2a018c02d00623e7c7c98fbb1f7206c4020836d011243e478c883101f2450c2d4832c83633e4c7dc831d1f66083c0168411090a03040d886691e3106c624280fb228610fc00684af0b6a16cc2a882e108aa130c203416b86da0222018cf93005a3e7c7dd8fb91f1600c4020836d0112115c78c8fb701f2450c3f383751ce900c6016841101f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac22cdc2e92499113e18d853b0ee2113c08441bd91d60a7c8a48cdf037916668ed820308c9163631385910b7a19322bec017151d04ce09981b68aef158c6de411f8466047a2b8c5c907ed15be3df91008acf017c921455785c6213422d90c1086219dc1ea83f90d4611dc75145558ac61b722a9c2c3022620cc14f877305c9153e38784e483330c6c0cc42cf851e0824167827c8a6f1ba4020449f8c4e180c30d4349a02a406c7fb8e211da6127c1718349200514c60348e20814301a4796903d014238ba291c2dd1bed148614c82088a2b0c6c1a244cba036406479490130eee3882251c4a32172132a287ceef06223be227bc737191d13a60278ae289bf08b472244d3a51a3b4a266c6430ca505b69128d7902d913160c180408987404c3c3901687bb096c22e83dc897f116c11a911b21823852084c81110620422258c2350c3a217c11383c584160824174827f0789128631b84a08183017406044af81ee155211bc015046d12b60008522894f005c253448580021bb203fc0f700fd120e31b84c2833f18c40cf439f873e025a019c033012d0116022809688fb00046d0402f805e025a0f3c0f90ed5018e0f38062851b079c8ff40d7913a21ec8fe40b589f2024a012c52b061612743c5847d0a6e035c01284130052009c108813f0d8602d2012c30b009a12743c580d7051a15f410881ad16220092227d11f1c29109628c8092880b003478e43fb8abe37ba1d5d1530e2107765418e50819b18240ee4097819a025c01643898a86225466c426da1ca2e9a04bc26d1da649ac04b826d080a3b3a182c53b0a723d0a136c40504da033418288b100a24a341c4804084db10148088097080a033418284111fee405c49387050b5a1fa429c90131e5209b480d4097812e1014769414580060eaa04bc097080a0c14066814507f50c162028ed3060a10140668e2108221cc41719149222a3fda1aac42916dd0c1618280cd080a0d5421280fb220614ac3829016884b10141aa83fb01990eae42d83aa87f71044808873100721fa494684251e510c162028e21203203342088731202e04c46e982c3086a201c18283fa887f1bc43588b9b2589109600a91b2873b126484d435580820d541ce8ed287f710a480982f921a6089c011866516762ab21eac49922290eb62af8527085e37c21cec39d00821eb477d439d89fe010211cc4350472131a1c1ce4f0862411a1aace0901990b9e2858040855b1f0488f86c4819b0e64066824f880a400a0f4c5ab06da0e720a2c0fb0289074e3d680408363153c23241af8c6a2f5a0cbc5a3032d0696399832c82fb32246d3416f863e06c2066c4051da61014000901124ae0334202816f164a3fda0b7c0cd080a3fdc202928d088e2f345f5852b0c16336c0be8406819b10140009011080a0334034840502de3884162901282df101480b80691c42404c11c87f31fee211400a9015184610a45f28424823f10ec3c9884d005201942fe4089809a0222064c015151d02de2f084828113035c372403d9c46014c70e4033805e01141278033007a3a1407c8f2901f6002465d82b108e6472c4ec822701aa388435580878f260b8a01ec02d00c20114017803301f203ec1278cbb007a11cc0f48089202900f60228061197611cc01e81e8806700cc1278087005d00ce030824f202a00cc02e800b005a0064044c2b108e6316480b8ff7044e1a848094033a286093c80a8e85049e0224016802f008a00cc14280b7009644dc6cb80c9060a406471082f9034a050436d8ab0819300b41278045005e146406482b106aa3884809848f075902de0168d95100a44a46be4089805e01147948033816e00cc8d140879d0a000480190cd22863884040c55f1fed01fe0e38186808b00bc0228001048211a487982f9225207ea022c045214200bc000905b2032136c851845b11c6426c0e08f4123ce00bc000808101110116017804500fe03e4173407f805e000440b82e70caa02040e9404587aa011401782b100ba205c239822700fe03e45a083af055901fe40b830b05623164017800100fe010404390030abe3882043c001010e13c482f40878abe021c228407f80ba002c1588c6f102e0004040816f023d01161ea81af070600bc00082e700fe01120d7c3d5035e49bc7fb41af88e60ac401780010a3201fc02283e7035e2d0432e8015079e1ac44c98c4687ab07cc01743d18b9217f21e0c00d1f310e660068fb486ff1b2c471845a864f089c8ab42ad8d1a09f2017c02f202200bc9378fae844300347de402f844200bc0298ff700a649bc14ec00d1f450a5e7c88ffe84430884017800917f22e4415884730cf63e5c16d82d511aa060413e4279801a3f22110c02f00a608847fb8221005e014c127926f1f39093e937802c84430884801926f048108860178221049e407413c916308063ca213ccdb12035093e110824f0f5a0902127c3fb04810886120802f24de100c8f941eb861617520f4c05d0562472c69b92bf064e2a420d8c53d0a3904ce31881b0823f04cc0e3811e839f443c14e41858c0a073a099c22516820ee408fc05b185e032c69b8220819332ec1568a8d17360b5a017c02f023e032409981e9052e07a402081851f9207ac7cc41e9856208941858221044e00341cc8185a4de0f541e883c08193032480b80c924de3ed2064c1e9005e) (q (ReplayFast.packedGroup 6 0xa241458153055a02b403d850e855b005c0a9825b01d60a241458211062202b47a1818300820de4852415384b603ac144828b02a60ab403d8ef0855b084479d801703060a1e04680408423005c227415384b603ac144828b02a601ec00b8ef50dc600e416e8def009614dc3678eb882a701741888017004a1a64554845b05ba1dfc02790b910a60c541868041030633f479f8cf90dc60a1c291822704222e8412b893109b218cc16b848f02a50a8e00b90a505ba0de42628f4285170a2c83e9081054616bc77742a3802e009484382a303060104027836d058218442cd90848547421c8408017004a31c41ee8f391c860c6c06c89c3210a0f940ff924c8517005c840828b1dde00e416e804f1eb10a2e2a082a30b710a2600b80251d3a0c4475380ad1d463a7c2cb82e3174e399c88f82dd1cda060c0208ea90b5609d61b6840a815b009439d8017004a31c45b786f108aa49342d482fd081e2e1431f852b1732370c185874b015a270a12bc25718d903ae12d8017004a2a3c623851901f610342678e9309120cf42f388570d6e4394174804103c203ac754425ba006005c012828904ea2e8412d4275802e00941448c711d0a09d410790111c4222c4269804f0082060c794814f0a760504145901b0ae60ce41918ab48517005c2d842899d0a09d400b828920222b8c025804f226e12fc8f942899d0a09d400b9011202638841b786e71da6036c8f98335202d096e12d8bc90336314422e86ad0f12199a13ac017004a2a3c623851901f205ec20684cf1d261224326862f0bce15d494d9003004a005c6238519081a133c749842908de0cf44288845116e130a038c059002601c2094c503055902ee027878f224901c6109848716cd0096012807101ae4062038c0bb004a01c4094808580a602120dfc1730b7d04a6286901120fe0bd42df908680e302ec0128071052a40447fb90150a06225c17485bf2039035e0b980a7a1d2154a038c45708b60d9c85c92b500e21c72012c0bb004a029c8418ea5208614040249094814f02ec01280a7037e1434144805304ea0bd414583a30082017c094847720ae01a472385f91e7a002c06b804d00ce3bcc086859f0f8249ec84b40d785ea035a145c0bb004a06fc286827505ea173a144d07f00923a7213ac0250c1506fe7fb903b208e0fb481f40a781760094053861b0c1504a617a80530a1a0ff44f5884f0b461f0c419873c814f3fdc81d8e950a060bd41d1828b207d00960128ea507c64062012c025025209d405d8289002e0d14027850305ea08d4161861f197e0b7422b815d10be029c2f7857f037e1a9a1a2c017068e140c17a83a308f2184425184e30f7e446c42f915118261a9c2c085ef037f06fc43f854a8513005c01c804f009a0104777818305ba3ce213ac2f501760d12094c0250176005c8018e852022405403485310bba404c11980390096013c005804101ee405c13a84ca804b02ec00b828905ea129c1c5907f0a061c5c1d18f3d008249cc0c1805f226e3bcc723804d02521684012911b18250e2e17a84b10a060e8c145c3ed0a060bd411a861f197e0a2c22b87bf10be14d418a810d0d4e0e2c41b81be8963005c571804f009a010477781830b063ce2253c01705120bd41a2ce9d0a06173a144ce8520222b8c269804f0082060c25f8f28817702ec258828900b2004c26d83450636479c005428981760164009800b017612c42538013000203e416e82890c363cca05dc0bb212a02ec2fe90431d4a000482d82e30c0a15c42a08e4b0ade3bda2fec0bb1d4a12c41f1c01705c60b742a085451e82131477b41e7a08a2d9479640eb809e25ec1d1885b09f2103420780eb067902ee25880bb0082079c17a828b05860c6c18e87c3106617f491981e1208d079e05d80410962005c17a800105160b0c16e831d106617f40f0804f12f6417a05dc4b107c6000405d903f0c36415a05dc4b107c60bd414582c306160c6c18e87c30bfa02ec79681e720890f8e00b803907c63a840268ef303060b7479e43e385ea005c07d803905160b7418e85fd009a0f8c7a281831df50f8e00b83e30b7d17f62e78e6d0c1a3a9a258c00109620a542fe90031fee4064171884d0292207c7108781202517f625884a7852a1c7425382270bf912c63059019202a0b8c07f8017203a405c25891a31da503fe07f8e848c6b14dc196461b85ea1434234828b02ba4c1c0a487bb085e0996132810a8c2b03e4632451181f6010224fc05522f50866184801d093e144410c460b9d0a3fdc80c80bb2029148600985208c13089c01045298a5201021b1c017112e496c09b83630d5d181616191c5008117f639592b48bdb18dc22a8e1a8bcb277461845e3839203ca2efc1cd0195177625680170e9a321462443a786c62e4496b83a72599175e499893b081d174e25781c721da02522e7cea10b7e3aa22b7c00f2345127e24f8d6c874715bc1d14529811a3a5210cc2190c2a0b82074d0ed01d214a22e1cedb1dce2c646f6412f85ae0a6409745bf8e36306c11a45b98932231a219c5ab0bc50a8612d83e50f010a1e3458215098e008432882a108660a1c375452d85d214b21aec35d1d3d16d62148786832f163423540d78c220d9c0038005093a1eec06b8503032d0fb639183ec8b67111c5b745b18de22dbc21485a91796470a2d4c3970fb6) (ReplayFast.packedGroup 6 0x1d4c8e280a187de3a7202ac0012022495c7fb402180aa0084003800501ae0c7403d803b00d2009410781ed01ba089c17482070d5e1b7c08b8a630c95015603d80d700aa0282010c07b01ae015401040d780f600ec00085312022404c1628ff680f700ec1d98017000a00ec0008069004a083c03d82950e3a029c11391b309ae14c480882d91e5101ee00b8021800a1e8c01d8005000214c4808901304660b6479482e3007203fc0c184d2800b008406b800480ab00ec012851500b2004c034820f014e46cc3d7800a800b0464010803b00020094084807b000a01542fa8125040608141f981b304fa067418c40558076009403480a10ad60152050c2e3007601a400080a100720fbc83e8e9d023e390a03dc03b00020464010810900f600ec00080250bea493410881ff13860c6c09d8f2c80f70464010803b000201ec084d0971d4e4214128904480f700ec0008069004a083c03d82dd05d203741858109014204ee7368f3904a23cf208cc02101ae00ec010800102323a9c84282e30546150477c4119807600941d98069002e083c03d82e905fa175c0b681190276012c58385368233005c0e8818d068e046429b418d9cda088c75c4119802e00ec18d81410bd642cc4e184f9105609c4207912722ca3a4c08c81ad031505b600b82fd0bae0bec000805d0eea036c0b6917d046203f4084832f031a0b3c16b42318c66017411888cd04fa4afc0c080ca84630a3c13882d7039a062a0e8c03b00d2148a010c03b0002009429890152022406c0108ff70a02012458c8e85026e404a010c0250076405c298901500d2005c2d9901304660cec234802106161e2c3dd827f0212123479441898f561d3435690f481034894040413b95de15ac084920b06161bcc2a38a2b05d20d8a084caef0ad6482c36e8b3b164204ea06cc36d03c5029e009829500b2084c38e82fd18e60b6c65340818c7e08da02ac2bf23d900ee01d818900aa400c292905c80ab00ec10982e9014e00ec012871d044e015414a87810312077c1e7801318e2406c80e90171c4203647948081202214e41188ed3069207448a1863315fa20648f940819c42042407c8080831300ec0128055026f077c37883d30312084c09b92b483130edc5b841378b0a0c6202ac03b00aa035c8014055831200ec80a9013202e1a2c02a8ff7085e09ac7698255202600ec30a80731e523884901812f96021b3202ad013202e004c01285970dc63b4c7108055056604ba03dc20d00f604da12ac359202104be0098257053204bc17e889684230f9410441df802631c414c8521041a0954714405581ce015416f90e28313035c01d41098e3a004c623851901760e5c8b0840c81772a3c6238519061203ec23f8197081901ce00986152346039c9008361031100ee01d8073206202ec0848161a0a6140474b81538092415a084d0312006417c0128e9720ae11dc02482e308c2416427c884d10b20fe421488a720ba0c74278851d008214ac47940bb817600ec82a8e9700e640c482b847700920b8c1e885010a8238dc8298ee3001e0b7461580f91e6502ee01d9002812b11dc05d403b812a054c039802515c6058401d8041009e3aa41b684f10586147c226830b106639b475382e50de20ba436c8acf097a158c685403b804a054c571809502c2056402582c30efa20cc01d800f1742095c3c082a119560b74149927d1e860b5c0e4837301e500ee039815315c602540b0815903be013408480fb00760fea084c1091c8e139c83f41098ae201242808e428077116c47182c30efa009434c81f7041e03ec12c85270abe04241c1803b1c91077e171884d229232f46608de1086233342ab8a83222a4c1c25985cd0f3a17dc282862282c30584020804f197a33047548e9f1d460db42178d690b5a29f4248849506ba147c22693070b9a14142a4416180960b8c0b0800f037a03ec00541bd85c621340de81df211246bc83f41df80923134280907c837b0d7474e4161909a0cc41fc816108ee422408f8e4682c33a8474f8ea30dc63782084d0971d4e15c4726409580e6054c820904700721d4c39780411dba025481d8109208a0c7429c816f08da0ca40de8f2c821301cc0a9904100721d4c020872f1dba058401282a100e6054c82080390ea601043978edd02c2025481d80251c5e042479681830b3218dc313821109410426012853b08a60c6c93884290f9a35dc25081090406476a0b0d03d207e1b8c717800f05ba060c796409580e600e43978edd0ea601040a9904720820094107825b012a0964822409581f630ac7178025063a036479681c70ba612bc04a85a30a56077c0b088e50e320eaa12cc0fb18560c1c378843f0aee0d5c289827308ca07345908259105d096e07d8c2b1c5e410481e86e3207d084625282d082a701cc7fb8e85202a00e4269804f0082054c128901082a7405474280fb185615c471040ad92f62d7454488bd193101ee37a86ae80e701ec82b807b002e3a8480a815320fe0c4410890971e7a02b4849908900e601041bc909880e7050c0c18e4700e63bca0a9c017004a2a3c0a980fb10b646e40204163872e1ada0a9c017004a311c28c8163067901ee12d807b1d2e054c1118ee282a7005c17182dd0a8a131479940eb802e2a3c6238519121a03e40bd840d18a20b242d4864d0de215d203dc25b01d6))) (q (ReplayFast.packedGroup 6 0x5640fd81fd01ba0b94113827f06160d9c69a827d01e6072c0e482b707c20b4c17f801f2306446200fc05309b6198433186df0b3a00d422f801f02720b8477b84bd0ad90566178839880f30bac09e830b0aaa234c13e4075802e0f1201bc1591da63bec1b6803708ae3bda01bced3006e0e6426490e51b2100de0028ecd000200dc00391bb00ea01e428c8c47104a133c23581318c5e163203cc03701f20014766800716c601d40a780012376119c03c8edb1dce3adc6f681410876243c3498ee91dd62b0a03cc001006e001c0028ecd237601d423380f916c6053c03c813119a2334c7638ebf1d66379c7628ca11ad229f458c85ad028214ac299853f09f21424259823509de188c2d18b430ed24a5c3a48a98826300040028ecd006e03e400391bb00ea2d8c0a780791df63ae42338def03da050409841ed886210d476f413186da2aec13b891309e101e62338eb51bd2327c0a08131124e2afa03ac037000e00147668b63107d00de0028ecd03da01d440a812b048e003c17d800b006e01e4686407580023b8c2be8075075a3b7203ac1ed0afa0014766800110923b4c03a82031dc23bb47868df31d7610c40d342038406010203ac849049215f4000807484070014766836d0406004c245830b14ee18d44184203800a3b34124820b24aa0ba430882950a6d07b60028ecd03da080c0008ed10afa3b3c2b08ed483db15f400081ed1d7e3b0410285611d89081600282031d9907b60028ecd03da080e63d8249121e27cc17e826e83db0014766857d000207b4776836d046a43940f082e9102a170c27c834d09e907b62be81ed0406157c76f42038afa158476e41ed8afa07b477085611e0907b60028ecd0afa0db40f6852d102907b66f58df1166207b4677930683ff0c7c44841ed885e08d494c930680af015c5d441d1886210d47b141cd8a023c3a0dbc001074a00ba0d8d02b024e42b20d7c01316c61c942904101848e20fc007820b073e0d4c158821c81c30424120408b8116343201bcd0d1a4e040424b4003835e3cec21780051e4a33f467c868f05864c1c33b82e314fa1e5427c85cd0922125424c884d0a5615ec311883d1d7231f443281b1044e08ec00180e1004e207c28081031e823ce406e84f30616001c10e820b18da00dc10440e180ca03820d8c68f260e0b0c3ca86a5005211ec0328038835f00147928249109237dc21881af1cda11cc75c849914e2214486d83f71e7906be0028f2504921c720d1c0fb0191067614e800d17223f0a0cdc22f17b50636117859480ab03dc8a18054830b08bc1168e3a822f07d471b410983ee038c01780330002093a071cfcf00d70424035811700d2038a0bdc123095a2f345d58bea81c707dc071813b02462f342958fe91fe23fb4281871b075104ee70c81258cb63f9a08bc11700d5038e0008fe480d73fac7ee8109024a05ec7f88fe905861f9426488071066452488f80e31fca01ac0be813b07da3fb209dc1f70de20d4421485d515be1062071cfe905e204ec02081fd050a038c740417b82f60b8c11a911f1fd23f947f3806b047238640bec011028612fc792406b9fca3fc4020924904ea01aa0bdcfe91fce2e9c23490e521e604ec02080fb05e206bc70c81fd0022093414282191d0104ee2858ff0824b04947ec813b05c621347f291af1fcd04ee7ec813b02db03ec2b08fe682773fc40208ba721ca142a092c109024a04ec02f8fd91fd23f948b380530fe63fb487986f102da0ba46c48acf12220d6c27c817c82db0b0c41981fd01ba0b9413f830b06ce4a7413e413b80823fc40358fe5004208d2092c645024a056407d8d451a923fc47f48fd90586157c403883302763fb4179832b177207f40fd836b06d20a0411f413b85c645247f48d491a8a10fc6de84f90a5636541f480ab00921c1420d879b08e211d42168495108504960208ff100d613c437882c3061600e441983190daa2e6402581e1167a0ba408cc6af04f9039e07390cd225a48046e7862908c504260fb80451f9e07dc022810900d2386408c82c31066201c178922d0b2a07f41728fe7044e09fc1b384471b460a9413e9213084504660fb8045022f00047f280691c323f6416187c305e214042ca92ef260d04260fb80451fde07dc02281171fba3fac171911f22920b0c41987cf0232136c1e5866d0212168c7668f2505e20b941b383eb2491046622d87b9058620cc4038fe505e219d417281fd1e4a0d9c13f80f91fd2094c1428e8100b2450c13e8ecd053e1a1a08bc1f7008a3f7408c8116823f258492441178586201c7ec8fe505e219d40fe8f2501f23fa408b828503ea3a0208cc9d71fb1045e7f2855f1c3104263368b090b8a14e40b786750cde0c7c17691e91b9103662d580d881ff00440cd8c5108ba05ec2f087450bda122206bc00504f101ee250911280eb06c46de4055838e01d40db81850b6d00ee30182e10aea120c1da40259ff6014c810402186da10ca002c005007601ec02a831d034600ec01080d7000a01ec0348055063a009406e81ed0efe0ba41138007040e1abc14782930dbe1bf459d82d70c9614ac870813881af001435d820f067200ec000807b0042009402a831d05860b8c06e8451007207b41748367044e081c35789f301de0a3c14986df0dfa1bec32582d7090a14ac1e1844b084e184c25581cd0082) (q (ReplayFast.packedGroup 6 0x1d5a045c2cb07ce14645b280012206193461f8007167245f403082c9017643c4303807301161cb45ce8c6a8117374435b86dd0b820ccc1db8585079e4ad417f40819e7610d46fb4075809e3a5a010c075004215f4000803320bd008603a80210a3200040038621188e0204042803302123eb2042c4cf10c22e7c23540818a32188407d813080eb008400e4073812e04ac1238b63011501b60ad863915f205a457d4021800200848078001000a00847d6851900da41ac6288e410bfe049c83d406d800200147d68fab239241ec5b28f368043146401080d700da42947278c5121223eac80e406d81ae008428c806d1c9e314484891c9203901b628c8b651e89008606b80210bfe4294093901c80c303ec6198c8c8043006c0028519004201b4295806080db146400086572206193461f80fb0bb6133c0cb4021845a006c28c806d16ca0bc46c2831b1e96008421a885b116a29c436690c30cfa3d32036c519003601b442d822d024e36140d8831b17163d3c295841680db001403690ad1f8a049c72c406d8efa001401080f909e614ac039806d1cc101ce00283c907fe3f2a030ce2d20560ffc7cd4021800a008470991c91bf100863be8807000a312c18d922d1e3d007600e8fe5010a00747f280011fba04247c580210082003c0b6402182c602047f680611d0200847ec801d1fca0004007807500e63b3402881a880eb00740b38fe480c300747f2875d0109016600e80ff1fc9007602c801d1fb201d47f6806102c5007600e8059801e058a00ec501003a02e47ee401d867e3f9a007c00f1fca0074740805905763f6202cc05907663f7202cc01d1d02003c02c8fe4810b03fc7ec400f8102003c7f6401d803a02147ec401d80423fa400e8fed1fca140c010814d1fd902160408fed001e02147f2400f80023f7407f8fd9001e1e040a2400f852a3fc40008fdd1d0203ac7ec92511fd61184161845b028a1e9441988e3001e1e045e482a104ae2e8413f839305d23fbc7e782d7224a0704172804124da3c941b3805f0bc5020603a8fe51fd205247f840759fd23fc41f68fce80c3008403a405980c23f3a010c0211c32005407f8fe500b23f3c04090cb1d9a04ec7c5808f1fe1020602c8fe700423864161880701023e2c5ac8bd68103008407f8fe500b23f3c08d80811fde0244053853d24d1046e02c8fe7023604da02cc015021201647c582130312049400541379fba008470c843508b643048a18a7103da3b3208dcfcf1fba058c08d80ff1fca04dc00a80ff097e3f92092cfcf1fba046c7c580ff1fca049409bd26d1fe23fac09b85a51fdd049600a8f8b01fe3f947e78fdd023631c40108e19021e050429d814f026e05f208dcfe70586201c01080151c3248b47c580ff1fca12fc79280f7014d02067e78015004238646a78b9117c6020408d80412366067c5918bdd038604942e086d31f160e9c38e411b802a2f8c04084ff1d99008601081f50042046c7ee82e31b9644da08dce81002200845478fe508921fb45fe85e109f2146c953852b0842190408d402180d23f7407f8fe51fe23f3c2018235004249b20a6c14d1fe1059e0008fdd028b059c0a28fe482cf042470c8f8b1fe2157c16180fb10663f3c020860503c205cc740414589ce386203acfe700ea00e207fc01d1fd101860308fed028a046a030cfe904a23f6403084db02ce314407f84f916123fba0b3c0611c3206fc1438039009a3b347f88e1908223fac0848f8b002e060c79282ab0a763fbc5c286f10b522dba0a2c2f50a0605141d18040828b140c17187c1223e45448d88c13027e1b5c792411b84463b32047c017003604140208fe9011e0184026811b1fce0ecc7ee81ed028a0d0c1aa8fee811f017c00b8e810e3a084c174816718e6023c16741679fd63a0414a83b3026e077c7ee81ed1fde059c2b341bf9fd23a042b88fd8829b06fc7f44149803a3f640008fdd0a1a053417482f91f1605249838e19085e2f247f3414d803a05347ec401d803a058e0718f8a803b3f3c7f8801702c6080c7f685bf08ae13e41b685110039080e7e78163002e3fc40008fdd151e03ec020826d03c1058e00b82e905ea3fb428c8163188d06a600088b11fb9047e23785b482373a043f9803921e601d46c38f8a812306a47f28fe7023e3f740348e1901220b147ec4091823e3f740348e1903523f940098d4f0f56080c8d98f250282116c17192a70f1a45943e0911f09f249c408d848d09ca2284594830b063e06b404885a305c23fbc0c585650b15080e08f8fdd00d2029a08fc1a91fca3f9c0098a7d1fb22e9c25f845b22363c9486084e51716047c70c41a9840600047ee80c90a3206a431042039fce00047ee8a7d1fb105f67928fcf1fde0ce42b9917280eb1914740804f008201d47f282031c3201a47ee81bd02fa3f6203ace81009a3b34027804100ea3f6407d80010ac23f7203ac0011fba03ec6158e19086a3fc400b857d03063fb47f48f25174e0b8c42f8793249e01d2101ce81009e01040268ecd058a3f6400b81831fd23c9411a846105c61efc42c87931fd60504246827f139a11bc03285891aad03360c780cd030d07b67ee84991fd50726071802d1f1105665158d1f0909030e5af8bef0956189c0618a2a806b2dfc1a090d6803f00141cc820f00a608d4872846921e6017c03489610016) (ReplayFast.packedGroup 6 0x187c03984e91b4e13e431084291d0a405480c901b0126404c0549016810b003c00e4061812e01847d2900305e21b0482f4061810a003e007800301f200bc00391bb01ee2e7c04b8061018e06dc4e98429044e02ec05f80a70182031404780c9019e022474f40cf800e46ec72240c99e0a3b5478180d91cd1031605f80f9005e03147858ed906f239aa062cb9f1c92022475140c181f200bc4e98227036e10a400391bb0182023c1618f0109da408a060cefd1d56022472840a7817e03e40178b9f0182031406480a71d5a394c0448efe81933ac478480891cb903167138ed701123a2a060ceaf1cb6022478340a78b56425c1b681e31d410186053800301f2025c03090690ebe13c4161830b09da205c7724061814e000c07c8097005e417c2d584611b4e1f7c801850306da416c89080611d2d02fe07c802f173e018403840bb81f200bc5cf82b1102e19e40968e330182084c1c692b4814f003c00180a701f200bc00391bb2122421c5cf909f2132393c345843505ee133419390a4814f000c07c802f173e000c07c8097005e001c8dd80a720fa390c21a908120fe131c01c8227009e1c7474e40a7812e36c400180f9005e001c8dd80970b5610440078da709f2103c31084cf08d618bc28182352236352c29585ab01f200bc244806121420dd480c4097800603dc020400f801e02067fb805323f1003e007847d00a6000c07c905301f200bc0038053237641f407c802f000e46ec0298b9f054e4c1c0e680610379003e00180f9005e03dc007852900c3076c0d7400f81f200bc5cf800901ee14a414a8213090e01c418182b1071a09f2001c00f1e5a0184002801d1e5202040308b9f1bee000c79f40819e663ca4007847d1e5901860078f2d1e323ca40298f391e8a03ec0e9400f80c2025c0078109005a3cf479f80810039003e0308109005a001c8dd800e812f025c07e804100420184002802d1e523d042c38f44812f03ec79c8061000e3cf479f8097005a001402c91bb01033cec16680811ba6131c8948eb8812f018479480fb000e042417b8595086e3d0c1178df707be3cea030cf33012e0014792803593a6000407e803507620dc4719403580d2274c00080fd00c200d41228007014e18940cf829b084e0f5c0c581a10bad029e01a89d3048a06dc2218445000e0b84053818b01760a4c14a85d68177001c004820d04fa23c495882af035d029e309860f084d00d60db8443088a001c8be803480c30914487800700120ac404c8e330d3e018414a81ee81330a4c0784097880a025c79280071e661bbc794818d1e75025e10781090809024675c804d1cd9023e0db80bf13a5022e1498758810b001400e4075825e42ea039c00705ed01b67e880531f99018602d82b50bbd01162a18b6c8077286c33040218a320004010803b0cae440c3268c3f01f203ec2ed81090b1a0904042839700c230cc358865d0e3900ee01d802100da14640008073008a18943148603071e042412083970912026438e40738b22154403983e6808b01b401080010aea03e42be8045003900ee010806d0a320004450804503910086002820f004222ac28c80010482022c07c91370fce13cc064852b0aba025c01d83e7008216f40488075085211548878dd10d6e106417482ff10ae216c1ed80a721ca1df407a80cf03c20a7c05d821480eb022c07c851909e6157429580c9000201b40108041012201d435886b70dbe0ba40dc90090976403201dc20f0116025c28c80f909e615442ae87e7115644dc002806d00020c1c170803b08aa101c268865f25521bf412f82d507b6023c55086b6812f146407c84f30aba03243f3806d115648f41c28091258a2e741cd807f1a69022e107806d00421464000807300c2314404580010a32083c0308c5100e60014120806d00420f9c0208429012e3ca480d80c5017708b4710409786da025c1168199024e3d0a04bc36d1c9a0e246fb408b800a09040458097045a37fc35e8e3e812f0014120809702423cd204bc31b1b09022e7938e1f201a0c8c09e406180e601b4455851900020ef41f38007188e022c3268b3900c202ec878835f0ea2023e48d8b9d1a69022e1f3806d077a001c62384cf11561464000923d0a9a1644562872d011e1d442358391093e34d2039c06d0a32000407d8307151e1f9c27986030aea18dc2c8817e80db146403680fb087e00042be824109e614ac126830703462d94455808b1ba21adc17f8f2b25620f3c1ed838d04d203340c3827d08e606b414f80728117146403680fb087e00042be824109e614ac1268d3d03462d944558b49258a2e741e7839b019a061c13e81ad053e0ac4039c10900e6022c5ad80811501022e000824d0afa0904039808b21ce085466a8e2481170934710880921e600042be82410a3213cc2958be707fe4462039c185022501b628c82cb00da10f494d855b084a0242036c51916ca0b2c1f388ab0002022c2ad824b0122374435886b70da2025c31687570bd201cc40b80d70482010417f8f2b02120f3c1c681d904fa01b414f80e50002400c0ea91c920a9039628c833d10b61df4873911880e700041f382cb0116156c04b84cf08d6100428c824b01221adc6e88b65115601cc05382ff01af001407f40a787260e3469a40978a3200045d2861701c902461f3808f248e2e92047c62d0bce)))) (q (q (ReplayFast.packedGroup 6 0x404c056803308de11dc113841480870114013803f00060cb4408880507ea0004107810f000e002432285072306439c180827f05d20a7c185827d0f7a1b7c3bc85bb08522edc021804705b60982022c03f004e00140008241001e009a019c027041e000c087800903661bc46bb83e509aa355434a827d0b821ef2013c03f021201ac03b801d004e01140388007006646ec045908e80e302a400380332376000c18f854300e20ba485981ff105605044718e5703823962038c0030a860c7c00380332376043c1098071095215640b58e5880e3013c74f4045808a020c040842f00662e7c0428e3500e20b8c2a28de2810b000c18f80a708a20b8c1b6854505d2084c6f240818066022c001826700660204171884d0a8a207c5cf8de300e238d2040c0a90006099c72f80030042116c86080810c0238d2040c00314fa150c72640458066020417480448103000c003820b044e0202022c003028222c416187c31066475c0834027807e0424035801d006601dc00180fb000e0214043820b05d202540548045028210d40d381e51a420b0c17180dd0f2a1f0c4199149061e0c5c65880272462041c1728b8b14e208ec25c85d106fa14fc299852e81532e7c0194095800e00cc8dd80031f06150c30c81ff085204fc0a081751c05021e00380332376000c07d8247010e380c7c181410a86069c0ff81d105ea00847c040878066091c113800301f60114040c087197101167038543008a29f40408e04810b007401f810900d6020e0458032810300846fe4077807e04240358077003901c60108003021e022c10980710be2205a03bc033173e01dc019808b2036000c2a1845b21822e2c7104077800e00cc8dd901280d70004801800100ee01ac7eb80211fda03ec0008f5508ae0db47f1406b81f600040018241011601ac7af90370f0640e2035c08b000200845cf80fb0006020417a806a810341dc7b6878320f101de04082e905ea03ec0008003000e01dc1208b9f011646ec106820b042609fc113808320de41c43c18f688107000407d8083012a3dac6ff86a51ecd020e6ef8e990d4a3a6a03bc0fb0002001c7c48f551fc23fb4106821304fe39fc0ca804f0f5211dc03b84f90f4e1adc45d8b78810300740008241173e022c035c0fb0002000c16182e301ba1f0c419831f05ca38fc7b78141065a057c083403f810600fc0358fd1000a3e52035c03f01060214054847d0102007201fc085010600fc7e8806b1fbd00fe042800f007e4012035c47d00d502a67d380051fbd00fe01f806a810b404400180a906360bbc04282208153021404184110391029e33a8002810b020c0028fe48107000c107802f014e022c04180a90a86021481340a9805e2e7c04180a9000e029c8dd820f010a06d480f40838106414a05ac0070bf502a6053802f041e021471140a7805e029c045c00723760024487808b0412083444580a9079e0bf41c6827d043633c41df8b990e9d02a64878758814f020c0178003000e029c05490052066419c18f8b9f01ba418c8328e3905d21db435240a9805e2e7c84280a70006150c53e81b51c61029e041802f000e46ec0019049215241845cf862b0a8629f40ee40838106025c23e904b005e001c8dd9049014e243c826808b171e19c2041c0970105029e01780a7204e11f401a904e814f00bc5cf8097014e388c23e8e30814f025c0418003021e00bc5cf8d97012e001c8dd847d2092243c0a0904b0d26413407790510e6e1a2c5684097805e00d6001810f00690216003801d010a025c106820b0486022a04bc0072376025c31d82fd0bca4a8a04bc2e90c8d021600e8b9f0006043c00e8007012e0214661820a810b0c2c001810f082215cc00391bb048a245419b83bb210a390c0018543028223ec56690a70e6e021204bc003021e10442b980a7122a025a053c003021e10442b9800704162f3c04bd085063e150c55a81411c8502160038ff3237642aa040c00500e6088400281f280e701cc007810880e701ac7fb80012006405c0398021012e08bc0404073810a404c003890d01f6008404b822d044e07dc001810f09921efc053827b09d200dc710876110d601ca053cf5d1bf60be4039409783ee00cc07140858042020623490f303f6434c614406b80d63fe40fb802f1fa2000c0048081203e08bc068811308d20c2c191829f21e6211481381f904fe4084811827d0d163602040c1f7005e3f44814800300122e448029023099211a447490f309ee409c1ef8e23045a2f9c09e811321a609fc185829f204a0c6413e406b801e07dc017806a80e7001c22e8c510e42011a007c2f100060c6c06e4003800603dc020800f000603e48088085000a003c00180f91f5e08d4872800f000603e4285908680df0bc4808400f801e0212030c00507323b5473286bf1dad003e0378005001e000c003806100e61bbc034826301f23e4c809822f1c2e369c27c9017202a1c0c310406f80c201a40028003000e01cc37780f700820e640408e4500de4242040c005031a0e62039c00300c2021402980f700823fdc0348053000a0a74717904700df08b40374061810a0184002802d00e6018404b8053010202263d6904681030204178871f058608d4171859515521f0c419911b025208bc28586ff214a424405a90a281031eb42748ea880e7025c03080811ae2) (q (ReplayFast.packedGroup 6 0x8c80e901500263fdc010901905f21a442df822f045a13e401990128027008c80a82c3100e116c80b8003000201ec02c90131c42107c769803b1d0a1fec142804908ee004c80c403da41a13aa019cc511c4100be0258ae28047000400ec003000a00b2000c0012006000c0028fa5003a0d2c82e401d8002400c00180051f4a417c161883300463ccc00e805f05cd008e0009003000600142bc8fa4803b000400e8e37000e014c5b28e97206213e40a9401d8002400c00180051f4a0b0c403845b217208b409e92e517ce33ac01c831b053e09fc82e804b00f23cca004c82107d600242b481f0802f20842f9852b04ee2f54272401388b204d4275400f8852116c85c823511d211844548737063a324c28e868908261a02005c0430079000e01c801d000600bc00080e08007012c00180130015000e00e804b000614dc158803708e6080413e8367102e0c2c020804f08a23a12001c01d121e012c00182490e3a003c1498a15002e0b5c157821f077201d200bc02314361c4c4c4400f803a000c1248473121e012c103800f091649544668a510b0a0d4c16b869d072a00cc03f8025039630d48ab83651aaa18c431b803d0b6d003e1578566800700740018a39003a012c5cf800300ce243c02b800b002e003c14f82af05ae0ddc040846921b6020c0268ef11de637bc76e847707a1020e6608ea31d42399c74f8cbd1bc23a5426c817708721d0c352849309361cfc284823d047614ba007c00f0ace0b5a033c90f0562003c51c869e800700740338003040211ca033c01d052a04044878693052609fc07680668103029477d406780ce01347518ea11d3e378425b82e308de4524040872f07aa069400080a08103355c04784291ba63a5a033cef11cce3bcc77a868b096e11dc03380651dba29bc00b85d68007000c8d040578006015a03fc003019901ee001856080ef000c08b4075800603ca039c003027101c600180bc80db000c21f406b800609ca030c0030a4d016e001876280b3000c2af4053800644da023c0032285011600182a88087000c961403d80062d2a01dc003219900de00180da806b000c27940338006061a005c0030015009e0018190804b000c0c74023848a00ea007c05f0131002602d807e800f07d4001c00f003a001c01e8003021e001c0228023168208941d7802709b600bc5cf803302b218dc05a83b90012009406592b5257d0096003802709b600bc5cf8003021e01140198034804700940038033004e136c0178b9f0046000c0878045006b056431b80c2804b009c26d802f016a086c40b4023804e136c0178035000f008c0199055008600dc003800f0046009c01284db00063f8c83a802f20e2011c17486748087001c0078023004e136c7f1804320f500de011802700a640e4003c023004e014c003903509b601640178025000605bc0459036800f009c26d8059005e008c012800301160b8c88f800720e614f418f837f0a9e00da003c05900c2009c01284db005e022c11a90e505c61f043c98b9f0046000c023816f05d238fc1728157000d0186011906d004e136c0178023004a000c5cf808b1c7a0aac8374059801e0072003c02708d222dc3458007139a19cc237870d0812103a023c007041a082c13f8608806f00943378002801f000c012800f239200dc01fc0050481003e0128023006600dc002800f1f5100de012800306360bbc01b8005004e014c0ce403780d2009400180052392003401b82331c1d00de0028003004a472400680690636075c7074023806e007401f8022806f00fc01384db005e2e7c0128027000614ec17192a722921f340298045006e2e2c71a831f014e040c08e4045804e136c021c08b005d00de019802700a640f2019c033006e0072011c02500060c6c16390b5042e0b8c113829f0006009c29d80250636014c003800922921f3420c8e7d19f60474214848f035a02cc09f802301a6011c6f54037806e0094001831b000a0bbc0138053053900de01b800f004900de00280070dde0902019c02709b6001c8dd802e804b009c0298ff7004a001c377803f20050096809802709b6000c0038025008600cc017808b006e4024806900708d214f442288b7254e13e4310811f081d00de01380370049010e0218033806601640124043804a00f601384db012d0096019802700a6136c001806d005e2e7c0458ffd007a3ffc01282e30a7a45245c58ff50b1e0c2c14b837e807f000c2018026806f100c0014033804e014c7fb8003004e100c80180050782009c0298ff7000a01a401384db0006043c07e822f064a19141078263000e002406882e308d2044c01c830b0f2643cc14f81f904fe2f8c13e818100664a340308c2f14da111420e8151022100ce00381790006002404d916f0902035401986ab1c5500ce591858a804f009c002803f00020904013803f008a000c00080332006407480d83230a86147480b403380e6009c022803f000203ec0208003021e00241fa9003202e405413d8ae5006e4064021804f1d0a00cc809868b033601d424780e71c4100ce01f8027000a03ec001810f001200cc058807100f60974035845f016e1ad2038c005041e097c0b883d90b963622035cb7304ba145c35a4043804e00fc07d8041008a000480a8ae52032405c001900304f600dc196849d100a22cc64580431c42) (ReplayFast.packedGroup 6 0x43043c688071c42405c6af8f29045a2f9c3f485a71b161aac25a849509fa13ec0314013801600740118013124e1fa4794401380be1b3c00580030056388480b85931da5002e00e802300560034010801505e200e40258041002613e4013800b0d9e000c21b80350086391a005c003001600e404880930069009e00182ef061600e402582e3223e116c86084370016014c00b8df6804b071c0148024802b00740118003005e008400e8023005600341618833005a005417882ef08b20b94185827f06ce010413e801309f210342148027150100b6010801d0056003435d802d05c6447c161883308b6430417882ef08b20b94185827f06ce010413e801300661394013c52b0dba2cf45908607004d00ce00080230b461374013841b16422dac247839d0d9e04cc77b4013858620cc17283670f86369c009810c805b0b0c3e1800305e60cac1f883a10b2a19ac2818291045e08a41bd814702b900a60e7910f00d5008600e8023005600340008003086e00d41ef8e42803b0004001802b00d2007402c8e42803b00740068021000600140bd4021803a00ac0348029000600842ca402980060084769861d202d00760018069005600dc00a801d004216540b24021845e137a00ec0030056001400680410b3e01a40918bcd0a56008465f8e4b003a3d02010c0031c421d5480c401d86360e1a006c00d003a406a006c021003a00cc011803b001a3d0c00180af1df10036006801d005a000c020805f0d9e00a201dc001001a00cc011801d004200b402e805300820154001805d00a60c1472681550f8e3d0a006c01d000600140064033803a000c0028033001b00347e3403380d200740018029886e3932010c001003a00b47bf90270002000c0028fbf004210dc72a40218002000c0028fbf0286002c7a3401d803a008400090108043000c1a58001000600a400ec033005a007402080230a72000c22d90c122ca106c2478927004a0f1c010401d800600cc00e845b058642e440385311ab6357c80b822d027a22749728be70c3a1c9c189832105720e0480a83cd03561dea019c061005500b600c802d1fee0064001800500c20a72016c0192089007e00c903a8037014477d401980360064710801f000e134c01c401f8002007401d90110a02028c1f4401d800600141e040198036000c0028019005a008c0348003000a006c00c800d1c1d0066001801908d243cc1a582f1232a460c113801d0a020d640338e4d0e52391200ec0011c85006600380010032390c00180690046186c000846921e63a74841801d20fd0066019801f004601a417180030a820fd40028def003200da00fc01f0a564b8200fd2e1058620cc0f5853b006618141718541003e37dc4108dee803f14ec30282e30a82007c79e91670079007e0018821003d00f623490f31e7a00747a040339bc200cc034802280670b8c88f85010b4e02ac1f48da709c210b421585c70a6a32f466088410faa0bc4019401d809213e401e401b8036140400d801d0172008a015c003000a0e6200dc001000600ac116801d0046006c1fa803f00ae404409e872705e60c741859083210a17d40224059845a01bc393405780023ce201fc001000600ac09e831b202100ae000800300530014110401d80060014016867708b610c400184e7003a17241fc85cd096608b4860878d217210640e2802b00524b9410b852b0af617dc09f8115057a0c2c01f828d00ca487201fc00100e6340200ec4310156007201ec477050a00f4863403385861f0c00187270456052c08540258002016c02381ba8047400c01280030046165401c822d0096014c71b4025807e000a011c02300ee000c01282c3100e4bf41789002804b00147d24023a06200040b040218002404402e80211c42014c7fb4021a036275c80140138326168c012400f88d243cc001822d21a5002e2bc800280030004011800f0042002c03d8a21013a4232005c023001e00841fa8013000200cc02b843100c201641758b650ac6176426080e9001635645908b9680cf391c5738e4a80c30d2c0014059a142425c8528e4d069e001c7534057801e018400040338006004c010800f000200cc18d861b1e8100860108023001e004c00180010586018440384290066015c0aa8ae91aed015e001801300660c740008023001e01640108441212e39340038ea7050a0bc422c403380460bbc00940218002008c009800f00f6016472282ef0026000c844800f06360c7479d908f16ca001c27c80491d3d003e00980030046003c0198021009b063481e40338066008c00780130006000411a885f009a410c823903d05e61c6c2df807d198a13e40f3404d800600d61618807086e4654571822f0096014c72240338046003c001903f2112008411786912129003e009800300460004007903f086e2b8c723804b00a5003e32280130006008c000800f09f200cc16187c3006a0bcc0ae82ef086e099201ac2c3100e1f0c8218c2900864654085845d00223422019c0230026000c01082ef06360c7479684412089003e0098003000200cc010806d208e00d4822852b2082003c54040338046004c00082c3100e00cc021c003058620cc40387c308b60bc41778437232a2b8c8ec81fd05ca0c3418a8e4f192a3924114828505060db41e6841f0ef500ce62890430ff6001c74a40138006))) (q (q (ReplayFast.packedGroup 3 0x410a00bc0150026000c005802b00320c6c1f89042802b004c001800d002a008c00e86f1002e0c6c29d80de802f004c01280170056000c00c800b086e38ba012c00b00323cb200bc0070016010400a8023002600ac00c845b05c60bbc01c90c1223e0c2c39780171db900863978aa8803b004c001802b0032002c0264015800600ac00c800b041e004c002801500d221b42ca4015802600342fa804100be002c00c86f11e5a000c161883308b642e418d851f216642d41b382e9053e0462009c0191fee002e000800b20220104000801d002600540238024802b000c005802b0026017c029809f003a008c22d82c30072) (ReplayFast.packedGroup 2 0x2c743808d00110036000800b000600240028faf210e01bc0188e9c801701c4000801e801300040048019001640ea004c013001600ac0068019002e0074185801506560d9c0208f2d001200ac00a80130032002c76e8021000e003c717402180320082004c00100110076015801307e2005600a80190016)) (q (ReplayFast.packedGroup 1 0x1eb40044001802200dc006800b000200240f48105000e399a006c011006e0004005800900362aa2005c0191fee00e4004804f00e23a12000c001001a) (ReplayFast.packedGroup 0 0x180050732002c00480190112001c0008003001610dc72740078016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42262 : (runProg 6 (evenMask 217) (s42262,get4 s42262 0) p42262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h37 h50 h51 h57 h67 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s42262 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R (R Z7696 u89 89) u125 125),(R u1 Z14 1)⟩,⟨Z921,Z4447,Z921,Z921⟩,⟨Z1751,Z5712,Z1751,Z1751⟩,⟨(R u48 Z2411 48),(R (R Z6785 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z284,Z3718,(R (R (R Z7799 u37 37) u101 101) u119 119),Z284⟩,⟨Z1108,Z4899,Z1108,Z1108⟩,⟨Z1968,(R Z5951 u125 125),Z1968,Z1968⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6963 u37 37) u101 101),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u10 Z472 10),Z3869,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1355 u89 89),Z5122,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u10 Z2145 10),Z6267,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3099,(R Z7154 u119 119),Z3099,Z3099⟩⟩,⟨⟨Z656,Z4155,Z656,Z656⟩,⟨(R u32 Z1530 32),Z5396,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,Z7476,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z160,Z3531,(R (R Z7713 u89 89) u118 118),Z160⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4575,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5748,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2467 48),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z302,Z3767,(R (R Z7815 u37 37) u101 101),Z302⟩,⟨Z1155,Z4940,Z1155,Z1155⟩,⟨Z2010,(R Z6012 u118 118),Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7011 u37 37) u101 101) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z3979,Z539,Z539⟩,⟨Z1378,Z5178,Z1378,Z1378⟩,⟨(R Z2184 u74 74),Z6343,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3175,(R Z7321 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z707,Z4235,Z707,Z707⟩,⟨(R u32 Z1573 32),Z5438,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R (R Z6606 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3372,Z7525,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3616,(R (R (R Z7744 u37 37) u101 101) u119 119),(R Z188 u67 67)⟩,⟨Z1015,Z4667,Z1015,Z1015⟩,⟨Z1844,Z5823,Z1844,Z1844⟩,⟨(R u112 Z2487 112),(R Z6855 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨(R u32 Z1212 32),Z5015,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R (R Z6071 u37 37) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,Z7073,Z3009,Z3009⟩⟩,⟨⟨(R u10 Z567 10),Z4041,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1418 32),Z5236,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,(R Z6408 u89 89),Z2208,Z2208⟩,⟨Z3228,(R (R Z7374 u37 37) u101 101),Z3228,Z3228⟩⟩,⟨⟨Z747,Z4319,Z747,Z747⟩,⟨(R u96 Z1608 96),Z5583,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z6656 u118 118),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3418,(R Z7552 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z247,Z3658,Z7776,Z247⟩,⟨Z1037,Z4735,Z1037,Z1037⟩,⟨Z1864,Z5859,Z1864,Z1864⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6883 u125 125),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z377,Z3850,Z377,Z377⟩,⟨Z1255,Z5064,Z1255,Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6138 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3054,(R Z7136 u125 125),Z3054,Z3054⟩⟩,⟨⟨Z627,Z4093,Z627,Z627⟩,⟨(R u96 Z1456 96),Z5305,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7445 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4375,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5681,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R (R Z6723 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3446,(R Z7600 u118 118),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z7701 u89 89) u119 119),(R u65 Z28 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4467,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1760 u97 97),Z5731,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2431 112),Z6793,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z288,Z3737,(R (R (R Z7803 u37 37) u101 101) u118 118),Z288⟩,⟨(R Z1116 u21 21),Z4904,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5974,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2840,(R Z6986 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3875,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R Z1359 u74 74),Z5138,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u10 Z2154 10),Z6288,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3108,(R (R Z7166 u118 118) u125 125),Z3108,Z3108⟩⟩,⟨⟨Z666,Z4173,Z666,Z666⟩,⟨(R u32 Z1534 32),Z5413,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6580,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3553,(R (R Z7717 u89 89) u125 125),(R (R Z164 u2 2) u3 3)⟩,⟨Z990,Z4589,Z990,Z990⟩,⟨Z1818,Z5767,Z1818,Z1818⟩,⟨(R u112 Z2474 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z3774,Z7821,Z309⟩,⟨(R u85 Z1175 85),Z4961,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6032,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2984,(R (R (R Z7015 u37 37) u101 101) u125 125),Z2984,Z2984⟩⟩,⟨⟨Z545,Z3995,Z545,Z545⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R Z2188 u74 74),(R Z6360 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3184,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3184,Z3184⟩⟩,⟨⟨Z721,Z4251,Z721,Z721⟩,⟨(R u32 Z1578 32),Z5453,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2308,(R (R (R Z6614 u37 37) u101 101) u119 119),Z2308,Z2308⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3620,Z7748,(R Z192 u67 67)⟩,⟨Z1019,Z4687,Z1019,Z1019⟩,⟨Z1848,Z5830,Z1848,Z1848⟩,⟨Z2646,(R (R (R Z6859 u37 37) u101 101) u119 119),Z2646,Z2646⟩⟩,⟨⟨Z346,Z3825,Z346,Z346⟩,⟨(R u32 Z1219 32),Z5031,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R Z6084 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7082,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z580 10),Z4055,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u32 Z1425 32),Z5257,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,(R (R Z6419 u37 37) u101 101),Z2212,Z2212⟩,⟨Z3236,(R Z7384 u119 119),Z3236,Z3236⟩⟩,⟨⟨Z762,Z4333,Z762,Z762⟩,⟨(R u32 Z1633 32),Z5603,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R Z6672 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3425,(R (R Z7563 u119 119) u125 125),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z257,Z3675,(R Z7781 u125 125),Z257⟩,⟨Z1041,Z4751,Z1041,Z1041⟩,⟨Z1868,Z5864,Z1868,Z1868⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨Z386,Z3855,Z386,Z386⟩,⟨Z1307,Z5069,Z1307,Z1307⟩,⟨Z2113,(R Z6156 u119 119),Z2113,Z2113⟩,⟨Z3074,(R Z7140 u118 118),Z3074,Z3074⟩⟩,⟨⟨Z634,Z4107,Z634,Z634⟩,⟨Z1473,Z5312,Z1473,Z1473⟩,⟨Z2234,(R (R Z6520 u89 89) u119 119),Z2234,Z2234⟩,⟨Z3318,(R Z7456 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4399,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5686,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6737 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3454,(R (R (R Z7607 u37 37) u101 101) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3505,(R (R (R Z7705 u37 37) u89 89) u101 101),(R u65 Z65 65)⟩,⟨Z941,Z4507,Z941,Z941⟩,⟨Z1765,Z5739,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z6804,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z293,Z3758,(R (R (R Z7807 u37 37) u101 101) u125 125),Z293⟩,⟨(R u85 Z1124 85),Z4920,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6990 u89 89),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨Z2164,Z6315,Z2164,Z2164⟩,⟨(R (R Z3126 u53 53) u57 57),Z7297,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z670,Z4187,Z670,Z670⟩,⟨(R u96 Z1549 96),Z5418,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6592,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,(R Z7513 u89 89),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z180,Z3560,(R (R Z7733 u37 37) u101 101),Z180⟩,⟨Z995,Z4615,Z995,Z995⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨(R u112 Z2478 112),Z6841,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z316,Z3797,Z316,Z316⟩,⟨(R u85 Z1186 85),Z4989,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2030,(R Z6058 u89 89),Z2030,Z2030⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7030 u118 118) u125 125),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z554,Z4017,Z554,Z554⟩,⟨Z1406,Z5192,Z1406,Z1406⟩,⟨Z2197,(R (R Z6371 u37 37) u101 101),Z2197,Z2197⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7361 u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z738,Z4279,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5499,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2319 u37 37),(R (R Z6622 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3393,(R (R Z7540 u37 37) u101 101),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3642,(R Z7753 u125 125),(R u1 Z205 1)⟩,⟨Z1025,Z4713,Z1025,Z1025⟩,⟨Z1853,Z5837,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),Z6863,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3830,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1235 96),Z5053,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z6109,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R Z7119 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R Z613 u74 74),Z4071,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1432 32),Z5267,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,(R Z6436 u119 119),Z2219,Z2219⟩,⟨(R Z3260 u125 125),(R (R Z7403 u37 37) u101 101),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z767,Z4349,Z767,Z767⟩,⟨(R u96 Z1644 96),Z5643,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z6692 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,(R Z7581 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z267,Z3697,(R (R Z7790 u118 118) u125 125),Z267⟩,⟨(R u117 (R u85 Z1077 85) 117),Z4767,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z1936,Z5870,Z1936,Z1936⟩,⟨(R (R Z2755 u50 50) u53 53),Z6946,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z3859,Z403,Z403⟩,⟨(R u10 Z1315 10),Z5077,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R Z2131 u97 97),Z6240,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3080,(R (R Z7146 u37 37) u101 101),Z3080,Z3080⟩⟩,⟨⟨(R Z644 u9 9),Z4123,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1500 85),Z5362,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2238,(R (R Z6538 u37 37) u101 101),Z2238,Z2238⟩,⟨Z3322,(R (R Z7461 u37 37) u101 101),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5696,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2403 48),Z6742,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R (R (R Z7611 u37 37) u101 101) u125 125),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3514,(R (R (R Z7709 u37 37) u89 89) u101 101),(R Z87 u74 74)⟩,⟨(R (R Z962 u3 3) u51 51),Z4535,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5744,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),(R (R Z6810 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z297,Z3762,(R (R (R (R Z7811 u37 37) u101 101) u118 118) u125 125),Z297⟩,⟨Z1133,Z4927,Z1133,Z1133⟩,⟨Z1996,Z6002,Z1996,Z1996⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3886,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1373,Z5160,Z1373,Z1373⟩,⟨Z2170,(R (R Z6320 u37 37) u101 101),Z2170,Z2170⟩,⟨Z3158,(R (R Z7312 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z689 10),Z4211,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u96 Z1559 96),Z5434,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R (R Z6601 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3363,(R (R Z7518 u89 89) u119 119),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z184,Z3596,(R Z7740 u125 125),Z184⟩,⟨Z1005,Z4641,Z1005,Z1005⟩,⟨Z1832,Z5812,Z1832,Z1832⟩,⟨(R u112 Z2482 112),Z6849,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3813,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1203 32),Z5001,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z6064,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2998 u114 114),(R (R Z7060 u37 37) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z562 u67 67),Z4031,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1410 u89 89),Z5209,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2203,Z6380,Z2203,Z2203⟩,⟨Z3223,(R (R Z7370 u37 37) u101 101),Z3223,Z3223⟩⟩,⟨⟨Z742,Z4299,Z742,Z742⟩,⟨(R u96 Z1604 96),Z5505,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2343 u101 101),Z6632,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3399,(R (R Z7544 u37 37) u101 101),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3649,(R (R (R Z7772 u37 37) u101 101) u119 119),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1030,Z4721,Z1030,Z1030⟩,⟨Z1858,Z5853,Z1858,Z1858⟩,⟨Z2672,(R Z6873 u125 125),Z2672,Z2672⟩⟩,⟨⟨Z356,Z3843,Z356,Z356⟩,⟨(R u96 Z1242 96),Z5060,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z6120,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7124 u89 89) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,(R Z6500 u89 89),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7421,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z4361,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5661,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3437,(R (R Z7589 u37 37) u101 101),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z276,Z3704,(R Z7795 u125 125),Z276⟩,⟨(R u117 (R u85 Z1084 85) 117),Z4848,(R u117 (R u85 Z1084 85) 117),(R u117 (R u85 Z1084 85) 117)⟩,⟨(R Z1946 u37 37),(R (R Z5923 u37 37) u101 101),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2795,Z6956,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u10 Z1327 10),Z5091,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2136,(R (R Z6261 u37 37) u101 101),Z2136,Z2136⟩,⟨Z3087,(R (R Z7150 u37 37) u101 101),Z3087,Z3087⟩⟩,⟨⟨Z650,Z4143,Z650,Z650⟩,⟨(R u32 Z1520 32),Z5370,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,(R Z6552 u118 118),Z2242,Z2242⟩,⟨Z3326,(R (R Z7465 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4431,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5703,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6778 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,(R Z7690 u89 89),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3493,(R (R (R Z7697 u37 37) u89 89) u101 101),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z923,Z4455,Z923,Z923⟩,⟨Z1753,Z5720,Z1753,Z1753⟩,⟨(R u112 Z2428 112),Z6787,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z285,Z3719,(R (R Z7800 u37 37) u101 101),Z285⟩,⟨Z1113,Z4900,Z1113,Z1113⟩,⟨(R (R Z1971 u101 101) u118 118),Z5956,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6983 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u10 Z475 10),Z3870,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5126,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u10 Z2146 10),Z6272,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3101,Z7161,Z3101,Z3101⟩⟩,⟨⟨Z658,Z4159,Z658,Z658⟩,⟨(R u32 Z1531 32),Z5407,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,Z7477,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z161,Z3533,(R (R Z7714 u89 89) u119 119),Z161⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4579,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5749,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6832 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z303,Z3769,(R (R (R Z7816 u37 37) u101 101) u125 125),Z303⟩,⟨Z1167,Z4946,Z1167,Z1167⟩,⟨Z2021,(R Z6016 u119 119),Z2021,Z2021⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7012 u37 37) u101 101) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z3983,Z541,Z541⟩,⟨Z1380,Z5183,Z1380,Z1380⟩,⟨(R Z2185 u74 74),Z6344,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3176,Z7322,Z3176,Z3176⟩⟩,⟨⟨(R Z718 u74 74),Z4239,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1575 32),Z5439,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R (R Z6608 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3373,(R Z7527 u119 119),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3617,(R (R Z7745 u37 37) u101 101),(R Z189 u67 67)⟩,⟨Z1016,Z4675,Z1016,Z1016⟩,⟨Z1845,Z5825,Z1845,Z1845⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6856 u37 37) u101 101),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z336,Z3821,Z336,Z336⟩,⟨(R u32 Z1215 32),Z5017,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R (R Z7074 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨(R u10 Z568 10),Z4043,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1419 32),Z5241,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨Z3233,(R (R Z7375 u37 37) u101 101),Z3233,Z3233⟩⟩,⟨⟨Z748,Z4321,Z748,Z748⟩,⟨Z1624,Z5586,Z1624,Z1624⟩,⟨Z2348,Z6664,Z2348,Z2348⟩,⟨Z3420,(R Z7553 u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z250,Z3660,(R Z7777 u118 118),Z250⟩,⟨Z1038,Z4742,Z1038,Z1038⟩,⟨Z1865,Z5861,Z1865,Z1865⟩,⟨(R (R Z2677 u114 114) u115 115),Z6887,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z378,Z3852,Z378,Z378⟩,⟨(R (R Z1278 u9 9) u57 57),Z5066,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6140 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3066,(R (R Z7137 u37 37) u101 101),Z3066,Z3066⟩⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,⟨(R u96 Z1457 96),Z5306,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,(R Z6506 u89 89),Z2231,Z2231⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7447,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4387,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5682,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6729,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3447,(R Z7604 u125 125),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3500,(R Z7702 u89 89),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z933 u81 81) u114 114),Z4471,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5733,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2432 112),Z6796,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z289,Z3739,(R (R (R Z7804 u37 37) u101 101) u119 119),Z289⟩,⟨(R Z1119 u21 21),Z4910,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5978,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2841,(R (R Z6987 u89 89) u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3877,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1360,Z5139,Z1360,Z1360⟩,⟨(R u10 Z2155 10),(R Z6290 u125 125),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3109,(R (R Z7169 u119 119) u125 125),Z3109,Z3109⟩⟩,⟨⟨Z667,Z4175,Z667,Z667⟩,⟨(R u32 Z1535 32),Z5414,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R Z6582 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3351,(R (R Z7493 u37 37) u101 101),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3555,(R (R Z7722 u89 89) u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z991,Z4605,Z991,Z991⟩,⟨Z1819,Z5779,Z1819,Z1819⟩,⟨(R u112 Z2475 112),(R Z6837 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z3793,(R Z7822 u125 125),Z310⟩,⟨(R u85 Z1177 85),Z4979,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6040,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2985,Z7016,Z2985,Z2985⟩⟩,⟨⟨Z548,Z3999,Z548,Z548⟩,⟨Z1403,Z5188,Z1403,Z1403⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨(R (R Z3205 u118 118) u125 125),(R (R Z7349 u89 89) u119 119),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R Z723 u74 74),Z4259,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1580 32),Z5459,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R (R (R Z6616 u37 37) u101 101) u119 119),Z2314,Z2314⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3632,(R Z7749 u118 118),Z194⟩,⟨Z1021,Z4693,Z1021,Z1021⟩,⟨Z1850,Z5831,Z1850,Z1850⟩,⟨Z2647,(R (R Z6860 u37 37) u101 101),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u67 67),Z3827,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1221 32),Z5042,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z6088 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7087 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,(R (R Z6420 u37 37) u101 101),Z2214,Z2214⟩,⟨Z3256,(R Z7387 u125 125),Z3256,Z3256⟩⟩,⟨⟨Z763,Z4335,Z763,Z763⟩,⟨(R u32 Z1640 32),Z5624,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),(R Z6680 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3427,(R Z7566 u125 125),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z261,Z3677,(R Z7786 u125 125),Z261⟩,⟨(R u85 Z1070 85),Z4757,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1869,Z5865,Z1869,Z1869⟩,⟨Z2749,(R Z6897 u119 119),Z2749,Z2749⟩⟩,⟨⟨Z392,Z3856,Z392,Z392⟩,⟨(R u10 Z1310 10),Z5070,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2116,Z6160,Z2116,Z2116⟩,⟨Z3075,(R Z7141 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z638,Z4111,Z638,Z638⟩,⟨Z1479,Z5314,Z1479,Z1479⟩,⟨Z2235,(R Z6524 u89 89),Z2235,Z2235⟩,⟨Z3319,(R Z7457 u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4405,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5692,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6738,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3455,(R (R (R Z7608 u37 37) u101 101) u119 119),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3506,(R (R (R Z7706 u37 37) u89 89) u101 101),(R u65 Z67 65)⟩,⟨(R Z958 u51 51),Z4511,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1770,Z5741,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z6805 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z294,Z3759,(R (R (R (R Z7808 u37 37) u101 101) u118 118) u119 119),Z294⟩,⟨(R u85 Z1126 85),Z4921,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1987,(R (R Z5998 u37 37) u101 101),Z1987,Z1987⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6991 u89 89) u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2165,(R (R Z6317 u37 37) u101 101),Z2165,Z2165⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7299 u37 37) u101 101),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4197,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5431,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z6596,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3357,(R (R (R Z7514 u37 37) u89 89) u101 101),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z181,Z3561,Z7734,Z181⟩,⟨Z999,Z4617,Z999,Z999⟩,⟨Z1826,Z5803,Z1826,Z1826⟩,⟨(R u112 Z2479 112),Z6842,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨(R u85 Z1188 85),Z4993,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2032 48),(R Z6060 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7053,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,⟨(R Z1407 u89 89),Z5196,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2198,(R (R Z6372 u37 37) u101 101),Z2198,Z2198⟩,⟨(R Z3210 u118 118),(R (R Z7362 u37 37) u101 101),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z739,Z4283,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5501,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,(R (R Z6624 u37 37) u101 101),Z2328,Z2328⟩,⟨Z3394,(R (R (R Z7541 u37 37) u101 101) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3644,(R (R Z7769 u37 37) u101 101),(R (R Z218 u21 21) u37 37)⟩,⟨Z1027,Z4715,Z1027,Z1027⟩,⟨Z1854,Z5848,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6864 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3831,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1236 96),Z5055,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z6111,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7120 u37 37) u89 89) u101 101),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4075,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1440 96),Z5272,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z6440,Z2223,Z2223⟩,⟨(R (R Z3261 u119 119) u125 125),Z7409,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z768,Z4353,Z768,Z768⟩,⟨(R u96 Z1645 96),Z5649,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6696 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,(R Z7582 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3699,(R Z7792 u119 119),(R Z269 u2 2)⟩,⟨(R u117 (R u85 Z1078 85) 117),Z4779,(R u117 (R u85 Z1078 85) 117),(R u117 (R u85 Z1078 85) 117)⟩,⟨Z1940,Z5871,Z1940,Z1940⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6948 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z404,Z3860,Z404,Z404⟩,⟨Z1316,Z5083,Z1316,Z1316⟩,⟨(R (R Z2133 u97 97) u121 121),Z6244,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3081,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z645,Z4129,Z645,Z645⟩,⟨(R u85 Z1506 85),Z5363,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2239,(R (R Z6540 u37 37) u101 101),Z2239,Z2239⟩,⟨Z3323,(R (R Z7462 u37 37) u101 101),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4417,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2404 48),(R Z6747 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,(R Z7617 u125 125),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3515,(R (R (R Z7710 u37 37) u89 89) u101 101),Z141⟩,⟨Z967,Z4537,Z967,Z967⟩,⟨(R (R Z1791 u3 3) u51 51),Z5745,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z6815,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z298,Z3763,(R (R (R Z7812 u37 37) u101 101) u119 119),Z298⟩,⟨Z1138,Z4928,Z1138,Z1138⟩,⟨Z1997,Z6004,Z1997,Z1997⟩,⟨Z2958,(R Z7005 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3973,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1374,Z5164,Z1374,Z1374⟩,⟨Z2176,Z6328,Z2176,Z2176⟩,⟨Z3163,(R Z7315 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u10 Z690 10),Z4215,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u96 Z1560 96),Z5435,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R (R Z6602 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3366,(R (R Z7521 u89 89) u125 125),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z185,Z3613,(R (R Z7741 u37 37) u101 101),Z185⟩,⟨Z1008,Z4643,Z1008,Z1008⟩,⟨Z1834,Z5813,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z6850,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3816,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1206 32),Z5002,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z6067,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,(R Z7067 u125 125),Z2999,Z2999⟩⟩,⟨⟨(R Z563 u67 67),Z4033,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨Z2204,(R Z6384 u118 118),Z2204,Z2204⟩,⟨Z3224,(R (R Z7371 u37 37) u101 101),Z3224,Z3224⟩⟩,⟨⟨Z743,Z4303,Z743,Z743⟩,⟨(R u96 Z1605 96),Z5508,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2344 u125 125),(R Z6636 u118 118),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,(R (R (R Z7545 u37 37) u101 101) u125 125),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3651,(R (R Z7773 u37 37) u101 101),(R u65 Z231 65)⟩,⟨Z1031,Z4723,Z1031,Z1031⟩,⟨Z1859,Z5855,Z1859,Z1859⟩,⟨Z2673,(R (R Z6874 u118 118) u119 119),Z2673,Z2673⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨(R u96 Z1244 96),Z5061,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z6126 u89 89),Z2083,Z2083⟩,⟨(R Z3050 u115 115),Z7128,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z621,Z4085,Z621,Z621⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2227,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z4363,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5668,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6710 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3439,Z7591,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z277,Z3706,(R Z7796 u125 125),Z277⟩,⟨(R u117 (R u85 Z1088 85) 117),Z4854,(R u117 (R u85 Z1088 85) 117),(R u117 (R u85 Z1088 85) 117)⟩,⟨(R Z1948 u37 37),Z5930,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2796,Z6957,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨(R u10 Z2140 10),(R (R Z6262 u37 37) u101 101),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3092,(R (R (R Z7151 u37 37) u101 101) u125 125),Z3092,Z3092⟩⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,⟨(R u32 Z1521 32),Z5377,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6560,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3327,(R (R Z7466 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4433,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5704,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6782 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R (R Z7692 u89 89) u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7698 u89 89),(R u65 Z20 65)⟩,⟨Z926,Z4459,Z926,Z926⟩,⟨Z1756,Z5727,Z1756,Z1756⟩,⟨(R u112 Z2429 112),Z6790,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z286,Z3733,(R (R Z7801 u37 37) u101 101),Z286⟩,⟨Z1114,Z4902,Z1114,Z1114⟩,⟨(R Z1972 u101 101),Z5960,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6984 u37 37) u89 89) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u10 Z478 10),Z3871,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5133,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u10 Z2151 10),(R Z6276 u118 118),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3103,(R Z7162 u125 125),Z3103,Z3103⟩⟩,⟨⟨Z659,Z4167,Z659,Z659⟩,⟨(R u32 Z1532 32),Z5408,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,(R Z7490 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3536,(R Z7715 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4583,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5752,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6833 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z304,Z3771,(R (R (R Z7817 u37 37) u101 101) u125 125),Z304⟩,⟨(R Z1172 u21 21),Z4953,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6020,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7013 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z3987,Z542,Z542⟩,⟨Z1385,Z5184,Z1385,Z1385⟩,⟨(R Z2186 u74 74),Z6350,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3181,(R (R Z7324 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨(R Z719 u74 74),Z4243,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1576 32),Z5440,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2301,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2301,Z2301⟩,⟨Z3375,(R (R Z7531 u37 37) u101 101),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3618,(R (R Z7746 u37 37) u101 101),(R Z190 u67 67)⟩,⟨Z1017,Z4679,Z1017,Z1017⟩,⟨Z1846,Z5826,Z1846,Z1846⟩,⟨Z2628,(R (R Z6857 u37 37) u101 101),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨(R u32 Z1216 32),Z5021,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6076,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7076,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z569 10),Z4047,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u32 Z1420 32),Z5242,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2210,(R (R Z6417 u37 37) u101 101),Z2210,Z2210⟩,⟨Z3234,(R (R (R Z7376 u37 37) u101 101) u125 125),Z3234,Z3234⟩⟩,⟨⟨Z749,Z4323,Z749,Z749⟩,⟨(R u32 Z1628 32),Z5592,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z6668,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3422,(R Z7556 u125 125),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z251,Z3672,(R Z7778 u119 119),Z251⟩,⟨Z1039,Z4746,Z1039,Z1039⟩,⟨Z1866,Z5862,Z1866,Z1866⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6890 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z379,Z3853,Z379,Z379⟩,⟨(R (R Z1279 u9 9) u57 57),Z5067,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6148,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3067,Z7138,Z3067,Z3067⟩⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,⟨(R u96 Z1458 96),Z5308,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,(R Z6512 u89 89),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7453 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4389,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5684,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6730 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,(R (R Z7605 u37 37) u101 101),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3501,(R Z7703 u89 89),(R u65 Z62 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4477,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5734,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2433 112),(R (R Z6798 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z290,Z3741,(R (R Z7805 u37 37) u101 101),Z290⟩,⟨Z1121,Z4915,Z1121,Z1121⟩,⟨(R Z1976 u118 118),(R Z5986 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2865,(R (R Z6988 u89 89) u119 119),Z2865,Z2865⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3878,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨(R u10 Z2156 10),(R Z6306 u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3115,(R Z7172 u125 125),Z3115,Z3115⟩⟩,⟨⟨Z668,Z4181,Z668,Z668⟩,⟨(R u96 Z1546 96),Z5416,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z6584 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3352,(R Z7496 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z178,Z3557,(R (R Z7724 u89 89) u118 118),Z178⟩,⟨Z992,Z4607,Z992,Z992⟩,⟨Z1820,Z5784,Z1820,Z1820⟩,⟨(R u112 Z2476 112),(R (R Z6838 u89 89) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z314,Z3794,(R Z7842 u125 125),Z314⟩,⟨Z1180,Z4983,Z1180,Z1180⟩,⟨(R Z2028 u119 119),Z6046,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2988,(R Z7017 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z550,Z4011,Z550,Z550⟩,⟨Z1404,Z5189,Z1404,Z1404⟩,⟨Z2192,(R (R Z6369 u37 37) u101 101),Z2192,Z2192⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7354 u37 37) u101 101),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z724,Z4263,Z724,Z724⟩,⟨(R u32 Z1582 32),Z5480,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2317 u37 37),(R (R Z6618 u37 37) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3385,(R Z7538 u125 125),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3639,(R Z7750 u119 119),(R u1 Z195 1)⟩,⟨Z1022,Z4703,Z1022,Z1022⟩,⟨Z1851,Z5834,Z1851,Z1851⟩,⟨Z2648,(R (R Z6861 u37 37) u101 101),Z2648,Z2648⟩⟩,⟨⟨(R Z348 u67 67),Z3828,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1229 96),Z5046,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6092,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,(R (R Z7099 u37 37) u101 101),Z3031,Z3031⟩⟩,⟨⟨Z600,Z4061,Z600,Z600⟩,⟨(R u32 Z1430 32),Z5265,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R (R Z3258 u119 119) u125 125),(R (R Z7394 u119 119) u125 125),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z764,Z4337,Z764,Z764⟩,⟨(R u32 Z1642 32),Z5630,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z6684 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3428,(R Z7578 u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z262,Z3679,(R (R Z7787 u118 118) u119 119),Z262⟩,⟨(R u85 Z1071 85),Z4763,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1870,Z5868,Z1870,Z1870⟩,⟨Z2750,(R (R Z6924 u37 37) u101 101),Z2750,Z2750⟩⟩,⟨⟨Z400,Z3857,Z400,Z400⟩,⟨Z1312,Z5071,Z1312,Z1312⟩,⟨Z2122,Z6164,Z2122,Z2122⟩,⟨Z3077,(R Z7144 u125 125),Z3077,Z3077⟩⟩,⟨⟨(R Z639 u9 9),Z4115,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1485,Z5323,Z1485,Z1485⟩,⟨Z2236,(R Z6528 u89 89),Z2236,Z2236⟩,⟨Z3320,Z7458,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4407,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5693,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3456,(R (R Z7609 u37 37) u101 101),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3510,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R u65 Z68 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4517,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1786 u51 51),Z5742,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2437 112),(R Z6807 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z295,Z3760,(R (R (R Z7809 u37 37) u101 101) u118 118),Z295⟩,⟨(R u85 Z1127 85),Z4924,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1994,(R (R Z5999 u37 37) u101 101),Z1994,Z1994⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6993 u37 37) u101 101),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨Z1371,Z5147,Z1371,Z1371⟩,⟨Z2167,(R (R Z6318 u37 37) u101 101),Z2167,Z2167⟩,⟨(R (R Z3130 u53 53) u57 57),Z7305,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4199,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1557 96),Z5432,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),(R Z6598 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3359,(R Z7515 u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z182,Z3572,(R Z7737 u119 119),Z182⟩,⟨Z1001,Z4619,Z1001,Z1001⟩,⟨Z1828,Z5807,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z6846,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3800,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1191,Z4996,Z1191,Z1191⟩,⟨(R u48 Z2035 48),Z6062,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7057 u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z559 u67 67),Z4023,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1408 u89 89),Z5202,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2200,Z6374,Z2200,Z2200⟩,⟨Z3211,Z7368,Z3211,Z3211⟩⟩,⟨⟨Z740,Z4287,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5503,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2334,(R (R (R Z6626 u37 37) u101 101) u125 125),Z2334,Z2334⟩,⟨Z3395,(R (R (R Z7542 u37 37) u101 101) u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3645,(R (R Z7770 u37 37) u101 101),(R u65 Z221 65)⟩,⟨Z1028,Z4717,Z1028,Z1028⟩,⟨Z1856,Z5849,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),Z6867,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,⟨(R u96 Z1238 96),Z5056,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z6114,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7122 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z616,Z4079,Z616,Z616⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,Z6444,Z2224,Z2224⟩,⟨Z3264,Z7414,Z3264,Z3264⟩⟩,⟨⟨Z771,Z4355,Z771,Z771⟩,⟨(R u96 Z1646 96),Z5652,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R (R Z6698 u119 119) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R (R Z7583 u89 89) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3701,(R (R Z7793 u119 119) u125 125),(R Z270 u2 2)⟩,⟨(R u85 Z1082 85),Z4800,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1941,Z5872,Z1941,Z1941⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6951 u37 37) u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,⟨(R u10 Z1317 10),Z5087,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6250 u89 89),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3082,(R (R (R Z7148 u37 37) u101 101) u119 119),Z3082,Z3082⟩⟩,⟨⟨Z647,Z4131,Z647,Z647⟩,⟨(R (R Z1515 u89 89) u125 125),Z5368,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2240,Z6544,Z2240,Z2240⟩,⟨Z3324,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4423,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6769,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,(R Z7688 u89 89),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3527,(R (R (R (R Z7711 u37 37) u89 89) u101 101) u125 125),Z158⟩,⟨(R (R Z983 u67 67) u81 81),Z4539,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1796,Z5746,Z1796,Z1796⟩,⟨(R u48 Z2463 48),(R Z6829 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z299,Z3764,(R (R (R Z7813 u37 37) u101 101) u119 119),Z299⟩,⟨(R Z1147 u118 118),Z4932,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1998 u37 37),Z6006,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2959,(R (R Z7009 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3975,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2179,(R Z6332 u118 118),Z2179,Z2179⟩,⟨Z3166,(R Z7316 u119 119),Z3166,Z3166⟩⟩,⟨⟨Z695,Z4223,Z695,Z695⟩,⟨(R u96 Z1561 96),Z5436,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),(R (R Z6603 u37 37) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3368,Z7522,Z3368,Z3368⟩⟩⟩,⟨⟨⟨Z186,Z3614,(R (R Z7742 u37 37) u101 101),Z186⟩,⟨Z1009,Z4645,Z1009,Z1009⟩,⟨Z1840,Z5815,Z1840,Z1840⟩,⟨(R u112 Z2484 112),(R Z6851 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z329,Z3817,Z329,Z329⟩,⟨(R u32 Z1209 32),Z5007,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R (R Z6069 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,(R Z7071 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z564 u67 67),Z4035,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1412 u89 89),Z5217,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2205,Z6392,Z2205,Z2205⟩,⟨Z3225,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3225,Z3225⟩⟩,⟨⟨Z745,Z4307,Z745,Z745⟩,⟨(R u96 Z1606 96),Z5561,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z6640 u119 119),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3413,(R Z7548 u119 119),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3654,(R (R Z7774 u37 37) u101 101),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1035,Z4727,Z1035,Z1035⟩,⟨Z1860,Z5856,Z1860,Z1860⟩,⟨Z2674,(R (R Z6877 u118 118) u125 125),Z2674,Z2674⟩⟩,⟨⟨Z359,Z3848,Z359,Z359⟩,⟨(R u96 Z1245 96),Z5062,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z6128 u89 89),Z2084,Z2084⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7129 u37 37) u101 101),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,⟨(R u96 Z1451 96),Z5303,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7441 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z4365,Z775,Z775⟩,⟨(R u96 Z1650 96),Z5671,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6712 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3443,(R (R Z7597 u37 37) u101 101),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z281,Z3710,(R (R Z7797 u37 37) u101 101),Z281⟩,⟨(R u85 (R Z1089 u81 81) 85),Z4875,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1950,(R Z5934 u118 118),Z1950,Z1950⟩,⟨Z2797,(R Z6960 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3866,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1351,Z5101,Z1351,Z1351⟩,⟨(R u10 Z2143 10),(R (R Z6263 u37 37) u101 101),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3093,Z7152,Z3093,Z3093⟩⟩,⟨⟨Z652,Z4151,Z652,Z652⟩,⟨(R u32 Z1522 32),Z5381,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6564,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3328,(R (R (R Z7467 u37 37) u101 101) u125 125),Z3328,Z3328⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4435,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5706,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2409 48),Z6783,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R (R Z7693 u89 89) u119 119),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R (R Z7700 u89 89) u118 118),(R u65 Z21 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4463,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5730,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2430 112),Z6791,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z287,Z3735,(R (R (R Z7802 u37 37) u101 101) u125 125),Z287⟩,⟨Z1115,Z4903,Z1115,Z1115⟩,⟨(R (R Z1973 u101 101) u118 118),Z5968,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6985 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3874,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5137,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2153,Z6284,Z2153,Z2153⟩,⟨Z3104,(R (R Z7163 u118 118) u119 119),Z3104,Z3104⟩⟩,⟨⟨Z665,Z4171,Z665,Z665⟩,⟨(R u32 Z1533 32),Z5409,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6576,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3540,(R Z7716 u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨Z989,Z4587,Z989,Z989⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5760,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z308,Z3773,(R Z7819 u119 119),Z308⟩,⟨Z1173,Z4959,Z1173,Z1173⟩,⟨(R Z2025 u101 101),(R Z6026 u125 125),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7014 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z3989,Z544,Z544⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R Z2187 u74 74),(R Z6358 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3182,(R Z7344 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R Z720 u74 74),Z4247,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1577 32),Z5442,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2307,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2307,Z2307⟩,⟨Z3378,Z7532,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3619,(R (R (R Z7747 u37 37) u101 101) u125 125),(R Z191 u67 67)⟩,⟨Z1018,Z4683,Z1018,Z1018⟩,⟨Z1847,Z5827,Z1847,Z1847⟩,⟨Z2645,(R (R (R Z6858 u37 37) u101 101) u118 118),Z2645,Z2645⟩⟩,⟨⟨Z342,Z3824,Z342,Z342⟩,⟨(R u32 Z1218 32),Z5028,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6080,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7081 u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4051,Z573,Z573⟩,⟨(R u32 Z1424 32),Z5253,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2211,(R (R Z6418 u37 37) u101 101),Z2211,Z2211⟩,⟨Z3235,Z7381,Z3235,Z3235⟩⟩,⟨⟨Z761,Z4325,Z761,Z761⟩,⟨(R u32 Z1629 32),Z5597,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6670 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3424,(R Z7562 u119 119),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z256,Z3674,Z7780,Z256⟩,⟨Z1040,Z4750,Z1040,Z1040⟩,⟨Z1867,Z5863,Z1867,Z1867⟩,⟨(R Z2680 u114 114),(R (R Z6893 u37 37) u101 101),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨(R (R Z1280 u9 9) u57 57),Z5068,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2110,(R Z6152 u118 118),Z2110,Z2110⟩,⟨Z3073,Z7139,Z3073,Z3073⟩⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,⟨Z1466,Z5309,Z1466,Z1466⟩,⟨Z2233,(R (R Z6516 u89 89) u118 118),Z2233,Z2233⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4395,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5685,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6733,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,(R (R Z7606 u37 37) u101 101),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3503,(R (R Z7704 u89 89) u125 125),(R u65 Z64 65)⟩,⟨Z936,Z4503,Z936,Z936⟩,⟨(R (R Z1763 u97 97) u114 114),Z5738,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z6802 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z291,Z3756,(R (R Z7806 u37 37) u101 101),Z291⟩,⟨(R u85 Z1122 85),Z4916,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨Z2866,(R Z6989 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2157,Z6311,Z2157,Z2157⟩,⟨Z3121,Z7294,Z3121,Z3121⟩⟩,⟨⟨Z669,Z4183,Z669,Z669⟩,⟨(R u96 Z1548 96),Z5417,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z6588 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3353,Z7498,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z179,Z3559,(R (R (R Z7726 u89 89) u118 118) u125 125),Z179⟩,⟨Z993,Z4613,Z993,Z993⟩,⟨Z1821,Z5785,Z1821,Z1821⟩,⟨(R u112 Z2477 112),(R (R Z6840 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z315,Z3795,Z315,Z315⟩,⟨(R u85 Z1185 85),Z4985,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6048,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2991,(R (R Z7027 u118 118) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4013,Z551,Z551⟩,⟨Z1405,Z5191,Z1405,Z1405⟩,⟨Z2193,(R (R Z6370 u37 37) u101 101),Z2193,Z2193⟩,⟨(R Z3207 u125 125),Z7356,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z735,Z4275,Z735,Z735⟩,⟨(R u96 Z1599 96),Z5493,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,(R (R Z6620 u37 37) u101 101),Z2318,Z2318⟩,⟨Z3392,(R (R Z7539 u37 37) u101 101),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3641,Z7752,(R u1 Z199 1)⟩,⟨Z1024,Z4711,Z1024,Z1024⟩,⟨Z1852,Z5836,Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6862 u37 37) u101 101) u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3829,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1232 96),Z5052,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6096,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,(R Z7118 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R Z612 u74 74),Z4067,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1431 32),Z5266,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,(R Z6432 u118 118),Z2218,Z2218⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7397 u125 125),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z765,Z4341,Z765,Z765⟩,⟨(R u96 Z1643 96),Z5638,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R (R Z6686 u118 118) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3430,(R (R (R Z7580 u37 37) u89 89) u101 101),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z263,Z3684,(R Z7789 u118 118),Z263⟩,⟨(R u117 (R u85 Z1072 85) 117),Z4764,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1924,Z5869,Z1924,Z1924⟩,⟨Z2754,(R (R Z6938 u37 37) u101 101),Z2754,Z2754⟩⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,⟨(R u10 Z1313 10),Z5072,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6168 u125 125),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3078,(R (R Z7145 u37 37) u101 101),Z3078,Z3078⟩⟩,⟨⟨(R Z643 u9 9),Z4119,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1490 u21 21),Z5357,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2237,Z6536,Z2237,Z2237⟩,⟨Z3321,Z7459,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4411,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2402 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R (R Z7610 u37 37) u101 101),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3512,(R (R (R (R Z7708 u37 37) u89 89) u101 101) u119 119),(R u65 Z71 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4531,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5743,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),Z6808,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z296,Z3761,(R (R (R Z7810 u37 37) u101 101) u118 118),Z296⟩,⟨(R u85 Z1129 85),Z4926,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1995,(R (R Z6000 u37 37) u101 101),Z1995,Z1995⟩,⟨(R Z2892 u118 118),(R (R Z7001 u37 37) u101 101),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨Z1372,Z5152,Z1372,Z1372⟩,⟨Z2168,(R (R Z6319 u37 37) u101 101),Z2168,Z2168⟩,⟨(R (R Z3131 u53 53) u57 57),Z7310,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4207,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1558 96),Z5433,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R Z6600 u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3361,(R Z7516 u89 89),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z183,Z3595,Z7739,Z183⟩,⟨Z1003,Z4633,Z1003,Z1003⟩,⟨Z1831,Z5811,Z1831,Z1831⟩,⟨(R u112 Z2481 112),(R (R Z6848 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3810,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1199 u119 119),Z4999,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2038 48),Z6063,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7059,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z560 u67 67),Z4027,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1409 u89 89),Z5203,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2202,Z6378,Z2202,Z2202⟩,⟨Z3222,(R Z7369 u125 125),Z3222,Z3222⟩⟩,⟨⟨Z741,Z4291,Z741,Z741⟩,⟨(R u96 Z1603 96),Z5504,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R (R Z6628 u37 37) u101 101) u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3397,(R (R Z7543 u37 37) u101 101),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3647,(R (R (R Z7771 u37 37) u101 101) u118 118),(R u65 Z225 65)⟩,⟨Z1029,Z4719,Z1029,Z1029⟩,⟨Z1857,Z5852,Z1857,Z1857⟩,⟨Z2671,(R Z6870 u119 119),Z2671,Z2671⟩⟩,⟨⟨Z354,Z3842,Z354,Z354⟩,⟨(R u96 Z1241 96),Z5058,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z6116,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3048 u121 121),(R (R Z7123 u89 89) u118 118),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4081,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1445 96),Z5284,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,(R Z6448 u125 125),Z2225,Z2225⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7415 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z4357,Z772,Z772⟩,⟨(R u96 Z1647 96),Z5658,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R (R Z6700 u119 119) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,Z7588,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3703,Z7794,(R Z272 u2 2)⟩,⟨(R u117 (R u85 Z1083 85) 117),Z4812,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨Z1943,(R (R Z5922 u37 37) u101 101),Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),Z6953,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1326 10),Z5089,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6252 u89 89),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3086,(R (R Z7149 u37 37) u101 101),Z3086,Z3086⟩⟩,⟨⟨Z648,Z4135,Z648,Z648⟩,⟨Z1519,Z5369,Z1519,Z1519⟩,⟨Z2241,Z6548,Z2241,Z2241⟩,⟨Z3325,(R (R (R Z7464 u37 37) u101 101) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z883,Z4427,Z883,Z883⟩,⟨Z1723,Z5702,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R (R Z6771 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3528,(R Z7712 u89 89),Z159⟩,⟨(R (R Z984 u81 81) u115 115),Z4543,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5747,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6830 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z300,Z3765,(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),Z300⟩,⟨Z1148,Z4939,Z1148,Z1148⟩,⟨(R Z1999 u37 37),Z6008,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2962,(R (R Z7010 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3977,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨Z2183,Z6340,Z2183,Z2183⟩,⟨Z3167,(R Z7319 u125 125),Z3167,Z3167⟩⟩,⟨⟨Z706,Z4231,Z706,Z706⟩,⟨Z1570,Z5437,Z1570,Z1570⟩,⟨(R u112 Z2286 112),(R (R Z6604 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3370,(R (R Z7523 u37 37) u101 101),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z187,Z3615,(R (R (R Z7743 u37 37) u101 101) u118 118),Z187⟩,⟨Z1014,Z4663,Z1014,Z1014⟩,⟨Z1843,Z5816,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6854,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z334,Z3818,Z334,Z334⟩,⟨(R u32 Z1210 32),Z5013,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,Z7072,Z3006,Z3006⟩⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,⟨(R u32 Z1414 32),Z5235,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2207,(R Z6406 u89 89),Z2207,Z2207⟩,⟨Z3226,(R (R (R Z7373 u37 37) u101 101) u119 119),Z3226,Z3226⟩⟩,⟨⟨Z746,Z4311,Z746,Z746⟩,⟨(R u96 Z1607 96),Z5576,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6648,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3417,Z7550,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3656,(R (R (R Z7775 u37 37) u101 101) u125 125),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1036,Z4731,Z1036,Z1036⟩,⟨Z1863,Z5858,Z1863,Z1863⟩,⟨(R (R Z2675 u114 114) u115 115),Z6881,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z375,Z3849,Z375,Z375⟩,⟨(R u96 Z1247 96),Z5063,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2105 u9 9),Z6136,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3052,Z7131,Z3052,Z3052⟩⟩,⟨⟨Z626,Z4091,Z626,Z626⟩,⟨(R u96 Z1452 96),Z5304,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7444,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z4371,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5679,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z6722,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3445,Z7598,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z282,Z3716,(R (R (R Z7798 u37 37) u101 101) u118 118),Z282⟩,⟨Z1095,Z4893,Z1095,Z1095⟩,⟨Z1963,Z5942,Z1963,Z1963⟩,⟨Z2807,Z6962,Z2807,Z2807⟩⟩,⟨⟨(R u10 Z471 10),Z3868,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5116,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2144,(R (R Z6264 u37 37) u101 101),Z2144,Z2144⟩,⟨Z3094,(R Z7153 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,⟨(R u32 Z1523 32),Z5389,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,Z7472,Z3331,Z3331⟩⟩,⟨⟨Z920,Z4439,Z920,Z920⟩,⟨Z1749,Z5707,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6784,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3489,(R Z7695 u89 89),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42262 ok42262)
