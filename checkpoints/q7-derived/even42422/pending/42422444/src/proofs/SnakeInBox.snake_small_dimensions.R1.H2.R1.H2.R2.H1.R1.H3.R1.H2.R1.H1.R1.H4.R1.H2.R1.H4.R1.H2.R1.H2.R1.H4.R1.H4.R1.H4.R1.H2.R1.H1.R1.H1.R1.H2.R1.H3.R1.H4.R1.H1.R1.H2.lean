import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s37341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 7748515307749944885286) (lf 90117)) (node (lf 59927477723149) (lf 8043618178033072422952) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047159881) (lf 141297311399958) (lf 7047159881) (lf 7047159881)) (node (lf 68727060930605) (lf 90169483821092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980976582788) (lf 1080943082922598416) (lf 891820485607211076) (lf 7527046286980976582788)) (node (lf 64325524299813) (lf 9298140896832749518900) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 91266713174049) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 7305604289999667413014) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 1135039055815114787) (lf 12416393367) (lf 12416393367)) (node (lf 3825541145) (lf 8043735291414593568844) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 17247977582) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 1098960780236013590) (lf 3187075) (lf 3187075))) (node (node (lf 1319065) (lf 8043591149838238384156) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 801729253753634828) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 7305712370893166362636) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 84670583504922) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1351813) (lf 3178861) (lf 945847188595556390) (lf 1351813)) (node (lf 1360121175547961382) (lf 9372062974519473537064) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6107537419) (lf 891801247240732698) (lf 6107537419) (lf 6107537419)) (node (lf 62129856946281) (lf 891810592284262450) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090458612408332) (lf 981877083783626787) (lf 1098986069406154820) (lf 10035389090458612408332)) (node (lf 134702591025317) (lf 9371873831031705026614) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 97867340283954) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 9002749780780306956310) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073885339) (lf 8043537100045640073232) (lf 120409073885339) (lf 120409073885339)) (node (lf 67623924949019) (lf 9298122896727891165262) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 1098956383800164364) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 6567788572444494970906) (lf 3178761) (lf 3178761))) (node (node (lf 810742502202318980) (lf 8043735265026314502172) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548449) (lf 88520753528854) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 891789699281633292) (lf 14967070879) (lf 14967070879)) (node (lf 3473719) (lf 747687706284572708) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899282961) (lf 3277173) (lf 7305793456577180106802) (lf 4899282961)) (node (lf 3288703017) (lf 9150666019036560490540) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 747687708901818404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675407239156768852) (lf 945864782929084486) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295670917) (lf 1144009971319816227) (lf 9076897078030818508882) (lf 14295670917)) (node (lf 65424633159703) (lf 8855337977568157040698) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 141300398506052) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792886373586534460) (lf 8560090973405255712790) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186381) (lf 8043492068447412797464) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 9150566962934502342742) (lf 8389107771) (lf 8389107771)) (node (lf 8255152219) (lf 6125012663782550487052) (lf 8255152219) (lf 8255152219)) (node (lf 3424537) (lf 9002812833374113513498) (lf 3424537) (lf 3424537))) (node (node (lf 95668787273862) (lf 9371765731446508404766) (lf 95668787273862) (lf 95668787273862)) (node (lf 1459212463857246212) (lf 141300398669892) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105567) (lf 1107962482335334412) (lf 2105567) (lf 2105567)) (node (lf 3227973) (lf 9076680879959936892964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 945853785531105330) (lf 42334217805837)) (node (lf 1466419) (lf 8043708253324154880046) (lf 1466419) (lf 1466419)) (node (lf 122059751022790) (lf 1157560355171254308) (lf 122059751022790) (lf 122059751022790)) (node (lf 66528440148023) (lf 1108013061212389480) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171548823) (lf 1117004865827602467) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 8855419042361449857082) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 115459526443090) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711701987074490430) (lf 891795196973989910) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014032031887) (lf 6641539521041959993372) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091037) (lf 9372081028500401651824) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 738667311950757900) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 9076689881661633511450) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289445) (lf 9298140884738121613342) (lf 128104984289445) (lf 128104984289445)) (node (lf 118211393167559) (lf 725164212468531222) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 801725405597155354) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 1107975676206350372) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 9002893904764476096550) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 8043681228427855724584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 1157560354231730198) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639378441600868396) (lf 90169483935780) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 96217938927759) (lf 1143997876691820568) (lf 8560235113882099269700) (lf 96217938927759)) (node (lf 11363716797751741530148) (lf 8043618185729653817398) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948557) (lf 141298385141798) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 693636813369327638) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 1144052852273938467) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 8855419052257054507084) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 141303753949302) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 1098960780638715926) (lf 3252619) (lf 3252619))) (node (node (lf 417827) (lf 7379535384781250838556) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 891801246301208588) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 801717706868277260) (lf 6376087631) (lf 6376087631)) (node (lf 3457327) (lf 9076897047244492931098) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 1044926380397887526) (lf 11208351879)) (node (lf 11879702671) (lf 8043618180232095678508) (lf 11879702671) (lf 11879702671)) (node (lf 181425459003402) (lf 1157540563290570778) (lf 181425459003402) (lf 181425459003402)) (node (lf 111225898279995991998988336) (lf 97866065231922) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 792721505079378060) (lf 927836086473162787) (lf 1098987168515080262) (lf 792721505079378060)) (node (lf 16443154597) (lf 9150548930943806783542) (lf 16443154597) (lf 16443154597)) (node (lf 14631485651) (lf 1157560356110778418) (lf 14631485651) (lf 14631485651)) (node (lf 1702429936701104186) (lf 7231871356900223533078) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 981886983952629915) (lf 8043618164838932889616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107379) (lf 9298140911126400680014) (lf 12685107379) (lf 12685107379)) (node (lf 8120901657) (lf 6051207673089068548108) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 8560036932408750424090) (lf 3178765) (lf 3178765))) (node (node (lf 98967590576260) (lf 9298140883638609985564) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105529) (lf 90170759168036) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 8560235083095773691916) (lf 17114587343) (lf 17114587343)) (node (lf 3506491) (lf 8560090981101837107236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188989886728962052) (lf 3277175) (lf 882803390882021426) (lf 1188989886728962052)) (node (lf 7583703081) (lf 7896026214343152943150) (lf 7583703081) (lf 7583703081)) (node (lf 114362968211596) (lf 882795697723179044) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104933028053) (lf 1098987170259959878) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313385092) (lf 1135007169977434147) (lf 134148606820462) (lf 116560313385092)) (node (lf 93696104730989123407757334) (lf 9371864826031473524794) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 1157552660871446598) (lf 16443416787) (lf 16443416787)) (node (lf 140754468700348) (lf 801723205231722518) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 8117414157133615939724) (lf 8043537104443686584344) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9298239994716249522262) (lf 4094009373) (lf 4094009373)) (node (lf 6107586587) (lf 7748326142271943819276) (lf 6107586587) (lf 6107586587)) (node (lf 3277083) (lf 7748515301152875118618) (lf 3277083) (lf 3277083))) (node (node (lf 2751782949) (lf 9371783745845017919518) (lf 2751782949) (lf 2751782949)) (node (lf 116561924391109) (lf 141301338194002) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105565) (lf 801723206573899798) (lf 2105565) (lf 2105565)) (node (lf 3162439) (lf 891802893555384356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95117487743109) (lf 3506557) (lf 945853786470629426) (lf 95117487743109)) (node (lf 1378133375436873762) (lf 9150548926545760272430) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 999913480378695822) (lf 1157522971909570598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1684412239320891446) (lf 135249460641900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985488007) (lf 981897974504865827) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 9150666026733141884986) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1157559260223012968) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754602934462) (lf 945838392368316438) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 7010483411371519295630) (lf 7526983236581629083676) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 17247862817) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 738667312890281996) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 945840591525789722) (lf 3326245) (lf 3326245))) (node (node (lf 1044931881915957412) (lf 9372080983420424912926) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 117661570236615) (lf 801729254424723478) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621357445551554600) (lf 1044919785475604506) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162451) (lf 90168141660196) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 303109) (lf 3228003) (lf 8560181054193896308774) (lf 303109)) (node (lf 11611185293) (lf 8855364989270316662824) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769540) (lf 738678859909857306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574767) (lf 945847190743040038) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 981870486713819164) (lf 1044942872938086468) (lf 113811198828687)) (node (lf 134702591025331) (lf 9371846809433940754486) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 141298385240102) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456441) (lf 6125057705276382412822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029725442059) (lf 6715317483540607893520) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416622745) (lf 9298239989218691383372) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 747675612864626700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 7305649328194964455450) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 9297996768450533867548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788214909369626001440) (lf 88520082161676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 7305793435686459179020) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 7231871364596804927524) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 1098969576329019430) (lf 13356032135)) (node (lf 12819226767) (lf 7896134299634698403884) (lf 12819226767) (lf 12819226767)) (node (lf 7315529805) (lf 88521021702170) (lf 7315529805) (lf 7315529805)) (node (lf 140753663492272) (lf 891820487888912452) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 12147990681) (lf 837765192095219747) (lf 1044950569519480914) (lf 12147990681)) (node (lf 31339772698647) (lf 9150566945342316298294) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995625029) (lf 891820487016497220) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727732084845) (lf 747680008763654166) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478020867438799962124) (lf 9372026932528314974224) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105015911276699) (lf 9372026966613175435342) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 7305586270103599759372) (lf 14564384921) (lf 14564384921)) (node (lf 3440913) (lf 9076545766473557393434) (lf 3440913) (lf 3440913))) (node (node (lf 1324087979945549858) (lf 9372080982320913285148) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 9445588753034933305504) (lf 91268995620902) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 9076743917160580661260) (lf 761945) (lf 761945)) (node (lf 3408193) (lf 9076599815166644076580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3449251) (lf 7748524321546269409330) (lf 1155085)) (node (lf 11879702673) (lf 7600959373956556062766) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 945846087204503585) (lf 1695823) (lf 1695823)) (node (lf 138555110105300) (lf 115458251259986) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 47830836387863) (lf 1080966172666970147) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 9298086856935755857978) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 1157559257941311558) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243728991) (lf 882787997585014806) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52231030431771) (lf 9371846792941266337816) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 9150666044325327929434) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 9002704739286475030540) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 9002893898167406329882) (lf 3440925) (lf 3440925))) (node (node (lf 7046766631) (lf 9298077834343338311710) (lf 7046766631) (lf 7046766631)) (node (lf 116561924366468) (lf 10805690478) (lf 116561924366468) (lf 116561924366468)) (node (lf 1777825) (lf 1044917586452348950) (lf 1777825) (lf 1777825)) (node (lf 3293511) (lf 8560235096289913225252) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 97863917731890) (lf 112711552868493)) (node (lf 12215287987) (lf 9150666020136072118318) (lf 12215287987) (lf 12215287987)) (node (lf 5436465225) (lf 1157532867514368038) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 9530458222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963857191877664902) (lf 981902372551442467) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515577) (lf 9150512912042392404040) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 17247879276) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056893) (lf 945838393307840534) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843072142) (lf 8855148809891132719132) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 88520216641548) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 7748380185467472363532) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 1044919783193903130) (lf 3309863) (lf 3309863))) (node (node (lf 12550791341) (lf 9150368779262130241576) (lf 12550791341) (lf 12550791341)) (node (lf 1646665) (lf 882787998994300950) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 1107970180258906138) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293523) (lf 7748434242956652068902) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 4630814725) (lf 3178857) (lf 9076689888258703278118) (lf 4630814725)) (node (lf 846773498580074636) (lf 9150566937645734903848) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044953874766045382) (lf 801725404724740122) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1648386740367253550) (lf 1098969578073915430) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 927837191354318991) (lf 981871586225446942) (lf 107760327688260) (lf 927837191354318991)) (node (lf 12148170917) (lf 7896134305132256542774) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846528083) (lf 945853783786012705) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445854497302812229816) (lf 7748371183765775745046) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426366930954) (lf 6198817656675055681552) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16711622809) (lf 9372081008709192351820) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 945833996469288972) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 738675008666370074) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 1157559254048997388) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 9076680866765797359628) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 747687705345048612) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899151877) (lf 3482023) (lf 91267653287974) (lf 4899151877)) (node (lf 3288719405) (lf 8043744281021662281772) (lf 3288719405) (lf 3288719405)) (node (lf 7315628109) (lf 1157560354500165658) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867093) (lf 107761669881924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670937) (lf 981880382318559267) (lf 1108000964973789266) (lf 14295670937)) (node (lf 65424633258023) (lf 9298276005921082507318) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230532) (lf 141300398407748) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329366109) (lf 747680009703178262) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958028) (lf 6862891440528599253016) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548349) (lf 9298140914424935563348) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 9002686724887965515788) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 7748434236359582302234) (lf 3277079) (lf 3277079))) (node (node (lf 100616656707719) (lf 6862963501421172195358) (lf 100616656707719) (lf 100616656707719)) (node (lf 1459212463857270853) (lf 141299190710322) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 76973196804108) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 3195259) (lf 9002902918560800620594) (lf 24740957921293)) (node (lf 16174686381) (lf 8043699246124900122670) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 90167335747617) (lf 7449862223) (lf 7449862223)) (node (lf 1135043461982617780) (lf 115458251374674) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1252047979033067543) (lf 1135017065582231587) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135802505322675) (lf 8043744288718243676218) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 141301337915474) (lf 1761367) (lf 1761367)) (node (lf 69826975227999) (lf 882787998524538902) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10551960982613844549654) (lf 9372026936926361485336) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12685058205) (lf 9372063002007264231514) (lf 12685058205) (lf 12685058205)) (node (lf 122060556427418) (lf 6567779557548658819084) (lf 122060556427418) (lf 122060556427418)) (node (lf 3408159) (lf 8560181047596826542106) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335525) (lf 8043735266125826129950) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 135250735906934) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2900002) (lf 1107967981235650582) (lf 2900002) (lf 2900002)) (node (lf 3244363) (lf 9076743930354720194596) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918820095555379332) (lf 702640709056036880) (lf 1107983372787761202) (lf 918820095555379332)) (node (lf 31339638579237) (lf 8043618184630142189620) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 1157533967026012198) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371592886) (lf 6051225692985136201750) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1253401) (lf 1080983764853276707) (lf 1253401) (lf 1253401)) (node (lf 8120639543) (lf 9372026963314640552008) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 17247977580) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105597) (lf 82470754942998) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 6862945485923151052828) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 738678858970333196) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 9002758782482003574796) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 1044919784133427226) (lf 3375405) (lf 3375405))) (node (node (lf 12483674284) (lf 8855256902879259574312) (lf 12483674284) (lf 12483674284)) (node (lf 7047028807) (lf 1044923634303172630) (lf 7047028807) (lf 7047028807)) (node (lf 131957033337000) (lf 882795696448110628) (lf 131957033337000) (lf 131957033337000)) (node (lf 3359063) (lf 9002812839971183280166) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 8560172046994641551398) (lf 286725)) (node (lf 11068316686594672459788) (lf 8855274917277769089064) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912455614661) (lf 1098966829831716886) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 90169483837476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 1134986279256350736) (lf 9002902928456405270596) (lf 87420906365063)) (node (lf 11363464596172608782372) (lf 9371927873127721943092) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948559) (lf 91270270517286) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 7748326147769501958166) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563877015) (lf 1144046255204073507) (lf 14563877015) (lf 14563877015)) (node (lf 8120639529) (lf 9371900864724097204300) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 1157560360539963508) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 1107967979624972310) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 7527091322972686172188) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 801717708143345676) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 7748434228663000907788) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 1098962979259269146) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1613957) (lf 3244397) (lf 9002956955159259398182) (lf 1613957)) (node (lf 11142328850567662002214) (lf 9372080988917983051816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107553803) (lf 1157533966220705818) (lf 6107553803) (lf 6107553803)) (node (lf 62129856946257) (lf 945853787812806706) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015053) (lf 1080956277062172707) (lf 945864780781600838) (lf 97316511015053)) (node (lf 16443187381) (lf 9371900852629469298742) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 141299190431794) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727731871803) (lf 9076536757075279380502) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073901723) (lf 8043555114444149587984) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584834534455804051482) (lf 9371909873022863589454) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 1107963583054921740) (lf 5973385241) (lf 5973385241)) (node (lf 3211529) (lf 7231871359099246788634) (lf 3211529) (lf 3211529))) (node (node (lf 98967590600869) (lf 8855401011470265925660) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 141297311662102) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 9002902897670079692812) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 7231925407792333471780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899282969) (lf 3309941) (lf 7748515314347014651954) (lf 4899282969)) (node (lf 3288702993) (lf 9298239971626505338924) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 747687706754334756) (lf 121509793800333) (lf 121509793800333)) (node (lf 1675407239156768820) (lf 1044943974731415622) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 98966516727940) (lf 918833285130780707) (lf 127551537004648) (lf 98966516727940)) (node (lf 93694038668630720082395158) (lf 8043699252721969889338) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804051) (lf 945864778902454305) (lf 14832804051) (lf 14832804051)) (node (lf 140754468896988) (lf 801723204292198422) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 121506572230797) (lf 6715371531134182948888) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 9298140915524447191126) (lf 4094074925) (lf 4094074925)) (node (lf 6376087635) (lf 6567734521552385032204) (lf 6376087635) (lf 6376087635)) (node (lf 3490073) (lf 9076599809669085937690) (lf 3490073) (lf 3490073))) (node (node (lf 100066833784966) (lf 8043618172535514284062) (lf 100066833784966) (lf 100066833784966)) (node (lf 117111747322053) (lf 108862456840262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 693636815516811286) (lf 1826977) (lf 1826977)) (node (lf 3260741) (lf 882795695105933348) (lf 3260741) (lf 3260741)))) (node (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 945853785665323058) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 9150512897748741242926) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378695822) (lf 90170759004196) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826975031351) (lf 127552879280232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834823) (lf 1135019264605519907) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 9150566947541339553850) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 141301338030162) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310257855) (lf 9002902903167637831702) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076303) (lf 6715326497336932417564) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 9372081032898448162936) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 738667312084975628) (lf 8389369947) (lf 8389369947)) (node (lf 3227941) (lf 891797396802551834) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160357) (lf 9371927861033094037534) (lf 128105521160357) (lf 128105521160357)) (node (lf 113812943986823) (lf 1157509776696098838) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 882790198889971738) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 90168141643812) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1097860) (lf 3539297) (lf 9076680881059448520742) (lf 1097860)) (node (lf 11879686309) (lf 9371846801737359360040) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906183) (lf 88520753365014) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639371844329504812) (lf 801732002666922022) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113811198713999) (lf 774704900767768604) (lf 945863681135755332) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 9297996782744185028662) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 1157559255793827878) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 9002704744784033169430) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 32437673631771) (lf 6198790635077291409424) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639129) (lf 9298140910026889052236) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 675618018826567692) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260675) (lf 6125057707475405668378) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 8043618171436002656284) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 945844441829752844) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 9002812825677532119052) (lf 8523604059) (lf 8523604059)) (node (lf 3506479) (lf 1098962979661971482) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 9003056034351061729318) (lf 13355835527)) (node (lf 97318524477583) (lf 8043699245025388494892) (lf 97318524477583) (lf 97318524477583)) (node (lf 181425459019786) (lf 1157552657918656538) (lf 181425459019786) (lf 181425459019786)) (node (lf 111225898279995991730552880) (lf 1098976175143682098) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936845490254913678) (lf 981879282806915107) (lf 108859839332422) (lf 936845490254913678)) (node (lf 9002857885867424759972) (lf 9298122883533751631926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 141299190546482) (lf 1744981) (lf 1744981)) (node (lf 1702428837122097210) (lf 7305658333195195957270) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119859250954395) (lf 9371864802941729341456) (lf 119859250954395) (lf 119859250954395)) (node (lf 103916399648923) (lf 9371927887421373104206) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 6124994649384040972300) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 747682207786909722) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 9371927859933582409756) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 90169483993124) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 945832894810177548) (lf 14966972575) (lf 14966972575)) (node (lf 3522875) (lf 801730900873592868) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812045835) (lf 3309943) (lf 9002893911361545863218) (lf 1812045835)) (node (lf 7583703057) (lf 9150404811357684154414) (lf 7583703057) (lf 7583703057)) (node (lf 120960239378572) (lf 882795695575695396) (lf 120960239378572) (lf 120960239378572)) (node (lf 139104933028021) (lf 1107994369514717254) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 116560313417860) (lf 1144014369366392867) (lf 116560313417860) (lf 116560313417860)) (node (lf 101717107957927) (lf 7896134307331279798330) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 108862456561734) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609204125884) (lf 7305793441184017317910) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1302559) (lf 9371702677753190219800) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9372026971011221946454) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 8559982881516640485388) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293467) (lf 8560172040397571784730) (lf 3293467) (lf 3293467))) (node (node (lf 57727112241189) (lf 8043681222930297585694) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965060) (lf 141302814589032) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810593) (lf 882787999866716182) (lf 1810593) (lf 1810593)) (node (lf 3211591) (lf 9002902910864219226148) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112709673787525) (lf 3539325) (lf 1044932977467654194) (lf 112709673787525)) (node (lf 102816619602099) (lf 9371909855430677545006) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059683840142) (lf 882796790993436705) (lf 122059683840142) (lf 122059683840142)) (node (lf 1684415537855774774) (lf 9530458220) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118209782210711) (lf 1080977167783411747) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 9298239979323086733370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 1157560359734657128) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153061708849987774) (lf 945838392502534166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191075032088930599054) (lf 7822131141761518780444) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309039) (lf 141303619682337) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 6567788564747913576460) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 9002956948562189631514) (lf 3162407) (lf 3162407))) (node (node (lf 1044936279962468516) (lf 8855211866882985787432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 113263121064070) (lf 1157522970835828758) (lf 113263121064070) (lf 113263121064070)) (node (lf 1621361843598065704) (lf 84671925682202) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195219) (lf 1107975676474867748) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 565253) (lf 3260771) (lf 891803992932794406) (lf 565253)) (node (lf 12684992653) (lf 9150512894450206359592) (lf 12684992653) (lf 12684992653)) (node (lf 972891882211819716) (lf 738675009941438490) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856700463) (lf 1044926382545371174) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206245908614) (lf 1080949679992365084) (lf 107759522381892) (lf 783713206245908614)) (node (lf 103915996995749) (lf 9150503894947532996662) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855378520966094717072) (lf 882803394304573490) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641238745) (lf 6567779563046216957974) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738724379) (lf 6862891436130552741904) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 9372026965513663807564) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 801718808393170956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326211) (lf 7748371185964799000602) (lf 3326211) (lf 3326211))) (node (node (lf 10773096719422698307588) (lf 9371783744745506291740) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564861) (lf 141296640294924) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7748515293456293724172) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 7305658340891777351716) (lf 3309875) (lf 3309875)))) (node (node (node (lf 891803995751956615) (lf 3408241) (lf 91267653271590) (lf 891803995751956615)) (node (lf 105015105872015) (lf 8855364991469339918380) (lf 105015105872015) (lf 105015105872015)) (node (lf 6241755205) (lf 141297579835418) (lf 6241755205) (lf 6241755205)) (node (lf 140753663295664) (lf 945863683417456708) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14295474329) (lf 918829986595848227) (lf 1044950569653698642) (lf 14295474329)) (node (lf 65424767508519) (lf 9298140897932261146678) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045651) (lf 1157540566109143108) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727732084829) (lf 747680008897871894) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10478164982626875817996) (lf 9372080975723843518480) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819325083) (lf 9372062995410194464846) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 7748308127873434304524) (lf 14564368585) (lf 14564368585)) (node (lf 3457297) (lf 747682208726433818) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348203042) (lf 6715371534432717832222) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1613893) (lf 141298385403942) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 945832895749701644) (lf 761937) (lf 761937)) (node (lf 3440961) (lf 801730901813116964) (lf 3440961) (lf 3440961)))) (node (node (node (lf 24740152582155) (lf 3506553) (lf 8560181060790966075442) (lf 24740152582155)) (node (lf 16174686383) (lf 8855337970971087274030) (lf 16174686383) (lf 16174686383)) (node (lf 5436465223) (lf 945846090358997028) (lf 5436465223) (lf 5436465223)) (node (lf 138555110105268) (lf 115458251276370) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 47832447000599) (lf 1135009369000722467) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 9371873833230728282170) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 1157560357452955718) (lf 14832804037) (lf 14832804037)) (node (lf 69827243728959) (lf 882787997719232534) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 52231030431767) (lf 8043699234030272217112) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107357) (lf 9298239996915272777818) (lf 12685107357) (lf 12685107357)) (node (lf 122060556427474) (lf 9076491715581447454732) (lf 122060556427474) (lf 122060556427474)) (node (lf 3473693) (lf 9076680874462378754074) (lf 3473693) (lf 3473693))) (node (node (lf 7046766629) (lf 9371864810638310735902) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 17248141422) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 82472902426646) (lf 2105553) (lf 2105553)) (node (lf 3342663) (lf 945846088949710884) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552835717) (lf 3473791) (lf 1098976173398786098) (lf 112711552835717)) (node (lf 12483723443) (lf 9372062977818008420398) (lf 12483723443) (lf 12483723443)) (node (lf 5436465169) (lf 891803990382395425) (lf 5436465169) (lf 5436465169)) (node (lf 140204310192311) (lf 1108019658282156148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419859607) (lf 1080981565829988387) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655861) (lf 9371873840927309676616) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 141303619682412) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056889) (lf 1044917584304865302) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 9150296715071022415900) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 141296774774796) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 8560036924712169029644) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 1044919783328120858) (lf 3326247) (lf 3326247))) (node (node (lf 1433773) (lf 7379517376979811090472) (lf 1433773) (lf 1433773)) (node (lf 57729259987013) (lf 1157533965952270358) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 84671925796890) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342675) (lf 8560090982201348735014) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1155205) (lf 3211625) (lf 891803993872318502) (lf 1155205)) (node (lf 1433647) (lf 9298239969427482083368) (lf 1433647) (lf 1433647)) (node (lf 1044953874766045380) (lf 882794047985975322) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1648379043718479918) (lf 1107976777328672806) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927837191354310790) (lf 1134993975837745182) (lf 1098986069003452484) (lf 927837191354310790)) (node (lf 134702322573477) (lf 8855364996966898057270) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 945853786940391474) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445854497302006923448) (lf 8560027923010472411158) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404369013426501148682) (lf 6862900443329807499280) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1531963) (lf 8043744299713359953998) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1044913188271620108) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 9002749782979330211866) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 8855355975473992138780) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105535) (lf 1157560353560641548) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 882782500966400012) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 747687705479266340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899282949) (lf 3506545) (lf 9076897053841562697766) (lf 4899282949)) (node (lf 3288719401) (lf 8855419034664868462636) (lf 3288719401) (lf 3288719401)) (node (lf 7315496973) (lf 88521021800474) (lf 7315496973) (lf 7315496973)) (node (lf 68727597867061) (lf 1098986070748332100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147990661) (lf 1080959575597105187) (lf 1098993765584846930) (lf 12147990661)) (node (lf 65424633258007) (lf 9372062982216054931510) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 1157559257807093828) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329366077) (lf 7231925400095752077334) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361549) (lf 8043483061248158040088) (lf 10537361549) (lf 10537361549)) (node (lf 4094124085) (lf 9372026969911710318676) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9076473701182937939980) (lf 14564270233) (lf 14564270233)) (node (lf 3293463) (lf 8560090975604278968346) (lf 3293463) (lf 3293463))) (node (node (lf 100617059360903) (lf 8043555122140730982430) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918762827780) (lf 107761669537825) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827037) (lf 1098955282677858316) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 882795694166409252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3219847) (lf 9076689894855773044786) (lf 42333143965709)) (node (lf 11879653521) (lf 9298077843139431333934) (lf 11879653521) (lf 11879653521)) (node (lf 12322920488879407095878) (lf 90168611422244) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 2023543) (lf 127552879165544) (lf 2023543) (lf 2023543))) (node (node (lf 1252047979033116695) (lf 927853678659469347) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 100617327796375) (lf 8855401027962940342330) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 141301337931858) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186634747966) (lf 7748524306153106620438) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421577519247) (lf 9372062965723380514840) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091061) (lf 9372081016405773746266) (lf 16980091061) (lf 16980091061)) (node (lf 120960977617050) (lf 7231862344203410636812) (lf 120960977617050) (lf 120960977617050)) (node (lf 3490079) (lf 891797395863027738) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 8043744273325080887326) (lf 128104447402149) (lf 128104447402149)) (node (lf 179225630408775) (lf 141303754113142) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908841) (lf 82472902541334) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 945846089889234980) (lf 3260747) (lf 3260747)))) (node (node (node (lf 918828891648401540) (lf 774698303698001936) (lf 97864723054642) (lf 918828891648401540)) (node (lf 64325255864371) (lf 9371864822732938641460) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 945847192018108454) (lf 5436416017) (lf 5436416017)) (node (lf 136356019486902) (lf 6125012669280108625942) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 3825410071) (lf 1117012562409111587) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 9372062992111659581512) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 141303619682414) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105593) (lf 1098960780235997206) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 8043537106642709839900) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 1157515273583230988) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 9076545758776975998988) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 84669778198554) (lf 3391789) (lf 3391789))) (node (node (lf 1417261) (lf 9150404808059149271080) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 88520753250326) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355079848104) (lf 891802895702868004) (lf 136355079848104) (lf 136355079848104)) (node (lf 3539287) (lf 9076599816266155704358) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286731) (lf 3473761) (lf 882796793678037030) (lf 286731)) (node (lf 11068532865974057410596) (lf 9150422822457658785832) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 119310502125765) (lf 1157559254720086038) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 1098968478562287652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 918817891967852568) (lf 9076689904751377694788) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 9372026952319524274228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448465) (lf 91268123033638) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 8559982887014198624278) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139161) (lf 1135043453861691427) (lf 14564139161) (lf 14564139161)) (node (lf 8120639513) (lf 9298122895628379537484) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 141303619731572) (lf 135804116164759) (lf 135804116164759)) (node (lf 3219847) (lf 82471560265750) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 8043600157037493141532) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 882794047046451212) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 8560090967907697573900) (lf 16980353181) (lf 16980353181)) (node (lf 3408175) (lf 1107970178648227866) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3260781) (lf 9076743931454231822374) (lf 13221798021)) (node (lf 1360147564766560303) (lf 9150404810258172526636) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 181425459019852) (lf 945840589646340122) (lf 181425459019852) (lf 181425459019852)) (node (lf 62129856913457) (lf 1044932979615137842) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697059469) (lf 783720896249823267) (lf 9002956972751445442630) (lf 114908697059469)) (node (lf 12685058213) (lf 8043744286519220420662) (lf 12685058213) (lf 12685058213)) (node (lf 14363033811) (lf 141299190448178) (lf 14363033811) (lf 14363033811)) (node (lf 69827243499579) (lf 738672810448420886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102265185861787) (lf 7527091316375616405520) (lf 102265185861787) (lf 102265185861787)) (node (lf 11585104751533025091634) (lf 8855419053356566134862) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901705) (lf 78074721812492) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 7305658335394219212826) (lf 3293449) (lf 3293449))) (node (node (lf 94569275629700) (lf 8855419025868775440412) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515697) (lf 88521021964314) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 9076689873965052117004) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 7305712384087305895972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469110276) (lf 3211639) (lf 8560172053591711318066) (lf 1188972293469110276)) (node (lf 7583703085) (lf 9372026947921477763116) (lf 7583703085) (lf 7583703085)) (node (lf 120960239378628) (lf 1157516374705487908) (lf 120960239378628) (lf 120960239378628)) (node (lf 1675405039931916340) (lf 108861181493318) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 116558702772356) (lf 981883680853491747) (lf 1099005860615454824) (lf 116558702772356)) (node (lf 93696104730989123407855654) (lf 8855355991966666555450) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 945864782056669254) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754468896956) (lf 801723204426416150) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 12684861581) (lf 7379454317788934766616) (lf 12684861581) (lf 12684861581)) (node (lf 4094074909) (lf 9371927891819419615318) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195859) (lf 7231817308207136849932) (lf 67626341195859) (lf 67626341195859)) (node (lf 3522841) (lf 801725404254978074) (lf 3522841) (lf 3522841))) (node (node (lf 100067236438150) (lf 9150422816960100646942) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111478853765) (lf 141300532887622) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810649) (lf 738672811790598166) (lf 1810649) (lf 1810649)) (node (lf 3293509) (lf 7748524313849688014884) (lf 3293509) (lf 3293509)))) (node (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 9002956961756329164850) (lf 81000834017453136196747268)) (node (lf 1378131176279400482) (lf 9371873826633658515502) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 114363102445710) (lf 141298251022372) (lf 114363102445710) (lf 114363102445710)) (node (lf 1684415537923154006) (lf 9530359916) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118207768879239) (lf 1144026463994478627) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322647) (lf 9298140900131284402234) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 141302814310504) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754603131070) (lf 891795197779296278) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 122608365592731) (lf 6862900449926877265948) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 141300398063649) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 9002749775282748817420) (lf 6241869853) (lf 6241869853)) (node (lf 3260709) (lf 8560235090792355086362) (lf 3260709) (lf 3260709))) (node (node (lf 828759099802173604) (lf 9298239963929923944478) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118210990497927) (lf 738678859641421846) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361844068098120) (lf 891797398144729114) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490125) (lf 1098968476817408036) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1089541) (lf 3162467) (lf 882796794617561126) (lf 1089541)) (node (lf 11879686285) (lf 9371864816135868874792) (lf 11879686285) (lf 11879686285)) (node (lf 128107132035269) (lf 141297311498262) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441399271468) (lf 882796795959738406) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 96217938911367) (lf 783712100156727324) (lf 9076743947946906239044) (lf 96217938911367)) (node (lf 101716973740197) (lf 8855337975369133785142) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1157560355305472038) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554777) (lf 9076491721079005593622) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029859676187) (lf 5829873768000938803216) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 9371927886321861476428) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 693632417336082444) (lf 135804116066455) (lf 135804116066455)) (node (lf 3285391) (lf 6567779565245240213530) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 8855274910680699322396) (lf 29140078370853) (lf 29140078370853)) (node (lf 516157) (lf 1157540562351046668) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 9076599801972504543244) (lf 6376087583) (lf 6376087583)) (node (lf 3162419) (lf 1107970178916728858) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 1044926381203193894) (lf 11208417415)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 88521021685786) (lf 1679437) (lf 1679437)) (node (lf 111225898279994892218925104) (lf 1107983374398439474) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 936845490254913676) (lf 1080958476085461027) (lf 9076897071433748742214) (lf 936845490254913676)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 891820483057057825) (lf 48933972369477) (lf 48933972369477)) (node (lf 1702429936633724986) (lf 7748380190965030502422) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 119859250970779) (lf 9371873810140984098832) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107355) (lf 9150666037728258162766) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 6567716507153875517452) (lf 14564384969) (lf 14564384969)) (node (lf 3375377) (lf 747682207921127450) (lf 3375377) (lf 3375377))) (node (node (lf 10846928735012546469922) (lf 9298239962830412316700) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105521) (lf 141298251186212) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 945832894944395276) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 801730901007810596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3408249) (lf 9076680887656518287410) (lf 106507)) (node (lf 11879702701) (lf 9371765740242601426990) (lf 11879702701) (lf 11879702701)) (node (lf 120960037978252) (lf 1157532867380150308) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905641074869) (lf 108861181608006) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237015) (lf 963872580610506787) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 8043708259921224646714) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368581) (lf 141300532609094) (lf 14564368581) (lf 14564368581)) (node (lf 2089087) (lf 7748515298953851863062) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 9371765728147973521432) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 9298276023513268551766) (lf 8389107741) (lf 8389107741)) (node (lf 8255135771) (lf 693631315676971020) (lf 8255135771) (lf 8255135771)) (node (lf 3326235) (lf 882790196608270362) (lf 3326235) (lf 3326235))) (node (node (lf 3288670247) (lf 8043699237328807100446) (lf 3288670247) (lf 3288670247)) (node (lf 112163609419908) (lf 17248141420) (lf 112163609419908) (lf 112163609419908)) (node (lf 1777873) (lf 891795199121473558) (lf 1777873) (lf 1777873)) (node (lf 3227975) (lf 9076689887159191650340) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 9003056040948131495986) (lf 95118293082253)) (node (lf 102266796671155) (lf 8855419035764380090414) (lf 102266796671155) (lf 102266796671155)) (node (lf 1712209) (lf 882796797234806822) (lf 1712209) (lf 1712209)) (node (lf 140204444672215) (lf 134149948997742) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 1135020364117164067) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 9371864833728054919240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 127554154348648) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105473) (lf 9002956946363166375958) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104918) (lf 7895918118056491204636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 17247977505) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 7231871351402665394188) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 9076743924857162055706) (lf 3211559) (lf 3211559))) (node (node (lf 1044936280432255142) (lf 7379481348182792060968) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 117661167575174) (lf 882787994900373526) (lf 117661167575174) (lf 117661167575174)) (node (lf 136905372803273) (lf 84671925698586) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227987) (lf 7231925408891845099558) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 2483134469) (lf 3309923) (lf 891803993067012134) (lf 2483134469)) (node (lf 97318390243469) (lf 9371873823335123632168) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 747686059164614682) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438094895) (lf 91268995448870) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394321764486) (lf 1134992876326117404) (lf 1098986069003436100) (lf 927828394321764486)) (node (lf 12685058227) (lf 9298077847537477845046) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 1157532868319674418) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 7231862349700968775702) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437673615371) (lf 7600761199080276983824) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524441) (lf 9298276018015710412876) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 882783601685987340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 8560027925209495666714) (lf 3350935) (lf 3350935))) (node (node (lf 10773132748219717271556) (lf 8043681221830785957916) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564857) (lf 88520082178060) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 8560172032700990390284) (lf 8523604047) (lf 8523604047)) (node (lf 3326259) (lf 7748380198661611896868) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677860869) (lf 3441009) (lf 1098969576329035814) (lf 1677860869)) (node (lf 855780697969049742) (lf 9371873825534146887724) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315497029) (lf 1098966830100152346) (lf 7315497029) (lf 7315497029)) (node (lf 1153054011328954544) (lf 1044942875219787844) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12147957893) (lf 927837185984806947) (lf 9003056058540317540434) (lf 12147957893)) (node (lf 34638307680295) (lf 9150666024534118629430) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158341) (lf 1157552660737228868) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732019293) (lf 9002758787979561713686) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020239958042) (lf 5829873772398985314328) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12550824091) (lf 9372081009808703979598) (lf 12550824091) (lf 12550824091)) (node (lf 16711885013) (lf 675616917167456268) (lf 16711885013) (lf 16711885013)) (node (lf 3490065) (lf 7231925402294775332890) (lf 3490065) (lf 3490065))) (node (node (lf 100617059377319) (lf 7379454321087469649950) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 97867340562482) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 1044912086612508684) (lf 1056857) (lf 1056857)) (node (lf 3473729) (lf 7305793448880598712356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 15944059559941) (lf 3539321) (lf 891810590002561074) (lf 15944059559941)) (node (lf 11879686313) (lf 9150485876150976970798) (lf 11879686313) (lf 11879686313)) (node (lf 7449747535) (lf 1157552658589745188) (lf 7449747535) (lf 7449747535)) (node (lf 136355885252788) (lf 1098993767329726546) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 47832447049751) (lf 981894675969933347) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 8043735281518988918842) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443416773) (lf 141300532723782) (lf 16443416773) (lf 16443416773)) (node (lf 69827243663455) (lf 9002893895968383074326) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86441664369572614550798358) (lf 9371864807339775852568) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091067) (lf 9372026973210245202010) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253867162) (lf 693631316616495116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 882790197547794458) (lf 3490077) (lf 3490077))) (node (node (lf 89464347826477860678582308) (lf 8855364983772758523934) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 47834058006599) (lf 134149949104244) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 82472902443030) (lf 1712289) (lf 1712289)) (node (lf 3162443) (lf 945846089083928612) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 97864723038258) (lf 112711552966797)) (node (lf 12483739827) (lf 9372080992216517935150) (lf 12483739827) (lf 12483739827)) (node (lf 5436448841) (lf 891803996489564198) (lf 5436448841) (lf 5436448841)) (node (lf 139654621749462) (lf 134149949046900) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 963870386017198214) (lf 1135024762163740707) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655849) (lf 8855419050058031251528) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 141303753916524) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056881) (lf 9076843001849941131286) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 9297870667660967264284) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 725162012774154252) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 747674511205515276) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 9003056027753991962650) (lf 3424553) (lf 3424553))) (node (node (lf 1532077) (lf 7896026211044618059816) (lf 1532077) (lf 1532077)) (node (lf 4899528773) (lf 945844442500841494) (lf 4899528773) (lf 4899528773)) (node (lf 136355549880520) (lf 747687707626749988) (lf 136355549880520) (lf 136355549880520)) (node (lf 3391829) (lf 801732000385220646) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 11074117765) (lf 3309929) (lf 8560235097389424853030) (lf 11074117765)) (node (lf 61026184060967) (lf 9372026945722454507560) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107553869) (lf 1157532866709061658) (lf 6107553869) (lf 6107553869)) (node (lf 1648386740299874350) (lf 91268995563558) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187857) (lf 1144001175226703902) (lf 1107993268392411204) (lf 1187857)) (node (lf 16443154611) (lf 9150512902146787754038) (lf 16443154611) (lf 16443154611)) (node (lf 185823505580115) (lf 1157540564901183538) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445854496202495295672) (lf 738672809508896790) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 8043492064049366286352) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232307) (lf 8855401038958056620110) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401625) (lf 78074721697804) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 9076536759274302636058) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063557) (lf 9371864809538799108124) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548473) (lf 88520082276364) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 7748524300655548481548) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 9002758795676143108132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2751668241) (lf 3539313) (lf 1098969576731738150) (lf 2751668241)) (node (lf 3288719377) (lf 9150566939844758159404) (lf 3288719377) (lf 3288719377)) (node (lf 59928551661581) (lf 141297579933722) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 1107993270003089476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295474309) (lf 1116988373152940067) (lf 1108000964973805650) (lf 14295474309)) (node (lf 34638307581975) (lf 9372080996614564446262) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368595) (lf 1157560357318737988) (lf 14564368595) (lf 14564368595)) (node (lf 114852675792889672658288700) (lf 7305712376390724501526) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861595) (lf 6198817661073102192664) (lf 12684861595) (lf 12684861595)) (node (lf 4094124077) (lf 9372081013107238862932) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 675616918106980364) (lf 16711884953) (lf 16711884953)) (node (lf 3326231) (lf 801725403315453978) (lf 3326231) (lf 3326231))) (node (node (lf 819750800968704134) (lf 8043591150937750011934) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1459208065542299652) (lf 107762945212484) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827033) (lf 1107962482066817036) (lf 1827033) (lf 1827033)) (node (lf 3178821) (lf 882795694300626980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217707533) (lf 3244411) (lf 891810590942085170) (lf 42334217707533)) (node (lf 16174686377) (lf 9371864819434403758126) (lf 16174686377) (lf 16174686377)) (node (lf 114912858267791) (lf 141298250924068) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 127552879181928) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421443301511) (lf 981896874993221667) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418983) (lf 9298122885732774887482) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 1157559258746617938) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186634616894) (lf 8560181045397803286550) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031895) (lf 9372080980121890029592) (lf 105014032031895) (lf 105014032031895)) (node (lf 12684992669) (lf 9298276037806919712880) (lf 12684992669) (lf 12684992669)) (node (lf 122060489244826) (lf 7305649320498383061004) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522847) (lf 891797395997245466) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289447) (lf 8855419026968287068190) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167279687) (lf 10805690490) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 738675010813853722) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293515) (lf 1044925281691566116) (lf 3293515) (lf 3293515)))) (node (node (node (lf 918828892453732493) (lf 918813493921341456) (lf 9076897060438632464434) (lf 918828892453732493)) (node (lf 33538661834789) (lf 8855419039062914973748) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 1157540564095877158) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371592886) (lf 6567734527049943171094) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 5972893719) (lf 1135026961187029027) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 9372081006510169096264) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 141303753916526) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105585) (lf 1107967979624955926) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 9371702679952213475356) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 747686058225090572) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 747674512145039372) (lf 16980353237) (lf 16980353237)) (node (lf 3440941) (lf 1098962979259252762) (lf 3440941) (lf 3440941))) (node (node (lf 59926672416805) (lf 9371765736944066543656) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028805) (lf 141297311383574) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621220008) (lf 945846091231412260) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3318163) (lf 801732001324744742) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 141839281766404) (lf 3490145) (lf 882796793812254758) (lf 141839281766404)) (node (lf 11068532865974057410572) (lf 7600959370658021179432) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128106595147973) (lf 1107974029086474262) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441600868428) (lf 1107975677817045028) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113809185431687) (lf 981868287690563608) (lf 891820486546735172) (lf 113809185431687)) (node (lf 11363716799950966136882) (lf 9372080995515052818484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 141298385125414) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 693636813235109910) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320454294) (lf 1144050653250650147) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639157) (lf 9371909871923351961676) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 135250735743094) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 9076897045045469675542) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 9371765730346996776988) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1157532865769537548) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 801717706734059532) (lf 1826911) (lf 1826911)) (node (lf 3440943) (lf 84670583521306) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 945847189400862758) (lf 10134610055)) (node (lf 11879702695) (lf 9371765739143089799212) (lf 11879702695) (lf 11879702695)) (node (lf 181424653697034) (lf 945844442769276954) (lf 181424653697034) (lf 181424653697034)) (node (lf 62129722695761) (lf 97866065215538) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844559501) (lf 918828887084204067) (lf 945864781586907206) (lf 114910844559501)) (node (lf 134702859460773) (lf 8855401025763917086774) (lf 134702859460773) (lf 134702859460773)) (node (lf 14631469267) (lf 1157559256599134258) (lf 14631469267) (lf 14631469267)) (node (lf 1702429936701104218) (lf 6567788570245471715350) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 119857371906203) (lf 9371765723749927010320) (lf 119857371906203) (lf 119857371906203)) (node (lf 11585104751533025091610) (lf 9150566958536455831630) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 5682272791614206427148) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 7748380193164053757978) (lf 3326217) (lf 3326217))) (node (node (lf 98967322140804) (lf 9150566931048665137180) (lf 98967322140804) (lf 98967322140804)) (node (lf 1515681) (lf 90169483231265) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 891789700221157388) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 7748434241857140441124) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989886728896516) (lf 3252619) (lf 882803390747803698) (lf 1188989886728896516)) (node (lf 3288670225) (lf 9372080991117006307372) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989720716) (lf 1157522971775352868) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407238955171892) (lf 108861181509702) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 116560313417880) (lf 981884780365135907) (lf 8188182636) (lf 116560313417880)) (node (lf 93696104730989123407855638) (lf 9298077849736501100602) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 1157540566243360838) (lf 14295916741) (lf 14295916741)) (node (lf 1153060609204125884) (lf 9002812831175090257942) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14832345229) (lf 7527028270378879615000) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 9150666042126304673878) (lf 8389107765) (lf 8389107765)) (node (lf 8255135827) (lf 7305604284502109274124) (lf 8255135827) (lf 8255135827)) (node (lf 3244315) (lf 7305793443383040573466) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 115459526606930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810641) (lf 747680011045355542) (lf 1810641) (lf 1810641)) (node (lf 3342661) (lf 891802893421166628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 86321394720901) (lf 3473789) (lf 9076743938051301589042) (lf 86321394720901)) (node (lf 1378133375302656034) (lf 8043744282121173909550) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 122059751022734) (lf 801732003941990438) (lf 122059751022734) (lf 122059751022734)) (node (lf 1684415537923153974) (lf 134149948997740) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118209782161559) (lf 963883575726948387) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9371927876426256826426) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 141302814326888) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 8560235088593331830806) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218043535) (lf 7379409283991684235292) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 141301337702433) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 9076536751577721241612) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 945840591391571994) (lf 3309861) (lf 3309861))) (node (node (lf 8560118009301034123428) (lf 9372026940224896368670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211393151111) (lf 1157516373765963798) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098088) (lf 945840593673273370) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490127) (lf 1107975676206366756) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 106501) (lf 3195235) (lf 7748524314949199642662) (lf 106501)) (node (lf 12684992677) (lf 7896134297435675148328) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 738675003700289562) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574799) (lf 891803995214495782) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 918820090991108124) (lf 945863682075279428) (lf 113810124955783)) (node (lf 12416622771) (lf 9150485880549023481910) (lf 12416622771) (lf 12416622771)) (node (lf 14027399313) (lf 91270270631974) (lf 14027399313) (lf 14027399313)) (node (lf 136905775456473) (lf 693636814174634006) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437539397643) (lf 6198808649475800924176) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416622761) (lf 9150666036628746534988) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 738668413609869324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 7231862351899992031258) (lf 3293443) (lf 3293443))) (node (node (lf 29139809902597) (lf 9150422815860589019164) (lf 29139809902597) (lf 29139809902597)) (node (lf 516153) (lf 1157552656979132428) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 801717707673583628) (lf 6376054863) (lf 6376054863)) (node (lf 3195187) (lf 6567788577942053109796) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 91266847965222) (lf 13355901063)) (node (lf 11745419407) (lf 9371864818334892130348) (lf 11745419407) (lf 11745419407)) (node (lf 5436448837) (lf 141297579819034) (lf 5436448837) (lf 5436448837)) (node (lf 140753663492304) (lf 97866065330226) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10537345157) (lf 1135001672419213347) (lf 1098987168917782598) (lf 10537345157)) (node (lf 31339772796967) (lf 8855419040162426601526) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610195) (lf 891820489163980868) (lf 64327403610195) (lf 64327403610195)) (node (lf 2072701) (lf 8560036930209727168534) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 12819325107) (lf 9298239990318203011150) (lf 12819325107) (lf 12819325107)) (node (lf 16711885015) (lf 7231799293808627335180) (lf 16711885015) (lf 16711885015)) (node (lf 3408145) (lf 9002758790178584969242) (lf 3408145) (lf 3408145))) (node (node (lf 1324083581899038754) (lf 9372026939125384740892) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105505) (lf 91270270795814) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 9002956940865608237068) (lf 778329) (lf 778329)) (node (lf 3375425) (lf 9002812838871671652388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 221195) (lf 3424633) (lf 882803391687327794) (lf 221195)) (node (lf 11879702697) (lf 9371783754641110941742) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989720716) (lf 891802896977936420) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104664330421) (lf 1044950571801182290) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650343447) (lf 981886979388424227) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 8855364999165921312826) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443449557) (lf 141300532625478) (lf 16443449557) (lf 16443449557)) (node (lf 69827243729007) (lf 8560172038198548529174) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882915351) (lf 8043618169236979400728) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 9372081014206750490710) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 693631315811188748) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 882790196742488090) (lf 3391773) (lf 3391773))) (node (node (lf 3825541159) (lf 8855355976573503766558) (lf 3825541159) (lf 3825541159)) (node (lf 116561655931012) (lf 9530359841) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105561) (lf 945838394650017814) (lf 2105561) (lf 2105561)) (node (lf 3260743) (lf 891802894360690724) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 1044932978272960562) (lf 112710479126669)) (node (lf 102266796671155) (lf 9371927869829187059758) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465229) (lf 882796795087323174) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672183) (lf 135249460641902) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003801809030) (lf 1144027563506122787) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651826838) (lf 8855365006862502707272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 141302814425192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056895) (lf 9076743922658138800150) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104910) (lf 8043492070646436053020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 10805583994) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 7305658327697637818380) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 945840592331096090) (lf 3260711) (lf 3260711))) (node (node (lf 1044936280432255140) (lf 8855220874082240544808) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 117661570228358) (lf 882794047717539862) (lf 117661570228358) (lf 117661570228358)) (node (lf 136905372803241) (lf 1098962981004148762) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277139) (lf 7305712385186817523750) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 4630618117) (lf 3342691) (lf 9002902911963730853926) (lf 4630618117)) (node (lf 103915460010125) (lf 8855419032465845207080) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258756) (lf 801725399423000602) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1648386740367253582) (lf 91268995465254) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 927837190414786694) (lf 918821190502735902) (lf 1107993268392394820) (lf 927837190414786694)) (node (lf 134702859460787) (lf 9371864823832450269238) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 1157533967831318578) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812360888) (lf 7305649325995941199894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 8043483056850111528976) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 9372062994310682837068) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 891790800940744716) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 738675008532152346) (lf 3416479) (lf 3416479))) (node (node (lf 10773132750418740527108) (lf 9371846795140289593372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564849) (lf 141296640311308) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 9002893890470824935436) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 8560036937906308562980) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899086341) (lf 3457393) (lf 1107976775717994534) (lf 4899086341)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 5167947789) (lf 1107974029354909722) (lf 5167947789) (lf 5167947789)) (node (lf 2007157) (lf 107761669865540) (lf 2007157) (lf 2007157))) (node (node (lf 14295441541) (lf 963865983540641827) (lf 9076843034835289964626) (lf 14295441541)) (node (lf 30239992635415) (lf 9372026953419035902006) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230546) (lf 141300398391364) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727732019261) (lf 9076545764274534137878) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280076) (lf 6198808653873847435288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855787295844221082) (lf 8855419056655101018196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368537) (lf 675616917301673996) (lf 14564368537) (lf 14564368537)) (node (lf 3211543) (lf 7305712378589747757082) (lf 3211543) (lf 3211543))) (node (node (lf 96218610196615) (lf 8043537107742221467678) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412128261) (lf 97866065387570) (lf 46734412128261) (lf 46734412128261)) (node (lf 729121) (lf 9003056020057410568204) (lf 729121) (lf 729121)) (node (lf 3506497) (lf 7748515306650433257508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42332338626565) (lf 3187075) (lf 891810590136778802) (lf 42332338626565)) (node (lf 11879686289) (lf 9371846805035894243374) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 141298250907684) (lf 7449731143) (lf 7449731143)) (node (lf 138554908508340) (lf 1108000966584483922) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1252030385236410391) (lf 1080973869248479267) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015642841239) (lf 8855392020763685584954) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 1157552661676752978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243663423) (lf 9076680872263355498518) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10551960982613844549658) (lf 8855419023669752184856) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685058221) (lf 9298276025712291807322) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 6125057699778824273932) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359007) (lf 7748524308352129875994) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 9298086841542593069086) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757857351) (lf 141303619895412) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 1098960781980893206) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195211) (lf 9002956954059747770404) (lf 3195211) (lf 3195211)))) (node (node (node (lf 774704907479523460) (lf 3539327) (lf 1098976173398802482) (lf 774704907479523460)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 891803994342080550) (lf 7583965261) (lf 7583965261)) (node (lf 139654621749430) (lf 135249460674678) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 963870386419851398) (lf 1144031961552699427) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655833) (lf 9298239987019668127816) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 10805526636) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105599) (lf 1044917585110171670) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 9371657643955939688476) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 725164211797442572) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 747674511339733004) (lf 16980353243) (lf 16980353243)) (node (lf 3457321) (lf 9076843004048964386842) (lf 3457321) (lf 3457321))) (node (node (lf 1532079) (lf 8043600163634562908200) (lf 1532079) (lf 1532079)) (node (lf 5436416071) (lf 1157540563022135318) (lf 5436416071) (lf 5436416071)) (node (lf 136355549880488) (lf 801730903155294244) (lf 136355549880488) (lf 136355549880488)) (node (lf 3539285) (lf 801732000519438374) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 13221601413) (lf 3342697) (lf 945847188461338662) (lf 13221601413)) (node (lf 61027123585063) (lf 9298275998224501112872) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231051) (lf 891797393312587802) (lf 5302231051) (lf 5302231051)) (node (lf 1974385) (lf 882803393029505074) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 918826688060915747) (lf 107760327704644) (lf 5436219409)) (node (lf 12416622757) (lf 9298086854736732602422) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596499) (lf 1157552659529269298) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979483) (lf 738672809643114518) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407194837147) (lf 7527028265980833103888) (lf 120407194837147) (lf 120407194837147)) (node (lf 67624193450035) (lf 9150548944137946316878) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385289) (lf 78074721714188) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 738675009471676442) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 9371873816738053865500) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548465) (lf 141296640409612) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 8560181039900245147660) (lf 17114587355) (lf 17114587355)) (node (lf 3424567) (lf 9076545771971115532324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899151889) (lf 3178869) (lf 1107976775986495526) (lf 4899151889)) (node (lf 7583703087) (lf 9298140892434703007788) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 747687700647411745) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329169461) (lf 107761669980228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670941) (lf 1135002771930857507) (lf 115456909099090) (lf 14295670941)) (node (lf 65425170161703) (lf 8043681238323460374586) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785989) (lf 107762945048644) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672121417788) (lf 7748434234160559046678) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345243) (lf 6862900447727854010392) (lf 14832345243) (lf 14832345243)) (node (lf 4094124061) (lf 8855419057754612645974) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 6051225687487578062860) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 801725403449671706) (lf 3408153) (lf 3408153))) (node (node (lf 100067236446375) (lf 8043600158137004769310) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463588810756) (lf 107761670037572) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827025) (lf 76974002110476) (lf 1827025) (lf 1827025)) (node (lf 3195205) (lf 9002893903664964468772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143932933) (lf 3277179) (lf 8560235103986494619698) (lf 42333143932933)) (node (lf 16174686353) (lf 7896134300734210031662) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 1157559255659610148) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 1099005861957632104) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985504407) (lf 1080976068271767587) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418967) (lf 9371909862027747311674) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 1157560358258262098) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457138711704186097745982) (lf 891795196839772182) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122606218076311) (lf 6346391615862070296604) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091053) (lf 9372063014101892137072) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 7748371178268217606156) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 9002902905366661087258) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160359) (lf 9150566932148176764958) (lf 128105521160359) (lf 128105521160359)) (node (lf 179226167328839) (lf 17248141434) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 747682210068611098) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342667) (lf 90167336337444) (lf 3342667) (lf 3342667)))) (node (node (node (lf 918828892453707908) (lf 981863889644052496) (lf 7748524331441874059332) (lf 918828892453707908)) (node (lf 64324987412517) (lf 9150566944242804670516) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 1157552658723962918) (lf 14027448525) (lf 14027448525)) (node (lf 139654554370230) (lf 7231817313704694988822) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10330573028833030774806) (lf 1144034160575987747) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8120639541) (lf 9298086866831360507980) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 10805526638) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 82471560249366) (lf 3162371) (lf 3162371))) (node (node (lf 1319069) (lf 8043555121041219354652) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 801717702841606156) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 7231925394598193938444) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 1107970178648211482) (lf 3457325) (lf 3457325))) (node (node (lf 59926403915789) (lf 7379535391378320605224) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 88520753266710) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930637) (lf 1044925283033743396) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 7305793449980110340134) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p37341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490c679519da33a48cc67985d30b92490c1e19237089d490e37d86f90ca148de8ce85cf23e248dc920c01b001548de0158bcca4671bdc37d8abb0df22af42e985cf0b920ebc1d683a90c7218ec5518a77078647c405f844f0036002c01580310156481c03b519d8dee1bec55d86fd156e1be455e85d30b9e17241d486012466289c9148927246e113c20d841300a201cc2ed9241247618ec53b919d240d490637b86fb1576146c55683e5001548ee37b86fd156e11f4125817b0df62aec376923aa47f1be437b8abd0dfa2adc23e824b02f61bec55d86ed247b18e4290923b8d1248e642787190e62028291bc6f70df22af491986fb15761bb41d983c3154618e42908569246e176c344884d0e2e1fd425c52378df21bdc55e83c315461bec55d86390dfa2adc3008a27075a0ea40f781990cb233a491ac62119f5054e06686f90dee2af437685c1075e0e6c2b8834d0b7204dc1c88153021205b44e052338dee1bf455b86f9157a180451386fb1576173c1d48303060a0bfc4fe894d14ee481c8c880b5246300b4005522fa1da1f22916c24b08fa18b2360c34d0ae21a24360884d2457219443152298ba60ebc1d680710159489e31c85210ad21a2425b91c7109948963b392238ffa1f123a2c71f0e89488637d86f9243f0aa4329521d89aa194290dc5d90f7a486642b880ca42f0e8c1cd8336a42b335422b8d008fdf001c3f7882f0e15484e0ad8126a423174c2e7801f08351c8642b8720a41f44d40d95167817a049a3b9c77322ce0f72906c2b72249482e28183eea41300bc1f7520784aa06640f252058a361bcc17c836b0cc20e443439203a3a61eca8f8c48723e148068e88138a3ff0e6c2e0816ea3fb167423351c98b72472425c51fb8b721b7443687fea3f31e5c14551f7836a08d21a9c17f06a60ddc1d851f589aa03228f9c3c3019547c61e18412a3b716748f591da8c6b1bf42468634970f2e145c383b0a3df17042e183b0a3db1bf431a51eb8ae615d41e851e98f620e428f3c6210c35476e24091db0bad47962228078a3c7173c2de86e8a3c307140f251c5a38a0e428efc1b7046947760cc81eea3b7101423151d987c6002a8ebc24f03f1475638f880aa3a71c6442751d18b721d3c4328800a33f467c09851cf8722080c3d891cd90ca1dea8e5c17f0b0601d40a451c99002471e43287f4900f1c7440385b88fcb20243f251c58f5e21b6437886c8e6f216c39b51c38a923f6a8e0c19903f146e61c891b9050546fe4328796a37b07b40188418a3770e448dcc79710ca1ec28dbc37706f246d601881c48e8f211c3a351b3841e06a28d8c031082546be0cc8218a35b17cc34e4b7b96f62de41d84c6398c631941d851ab830246442e783b08ea304e414587510f3321443cc51a98df2160436451a7833246961ab82aaa3470d5c12a83b082d305f40b451a18a66121c1e1841aa33f1d541c8871d0f6d1b2e2c086caa33b00c4005519b853e46660ec81a6a32f14dc8c851958532030a8c9c1810a76041a8c8c181020d463e0be837b02d14636019800a8fdb1f643f6518b8d561d2c8c4c7fd10c146161a691848f4b140425446e190de1e922cac6ef0b2a1b828c3c6ef0dc146163788571072204e43d8918390ca1d3a8c0c4c7094d1c36000811b0e921c343ed842aa2ff2194419517d908e21728bdc40707d145e610880769acb0a6414e8d648ff321bc3fc482190ae20828bbc2a9035145d689a81aea2e71c148b8c80f0bb145be3b78739905e1ce2502c6fd0df21bdc59a8611165d280e1d683a3004a007c10c49ff8dfa1bec50289ff0bba280a8b6c7fd0fa11c1e3838006a2d7001c387c7110e1d1c5638a8772a2d31dcc1ef91678e2a1f4a8b2c503005e03da892c187224a06ca8b1c1870dfa1bec2fa85f707e2071c1ed81af22c31f443fe8770a2bf1bf437d85e10bc62ad28aec4e522b70f7c8acc49f22af1f2c42d87ea8fb3211c3ec51558782454e3de87010dff1bfc0035151842206a288cc18722311da638a8768a29f43b43f450e5800e43940cb514d838e06928a5c6150c222a6a8a4c5dd19cd451e31d863904ce4516898849c8fe31ff43f8514380ba2e4a409c8130bb1450631f913f8bb21274409c813227b20bc3f7513b804206a289cc4070be944de0d691358bb21db442d880ea267127c13491318fe21ff43c9512f839606c2896ccfd08ae334a895c1870572441e2ec910704d144a600f800aa24f1bec37b83a9073619d433b850505d144963b687050f1e09a2891c02101954486010800aa23f433c3c7511d84ca1e3c382876d0361446e15b8c08a2330ae41345117902617623c6c78d222b215c3af5113a21e444688385d8a21f09fc133472990ae1ca2886c023098e032a885d0d10fb1442637d86f909921942883c8130f2320bc3c851058852001c3ec88470e0d440e3318a72a203198459950ff8df61be414d8652a1fb43cc21550fb8ffa1f7287cc435085143de8798428a1eb00ac00550f38e121f62878d0df0fad43be3ea90ed90ae1ef2875c6fb0dee140433a50e9804e002a873c29d0ca543963af88570dfd438e2ec83df21c3203c86fc85b0f954376619854919b51c2638490db9022176286ccb2b0c222c9286bc67505be144286ac5030951434e301860516a543464238810a19f216c3b650cd830e06ca865c18904c9) (ReplayFast.packedGroup 6 0x2dac62f82ff068e1bf45898aed0c020a2c2ed88e50dda173c2e48cbb09ae006458181930a4215a43af87670d121c04388884d109e1fa43e287170e32127c1de8863100611e435e85450b71442e564828a95db2bb4316800a95db2bb40148bcc95db020462b86f7075a0ea457650e18c5a020437e86f716261be458c83a3075a086451786010016315c1d48bcd00522bb60f28c870392283255bc2b700e518b600d83a9075a020437b862d141a079400486f916321bf458985d30b920ebc1d18219015a28bc4958601172601644ce8bcd029208bc0fc811d012518b604086f70df22c6437e8b130ba60ebc1d683a3003608640568a2f1256180462b8b93031a016453d80bb13390a2e04086fb0dee2c5c37e8b130c5a28342ef8c5505160e8c1d682190036002c55b81c918fd2ade37d86f7162e1bf4589862d141a177c0148bca8c5b02041d683a903dd0a2e04086f70df62c5c37c8b190dfa2c4c1d683a9145e180467285df03de2832040c081003a0a2c31681a487af0f5c3bdd0e10bb118b6108808084130914300834b041218b4397d17f0ef50a2e040801d0dee1bec58b86f916320a2c31d863914f62c0c0cc80bf00fd0a2e040801d00a2062c37d86f7162e1be458c828b12561cbc4ce807f0ae20d340cc8a7b05fe1d460bb87508e5f020400e86f70df22c6437e8b1300da28bc300917719e50a2e37b86f916321bf4589828b033228bc30082a919e50a2e37e86f7162611f4125817b010201440c586fb162e1be458c8a7b068e0bfc14587970e0b1c5c39780a081031bec37b8b170dfa2c4c38285df141a020455b819b0df61bdc58b86fd1626177457685db0ba6173c20d83d109aa48d46794bfd8ba6173c1d683a923792aee01881ec956f020437b86fd16261be458c8a2f0c0233cc513c2a92275020637b86fb162e1bf458987050bbe2834550892b0df22c6431d863914f62c0c0cc819d145e02045134aa18ba60ebc1d680ac8e0b1bec37b8b170df22c6437e8b130e0a29ec55d8aa103322adc517899d0c0233cc05f863916052a865508ac98df61bf42fb4abb8dee1c141548a7a956f1bdc3828a7b0df22c6437e8b130ba60ebc1d68199033a28bc056808112552ab637e86fb03b617da551caa3190d1c1637d86f904ee194c37b88e50e0a1762551c2eb101b0ae40394705901e1c143e5876d101a1c043de86fb0dee2c5c37c8b190c762dac5cc83471542239437e8b130ba60ebc1d685f70bea071c0ed83f1015a322c495800f035e06c412583bd240a32ec1ee840719a12a8637b86f9163233949108ce90d6233ba54bc80d0bb12a462ec910b084d29de9128192944f02fc4ce49fd8e3620da4c3c0290155253656486a31619249e29486c0810304bc0fd860100b202045c94833803a002a23bc02503dd054e1d683a903d901ce03980510dee2a8c4a684771522174c1d783ad007e02b449340738dee1bf455b8477152211e437d8abb0bba1be455e89fd144e180437682450c5a20dc38d88050f6a20d438c874110661c5c3a78aa119e618ec53b8aa3129a0c140bc80730a4a02fc07f8153130d27f637b8aa3129a01cc37e8ab70df62aec23b8a910bba1be455e85d3075e0eb41d483a317fa18ec53b8aad152e17fc672919d0432030405f800b00f2010c05589fd0052481a8cec6fd0df606642fe4bfd8dee2a8437e8ab70df22af467985ff152e2ab637b8aa3129a11dc548803f2452249a551c0730dee1bf455b86fb157611dc54885dd0a4a1be455e86ed075a0e8c5fe8aa3017202cc53b8987068e0bfc3448aad109a086438b818b23f12a8e03986f70df62aec37c8aa315792ff655080730dee1bf455b86fb15761be455e8a270c0233cc551c63b15452a8637e86fb08ee17d45504aad80a21bdc37e8ab70df62aec23b8a910bba149437c8abd0dda1b0491d85ff124e01c454b4aa18c6e01cc37b86fd156e1bec55d84771522177429286f9157a174c2e48ce50c0217fc5138a971542113c0288071124e48ec18282ff129a2a8e05c8a7695431354039c47700e6293601183ce80e71be437b8abd0df62aec55186390dfa2adc23b8a910bba174c2e785c90752293454b844f00a2490c6798601144e01c40398927247e0c0c18282ff13fa253453b800b232200b49034a4d8bfe0ed465b44778dee1bec55d86fd156e1be455e919d152e17fc23b8aa30c72194467949c180460f4223bc6f70dfa2adc8ce8a9708ee1be455e85ff0ada1bec55d86ed0ba6173c4e083b3155a10642ed8bfd149a249c125862d10661c5c3f0843f00b6261c05f84d514ee18ec6794a4d8dee1bf455b86f9157a467454b85ff0ba60ebc1d680ab010a021c5268aa10c2633c25fec9c1078a002a556c9c1078a2ab24e0c6f70dfa2adc37c8abd233a2a5c2ff85d30b9e0ebc1d6841313822ff40568b93124e016c00580bd130d2ff600d85cf0ba6104c556c00b13831bdc37e8ab70df22af48ce8a970bfe17041d783ad07520e8c1cd802b005e0f940b891ab17fa2ab44e080d11299467637e86fb0ba6173c8ce9233078649162fb841aa4671bdc37e8ab70df62aec8ce89fd0bbe0c0c37c8abd0dda174c2e785c907522a8c31c85210ad21a2442687170fea48cc3008a272452249c01e894d232212e41d9844f082601cc91bc02f001548ce37c86f7157a1bec55d8aa30c72)) (q (ReplayFast.packedGroup 6 0x2cc440147118dee1bec37e8b5f013e2564182852902f2014437c8b610dda173c2e083af07520e6c42688530e2e1c743a78743156e03fc4d7813b02da279c06880cf169601cc28882e9092a0984913871124032cec05f8a8497c7174c2e783ad075207b420c862c96631bf437b85cf0b820ea41cd851505de2d2c0698072883b1c6437b86fd013e25642e985cf0b9217041d7839b02e2279c5f180d11696461423185111662442490084a1098e2d54222841d0101480637c86f70dfa2d8437d8b5f167618e45eb4be38dee1bec37e8b5f013e2564182852902f2014437c8b610dda17242e080ff10061cfc31b87170e9e218c55b86bd135e04ec2ac8be323f315345aa51858dfa1bdc2e983af075a0f940558af9007e24c2401c6f70df61bf45af809f12b20c14294817900a21be45b08c0501fe18e431d873f16762a1438b80bf0e9e2adc4d747198dee1bec37e8b5f013e2564182852902f2014437c8b610dda174c2e083af019a009c01780ff0e7e1d0438b87190e9e200c55b89af027647fc4f391f90b72165c8c251f98dee1bf42e983ad075e02ac49885c108e646162318b30813f014437c86f70dfa2d8437d8b5f0dda174c1d783ad23a2490462a80e301ca009c8de89e700e62d2c05589af02ea0be41b6851b0b2624c42b8834d230a027c90051dd8df21bdc37e8b610df62d7c31c863b167602e454247a390aa0b2438f87a28f3721bc3cd51bd8df21bdc37e8b610df62d7c059899d167618e48de51d1875a0ea41d1839b235546f637b86fb0dfa2d7c07180e500e619e45a586611a0546c68e88136a33b334460286fd0dee173c2e08cdd0a22139c5a5517f90a644764048742a237332422b8ce6994f00a40054ab7869a04e252ecca719160ea41cd8c0505d22ada4e9c6fd0dee274c2ee8a5c93a71bf437b89d315f1442e1d683a923b9439e2dc80a10e36201262fc74110a2200a38dc71b0e6531562e783a916d5311e437875696d703748c8484590b6211258bc321220d2c360c28189188d09960c486fb0df21bdc33a86770ca613641568277093644c4132470b8e16001a583c6fb0dee19da581c18722391e5e6668cd909ca33d2145c6fd0df21bdc145879716c11b0636086fb0df2194c32880c18182002a495c3ad07460864145892a95db1bec37c90e69547328c67a83a907362a8a53dc0b5001529762f18a1c941b174c2e7841b0df21bdc3168a0d0bfe28be57e895d0086288a506c5d30b9e106c37d86f719ca32dc1fe89d315f5282e21a8cbc93a7177c505499d8df61be405980b10cb1252e37c86f70ba6173c2e083af075a0ea41cd894b005600bc0558171232224cc4f4895d130e1fa41f28b4f132f03445d149878df21bdc2e985cf083625f601f8afc92971be437b86fb16c61bf45b085d30b9e104c3f4894b15f9255628886748d832554360495b8df61be437b8b630cc22d3a4aac6fb0df2254632980bf0ca11e5e3018a468d831b0438086fb0df2487c00480810f2e01e449547978df21bdc37d8b630dfa2d842e985cf075e0eb43cb80ab144600ac04280870bbe104c53a8b350bfa184c673492b8df21bdc37e8b610ba60ebc1d683a3015a08644998a4700ba180c5c946c1a4861b04495428b8dfa1bdc145492b8df61be43294927875a0ea41d1839b005a46aa360c4c90e0218dc04086fb0dee173c2e083ad07520e6c154829d01721b04018802d0a2219d41768073124e1f140f749278b9e174c20986fd0df61bdc37685fd0c5a17fc49582f91296282c4cb892712a1252e2ee8cb507ea3322495c6fb0b9e174c20986f712551b0637e86fb0ba6173c1d683a903ca49141d483ad03ca1bec37b862d0bfe1b04495cafb12b6010c51046c187520eb40f2862d0dfa1bec2fe86f70dda1b04505899712a20c0c493c5df124d1b061d483ad03ca1bdc37685250bba315463f81c912fa252c18286c08c5b1bf437b8959143a010c57c45459952446c646428b8bfe181452240818dfa1bec040828b0c5a1514380800b0bee174c2e783ad07521fa48d881e48fd31bf437d85f48f8b1bf437d85d30b9e104c2fa470189aa27022a2c62d00161c0437e86f716261be458c8aed0c0228bc87087e900da24ac23e824b02f6151413080510516176c37d8b170dda1f1491e8b028fd318b404086f70dfa2c4c37c8b190016438402886fb162e1bb42e983af075a267403c81770ae20d3409c874f0f2e1c5c50687b1049202ac042808314ba274c1b8830307211f1614585db0df61bdc58b86f916321bb405980bf12aa29ec29487108f2f174c1d783ad0752261c0f247118c760d1c14386890f2e219442647018df61bdc58b85cf07520c1417c895500e6038c8c845458dfa1bdc58986f916322bb4300828b0bb6020447286fb162e1bb41d483a3055629ec31d82ff18be442c0e38545092a489c58184c71976006453b83c08a8b442c37d86f7162e1be458c808107520e8c1558a7b0c762dac17f834721c20144316828b0bb61bb42e785c90b8233742a28b070a361a2442687170e9e1c0426b8b030ad2125c09c8b0d133a04ec2ab47018df61bdc1d683a9079a101c66881e509ca139c6818c0505ce19e22a2d10b01020ea4316828b0b9e17041d684d90a8a0f342038511246207922a2c6fb0dee2c5c37c8b1901020ea41d182ab14f618ec66e910b038e) (q (ReplayFast.packedGroup 6 0x165c37b86fb0b9e1704576910912aa04ca2cbc1310df21bdc00491770df60ebc2e983ad004e00bc055893312b648743e241338b82173c099850f0df21bdc1d4839b0b2d04ce37c86f7075e17041cd813282631bec37c81310ca1165e43182ed13d22af462a87b0826304c436085d30b922ff22b2c6790eb904ce017802b10c605c44f4413180de1bdc37c86c100e224cc23e824b00ea26c400d80510c6e1bec5b186ed075e17041cd85650266042492089770bb6165c3828b35026227a462a817112ba03343d947058ba617042334597875e173c1d4802b004e041c3e2838d89aa0312098c17b0b2e0284396873310de20e43ab875302ae0e3409845658df61be42e985c90552111426a865882671be437b871f16b60ebc2e0839b001604cc4f4816f004e05b2099c06f08fa092c0bd8565021a04cc382874e92ef25644adc6f90dee174c2e783ad075207bc20c8a2300822bf24acc6f90dee0ebc2e783ad075200c401781e7020e288c01e895c9263490438848638df21bdc37d8b630b9e17041d4839b0a260bb45a780730cc20354604484d8a0603c23fac9e701011d7637c86f712b61d745a7426584ca12ac32847b382f20c1429480ff22fe1a223aac8090ea91ec64ad8b4f12ba1d760698c088c5b18b44d58993022e25da316c62d1392043457347118b92174c388471f8b9217042ac47178e3e1d72388c44b0d8118b6089810b13c50a2e03786f70c42184c6178cf90a9a2caa04fcc7f19d60ae464f406f8e220a2c03785c90df21bec2e9809f17fa196204fc6f70dfa18b44d787b1133a1c5c00586f70dfa027c4ac47178dfa1bdc03785c90c5a26bc05f8b3b0f661ec437d8b5f133a256418285290516218c37685d30b9e113c1d984b9079e1fd420c87170bb6213434447b18df61be405d80bd0cb11c4614585d300de218c2e48bd70e22008c22347118dee1bf42e983ad075e01bc056893110c61ec44ac803d143a0a2c1d4800b00521c440138a5d03ca0a6406447b18dee1bf431689af0b9e0ea48c880af237a002a145c06f075e1bdc37e86c110c6174c1d680ad12622f5c3d8828a90c71bdc37e862d135e1be45b086fb16be18e431d92008f6301bc1d186c1173202041d68cf3043210f40108cbb00160f44263802b004e4672145c08100de1bf437b8a450516450a316c06f0df21bdc37e8b610df62d7c2e983af075a0ea41d1839b0c5a033405691ab126225643d8808100b600f450e86c1173218ec542886313cf0a2c5c94863875a0e8c8d747b18ba601bc2e4844a8eb3008c005475184d60cda316c06f0b92174c225862d00de1bf437b83ad0746020410c8a45051601845c9462d8ea21c5c3a786f90dee1bf45b0857102ee01bc37d8b5f0ba60ebc1d680ad12621ec459d88630c762a1455b8059148a06643ac80b90c591d6637b86fd0ea21c5c3d887591675218e37e86f70ea21c5c3d88b3b10c61d3c37c8b61069a15c437686bd0dee1bf42e983ad075e01bc05689310df22d841a6857102ee17242e08ab7026a016c08490e1089e1354263855719ba152c5aa47b18dee1bf42e983ad075e01bc05689310fea1d3c37c8b610ae205dc37d8b5f0b9218e42908ab70972016c1d987b08eb31bdc37e85d3075a0ebc03780ad12621d4438b874f0df22d841a6857102ee17242e087590786020402d813702122e7c2ac91f88eb31bdc37e85d3075a0ebc03780ad12621d4438b874f0df22d841a685710b921d6402d87b1889e43823acc17702711d4637b86fd02ee1bec5af873f0ea22564294830501fd1d461d683a907460e6c8d586f70df61bf45af87b116961d640bb8751071e0be403980df13ce164c0ac4751909a1bdc37e8751150a1bec5af87b11696146c37691dd016a1a1433080731663038c00547b18dee1bf43a88a85109a1ec437c8b61069a05dc03786fb16be1bb42e983af075a038407389e700e60be41b6839123ba02e40568b3b1262148412382430d12287452285db22151d463ac873f0dee1bf40bb86fb16be2cc44ac87510b5e146c5a591d101c2039c4f3807306da05623a8c6f70df61bf45af82ff0df22d8431d86ed109a1a243a886f90dee1bf45b086fb16be18ec13b806f0ba617245f18c050cb21b045fec4d5089d2f8e2ed86f70df61bf45af8277025e01bc2e983af075a0ea4056893100b643845f189d303da07bc016912097c7174c2e7841b004647ca3a8c5db0dee1bec37e8b5f05fe1be45b0863b069a15c41d683a90ea2062c0f781d314392cc617f81770a5203fa4cbc6fb0dee0b7433b477790721dda401c01b042206923d9c6f90dee1bf45b085710ad226bc05f8b3a8e3b1bec37c84c50ca11c6642887408b671ecc1c8406f803601bc005456da4060e4220ec3ad0736477a04fc6fd0dee17041d7839b005e00ac0b889e7230a265c5a5406f8dee1bf404f89590df22d841d483a300de0d341a3834b135e2a14522813b017e472c0368931007e00f457c8a1d17fa481c4e080310f8901be37b86fb0dfa2d7c04f8959060a14a402886f916c21bb420e85b30ae215a42b689af1676020405f807500de2a1452289310c76090c38c86890bb600fc01e8af917fa287238cc17924711c462e7802b005247c43f48be2883b1bdc37d86fd16be027c4ac83050a521bb438c841d005600a45f185db0e221a1c344865b0c6e) (ReplayFast.packedGroup 6 0x61c9074aab83661c3e003870f0ee12a7e65582b718192a3e0c48b16949f009c5274a8d87360ea417586f91a02322467e8ca519b6061c15c84e500e62aac3508a8b8d3e44ca543c39b07520bac2a280730df234046448ca514d22aac350912494f70e6c1d482eb0a8a01cc37c8d0919fa3234654845714f61a8454f480d87360ea41758ccf19aa334c63c880d192d29ae2ec80070e1e2052534ccfd09da3002510ca2114d6334a510ca691441291e523867894f71bf453d4a859666298c3088b2c943b1bf437b8a1d14bd29ee892914b00e529de10d920e94eb2a6432f8b1e94df1bf437d8b470cbe2a9a535ccc709d22fca534c4e509da2fda4fcc2db01ed030616d80c104e115164fc8be70a8a0aec6344a5d93a61bf437d89af0d4227fc57485e3158126be37e86fb0df226ba510ccdf09ce30224e9c6fb0dee01bc4e98a210bc22bea52ac5df0bc229524f7ca7113de178c5294a5187360ea41758bd317662f6c5dc880d8d9e2032527c15b01ed292e0ad812c9493441c6544a47855a441a509c65f220d284649386fd0dee2b3c3088ad293f70f7c00387cb10b61c0a409c813093d27ce37e86fb13e6457c54685df151d27e62a282b905822faa4f9c6fd0df627e44fd85dd13e5281e5088a130bba281a510c6fb0dee274c5104a4583960a6462e4a2f8d9e18723b9c6fb0dee1dca514c6a1159d288e2e085cf0a2a1bf437b8d011a12335490a8c0d09da2876591861116391dce3b98a1d0cbe19745244a1d8dee1bec3b980730cc229aa50dc02702b6026a415c85b105527a61d4839b05d6027c03949e7857232724f1cd0319be1c7465e49c996861a845a249b1817604924d7cb5d1436178c57b49ab990e33d415c8ca2933b1be40398a890d3e2a2a4c9c6a50d4602ba4c3c95d16561a84594497d99e2115c6664977924e1bdc50286a11655257637c86f7159a2b4c34f8ad092b71be40408ac70d3e2b0a4acc4351839252e37b80af14de1a8c5274933972e10ec678493194521a8451f492b973e10ec67c49278c2a184c037486398661534680484f830e45d241ac06f0c2629ba40bcb0b1612180451547e994a22bcc3088aee8dd7167c37547739496440c53444178c32177c3334415882a173420b436186c21b223a1c4870aea175a3a0c6f50c551cd637c83130c961a6235fc34d0d7d1b062dd85bf0895165e29685a30902175a2b7c3b508ea10fa231c027012504e601081a6826305ec02d856f027101d623f80750895041e26484a6816b0c1429485b918be03fa057c6f90dee1bec5b183af0ba60eb43a180ad126605ec08380cd015e257418285290e6a21443a080fe815f174c23180b5020e009c37b86f9075a0ebc3a180ad126604c437d8b630b9229ec543800b015e02dc4d88b3d0c7a2e6402d8596820f1bdc37c85d3075a0ebc3a180ad1266173c1d4810712ba25f437b86f9075e0ea42e7810712ba174c1d68743015a24cc36086f70df2174c1d683af0e8602b449984630752173c083895d130e104c05a802b0df62d8c3768529060a176c39a8851109e1a1c32d91210056174c1d683af015a17041d483a30736079411781c501260bb40b683350ea708640fc47358dee1be42e983ad075e1d0c056893308c6261c2ed806f016a1bb42e785c9106a48b401f803d15fa288c227841316321cd4015892b0e9f066c00547438036002c231894a8e6b1bdc37c8b19148e01743fa44638046118c00545658ee606c2231c3af075202d401385cf020e00a423187b10dfa1bec2e083ad07361cd42b282ef0bee1c7c0f285110532131c06445658dee1be41d783a9016a009c2e7810712ba118c3d886fb157a159437d86f70b9e170433b85148e6b1bdc37c83af075202d401385cf020e257401484630f62176c37d8b630b820e6c1748abd0e6a034c5a78511224e145239ac529060a05e437680ff17d62f9c3a182b91012214c343446388c6008c00580b50df21bdc1d785d30b9e0eb41d48029004e10640f68107145d118e05a81bb80561d6205ac6f90dee1bec5b1806f075a0ea439a874f016a1ec45e585df03de288a05ac6f90dee0ebc2e983ad016a02ac49940b5816a06ec255874f175a2f0400c86f90dee242400d80b7017a2dcc4ae89b1007e00f402c8a77077d02d60988bd70e9e1d4c39a86f90dee1bec5b183af0b820eb41d4839b167a18f454384a50a0605c45d189e9037602d44ae803f007a033c57e8a23157a0f840f281b508c51d4e5e0813117ae1be437b85cf0b921d4c5e447b3a4822e6a3d8c4070fd11d7689a81b08eaf205c2ec475389ae12d459e474f804206ea39ac1bb0dee1be42e983ad075e02ac499802300421f144ad41bb80161be437b81bb15fa0ebc2e985cf075a0ea405589330e6a00bc083803f12b91cd603786f90dee1bec5b181bb15fa17745e585d3075a06ec37e86fb0b820e6c2fe846923be118e37c86f7166a01bc53a861317a506ee2e985c103760f8c23141bb8df21bdc59a81bb17a51c16404873483771be437b806f0df6173c2e083ad0736184c53a8235124e06ec016803112ba2af433b87048e670ebc2e983ad01551cb6125847d01411c7e37d86f70ce91c1628a875c8d8300f45114597889e2c62099c4d5149904c649881310df21bdc1d785d3075a0ea40049177026600c401581e5015624cc56489588267)))) (q (q (ReplayFast.packedGroup 6 0x6ac37e86fb0ba617041d4839b14ce118407082eb013e34046558d09242a151415c914b15e1027e0708a670ba61704230809f03561bf437c81b30a8a1b3c53d8ceb19ea115c3108b2f145206ac0fb8a1b14a1151603789e90c422a8a0d9c1ab07360ea41758a67030e339c0a985d9101e216c3e5876d0362457c1ee84d914d2293c52840e18ba617042308a670366027c0d586fd0df61be419a8aa704ea14fc15680e11a0234246778cf9242a15143108b2d0cba1a0c58e8d0509421942070c5d30b82118437e86f901c21fd46758cf508ae1884037894b959e1a8459747f58ba6170423081ab030e1b3c057806f0a8a176488d8ce5102a17fc3fe87dd0849151603786fb0dee0eb41d4862108ae2ccc34185df19e6285487f81e681c3061c67385d9101e216c3b681d10361027e0d586fd0ba617242e083a907360384175921708c2156404f8d01195634246778cf9242a0ae43108a9a813f174c2e0846103560e6c1d482eb133a027c0a989ab0c4201bc58d86cf225a2c5a0a9cca5057233f2070c1b30dfa174c2e785c90b8211842ac84a90a2a038413a82ad01da03ac0a98c3d1a0233bc67c92150c422b3c592811713a9054e0c38a770b9217042ac85d308c2026c5e98bdb0d9e252c508899312ed03862e985c108c2061c37e86f903ea038461e8d0119de33e490a804f0c4243cc5198b2f0c0a109a070c1b303ea07dc2e085cf0b921564254851514ce174c230854501c22f6c3fa815301da49020a9c6cf00e62f2c03785c90b8215642e98461051618844be8a6281c317242e0855903561bf40a980270016026c04b80e113ce30e467581d119ea15343108a1693cf1b3c3fa912900d6283404045458b9217042ac85d303561bec2e78ce710c6054c20c8abd03a228220d9c1ab0ba6173c2e485c10a1e154c2308a670a8a2a9c54681b31462279c5a592151439279e0d5839b07520bac42e89c913ce2672518c1ab07360ea417585d30b8211842e7850f063607d45458b4b242a28c2553c3a907360cd413a8273025a04ac5a782ee8a8b299c2e485c10aa6173c28781ab07520e6c57a854515660bac90b8a8d133a2c6c04f86211355299e6678cd31992335459187d18d9e01ba2a2c5c90b82154c2e7850f15ea2acc2a2885d16362a644f886210f2d151657a8ab30ba6170423085c90aa6173c28781870df61be418d81f71392151413586530fa213943cb881119b91f465aa8a67124e2b2a2a2caed167906ce0d5839b07520bac2e785c10a1e0eb410d8235149e061c0d5854503661dc43fe87d107360ea417585cf0b82143c37d8a2115521bf4553807317820f743079148951717242e0855303562a341cd83a905d62724558877300e6249c4f38a8a967b17042e485570b9e143c37d85d308c22bd455989c90ee62c9c88d8927167a33ec3418b4097c70eb41d481e48cfb1bec37b85cf0b820ea41cd82e90a2219f2532c6fb0dee1f2c3b683df14ca43324f3c4e513cd2f062a28a2115bd2eb605f812a97330c6c8994b738df61bdc33b8675055a136456f4b6189da0f7a5add0d70ced2a7e54f8c90953b1bec37b8a9d220201ca54ec65d0cc62a725a6c0bd00152c8e667862119992bc65918ade95df1a0c3344a078dfa281c57885e30bbe2bba578c6fd0df62cb42f08af094cb1364156867894c71bec37b8a650cbe298a591c65d15392c861608c00909320bc424485f905e217a58fc00b016e03c2565c6fb0df233f46738cfb19e21a0c5a686b11a01283e37e86fb0df21bdc5658b1d16462c7c5908a0f0bbe1a846774a7594ea2c8a54ccb3d19f928c637d86f716462c7c54c8a310cbe33d2545c6fb0df21bdc59188e7163e2c8450e8cfd194a336c680865f15152c9e2e085c90aae173c28786fd0df61bdc10d8b5516962acc5938b25165619743088cfc96ab28745ad8d0093db1bec4f64a078dfa1bec5034b4b99aa2d2c6844a5596aa3232518c6fd0df22c745908601146127c66648ceb09ca335a4f7c6fb16c127b64f78a5513e217744f64b61957a282650c85dd14112d7e19a827496b71be437b85c90b822c8c5908add0d42155c19a8aca96ab31e42728c7c969f03a405d800a969713946714b4799220b046064b3d999e139466d4269831209a259dc85b0f960f6a59ac06904311d7e2ec92190ebd2b460ad8ad101292ac63678c89194a336c0c382b915612ace2a3854d185124ce66d8cfd1912173c2e083a907360bbc2898933180129465288bde933b26744c98ab296531bec37b86cf0cc22d62559c6f900e626743508ab2956301cc37d86f90a8e2acc55886a10cba44ca58dc6fd0df201bc5a986a115c12c5e37e86f900de1a7c5974afd804a0692408c6b10bb21aac8be881095f7061c8714af79912336c61990dd030e127c02787ee95bf45a48664add8df21bdc5908b230d3e2c6a42ec6f90dee21744c98adf0d3e2b72552c8471059267e2a48b1a92670b042748aa48feb1bdc1d785d30b920e8c0a4844b12661b3c22b8a35133e1fd4030808093931bf437b8cfd19be115c2a389c895eb48546848ce3187a15248ae4a6185320792499c5c90b82156437e86f919e2218c499881693934364530485d8df21bdc4e48ad88e131ab4384885c95a706248834ad180362a82560c81319b52af637e86fb15ea2d442f18a1693df1bf437d89ee956f) (ReplayFast.packedGroup 6 0xa2a0d9c1b301da33546678cd30d9e331c37b85d30b92170423085530a8e2f14595822f106906ce0768c79030e33546678cd30d9e173c2e0850f198e1bdc2e985c908c2154c2a38b4516562ca449381b3038e44da0d9cac9013d03b637d86f70b9e17040d986750cee1444076828a875f061c2b2428b8df6027c37e85f50ba6173c0058023082506ce14584dd075e06ca26ec28b17a6115c2e785c10a1e17242a985d308c20eb41cd8235143a2d2c4e484e517910a2e2e985c108c21bec04f86fd0bea1bdc2e7828b0cea19dc28880eb01da02540058413003e2a82145c5d30b82118404f828b045e00a43e28411812e44a4550428b8b9e170428785c90aa6174c23083a907361fd42e085c90aa6174c2308aa70516267c4ce8457082106ce5ef8bd308ae17242e08553013e2ab458685d308d2173c28785db12ba06cc510831b005a002c399885d055a292437b86ed0ba6172436784e509d61374057806f165624b45b3854108fa16e44028839106e48b430085ff146a0204501844490bb218c5ed43af8b82174c23485cf0a1e0ebc2e4839b0aa62f4c4bb84571a12267c431833505b605c409647f5951a0bac3fa8c911956342415c894a8feb0e6c1d482eb08ae173c2e0850f15ba06cc5108a4f242d10462e985c108c2027c5939162851717242e085530b9e143c6808cdb153221742a38335051624ca04fc411013e31e42e985c108c228445e2479785ce2552208c09f0df61bdc2e985c1082227e433a84d908c21fd489387971422115c1ef87cb10b6203c5068bb894230ebc2e983ad075208bc01481c1012e002c0f7801d01591e5e20889f9013e174c2e084610fea449c37d86f70cee0ab46528189220e2f4c18d87968feb1bf42e485c1132e322463f8c91190e188422b87f5162e0cd42ac8b24941f08bc014809a941b06242ec4a09831244ca4fcc411013e1bec37b85cf0b8219dc33a84d90a220b9c6448c9118fa27a622b89ab8a8e456a4c3c6fb0dee173c2e08b5a8823104404f85d30b821184648898717be0e8c1cd89ab066e1e5a4cfc5d30b82118490a899e930f027c2088c910ba6170423085cf1a12261c90a80c104ea0b6c28a8c0d144613b452f81b5141d261e2088d09130e027c64885d30b8211842e7850f08ae2d2c5aa899f10c606d419a8a0e933f17042e485550b9e143c6718b4b133e30f24c3c4111a01218e54e86fb0dee29d23b6c02d13f110462e089870ba61184431876d013e10443cb89e8930f218c04f876d0ba617042308411130e0e8c1cd8337135627a622b89e91795281621589f18d5a1f768c487dc93d327a437d86f70ba6173c0378b330bba106457949e98d9e2f6a4c3c09f0eda218c2e985c108c210441d785cf0b920e6c060827304ea0b6c28a84a9094a15643cb8171017e0492208c6fb0dee174c2e78c7f191a1b3c22b806f16661a0c2ee8c8b15e61c742084863813e32244c38ca5031233f437d86f70b9217041d1839b13d2156419b8c3310c60c845738a1315c527a62e985c108c226ac5e949e78a7e12a24d5c3a9073625f44d582ec930f1db404f8c890ba6170423080c117a61e5e1d785d3075a08bc014809703f2002c03480ac8183173c2e485c1066a156425384a90a2a00b4060476d8ba6173c2e485c10a1e261c230855312ba27c43cb876d0c4207dc03786cf13912756878842a935708bc50d495d8ba61704230895c933b17242e085530b9e143c52a895c930f17242e085530b9e143c37e86f919b62a64678885d0a8e07d459f8b430c0228e24bec22f005207124bbc5cf0b82143c1d785d308c225dc510802d05b6071407b822f16be47fa4bbc5c90b82154c4aec45715b9252e0398d010dfa1bec2e985c108c2452c90a8af08e131b3c384454580320efa145ca9917a62bdc01380e1801a002a04fc1ab013e0384893867d0df61bdc2e985c108c20a2c33b867519aa0ab426c80ed01d6485456f821b01362f7a145c09f0356038489381870df61bdc2e485c10aa60a2c6648cc7192e151c33b867516460ab426c8b9916350a2e070809f0356449c14585450edb17242e085530ba6118422b81b392ba264c0d945458b8206ac89385d308c219f422b83a307360cdc18d81870df61bdc2ec880f10b61f2c53283df0436136450d8a4717710a2e04f81ab01c2449c0c386fb0dee336c2a3867509b22b02070c09f030e1bec37b867509b2038466a921521c5038604f86fb0dee19d42e086770ba6118426c82ad030e038419a827305161db46648b230a8a1fd603786fd0df2252a3b6c6fb013e1bdc33b82ad0cea1364070833504e60a2c3b686fb0dee19d426c8afa8517339c6678187148a0fe42b240e18ba6170404f84610dfa17242ac80e1051633246118b230a9a2c9458d892703ee29b2145c5c90b8215642e984610b9e1bec37b86750cee0b7c28881ab0df20eb41d487f50ca61c7487f826b0822079c1458c2b223615340d9428b8516274c3078a5c8feb1bec37b8677055a1db45b9828b140a33943588ce88edb061c2a2c927241d0a2e2e485c10ab21bf45b98a050516184434f8b2481c3027c37d86f70cea170433b85c90ab213641568187199e339c6198863009e038458d9173030e1f2c3b683dd0bc206c20d9c6f90dee261a070ccf10dfa1bec37c81f504d6194c67d86b121ee28fc3018b52813f)) (q (ReplayFast.packedGroup 6 0x2c9e20383cc964b130c253483587e220d2591c4c7079d2c7e18b8698963b007c1e64b1790422a5a57dc4c509492bde051807695eb454c1de4af3a2da0f7a578c1df05a2070a576c03124812b9e13b90ca95bb004c3834ad1890618ca567c3f107912b2e25589c0959310ac560c7ed09392af68b683dc956317342894aa98c4217a2553c1dd038124b62a4892c95470aec5224aa187a212ac24e4a9d8062298a54dc2c101b52a662138a8da1de0ef2545c40307d52a1e20383ea92ab07244aa477b8ef629da53dc47f079929de22b83de94eb109c309860a94df00448b54a6d805600bc6e54a698a7e10aa533c53f14951ea63ad87a894cb008c1e64a63880e0fb2530c42d09560f4252fc4351521297690d89aa94ab007c1e783cd0a5615ec2eb4a518bf217d418b8a498a5e1a62523d0ef084d291613f90ca94730fc425583ce946b07244274a3384ee06a2518c3f907b920be41785d89453004c8b54a23a2d628863c990ca943b0c241764a1585424662509c48b0155283629e80c893f30a940d4444388860f424e4c38102e126ae21a899f80260ef24cec2770ca9261e1fa83dc92ef004c74a4835906a0faa4aec1d312ab00440c9494b89b211441f749338a920fac1f6845109b224b621587ed101921be1f883bc90cb0fc4431c45107d51e3613f90cb0f1a065a42ec7c1100a183242dc0150325215e8b88851908a19a2423c80710e92106357861f0c0d20fe3c48712907304ec03f4837804a0f4241ac451084d20be3f8849a905b00940d448238fda10a240dc43b084d206613488158f2a1f7a407c799050d1eae3d585b8901b152424f480982ee467a05ac17901691ff60c4914684131bc410440758b0601d22b7c5670add1afe37886be8fcf0c3c8d147bb8df646b2344c6f30d111a1e3798686826f05dc09b413582ee04d236ec6ef0db91b7e37786de8db71bbc36d46858de61a120c9c185032506460c28190832f06140cb4195830a0652050c17b014103fe0bc80fe8d7b1bc435e46298dea18a23d5c7bb0f551eb640487e68eb720243ad40078f5a001a3cac7ad0f291d363d6874c8e7b1eb439e47278f5a1c9a3a5c7fd0e951cee3fe873a8e571ff439547258ffa1c923f1c8390fc51e2641c87888eff20e43bf479f90a21e7a3f0c8650fc11e9e43287a6901720bc4204749905e1d22402c8471045200642d881a8e47216c39147ff90ae20fa3fac8571031176640a85d88b73202c2dc47cb900a16e23dbc8010b711ed63ff85b887231edc1c847138f6a0e42003c713000d1c0e381800682ab05d40aa415782ea055a3e2c189221d099e0c482668363061c0d841ad830e06b20d7c187035d05660ba81588dd71bdc37543618df20d823dec025079d1cb60bd872c8f7300bc90547af8a6647c23cbc30f240d1e0e00e91788d971be43654775861e469a3b9c021233502b60c180ac8153060c05440ab830602aa0a4c17f029105c60be817082db05f40b646338dfa18ca318c6fd0c6118be37e862e8d3b1bec34e469b8df61a6a34cc6fb0d311a5e37d86968d2b1bec34a416b82fa05aa0b7c17d02dd1ba637b86e88dcf1bdc37346e58dee1b92364c6f90d911b1e37c86c68d8b1be436246c38df21b0a399c8510ee918ae1c885b923aa1ee226ec13b025511ae2c1844488d31ebc1c8446587221eec3dc4453830e44ba208c4e51355054e2ec90d1105903b623585bf08c9027e0fd860880e703b4039809f0df61bdc33b86fd0ba6170423081530bee1f140da81b908222f120a9c0ed0df601cc37b8677055a027c37e8c79030e17dc0e3875c81db1bec03986f70cee027c38f84d90dfa174c2e0846101da2ab44cb85f70f8a06d40dc841117a6115c1ef81530f9503b62e985c108c21bec03986f701da19dc156809f0e3e136437e86f9224e17d42fb83f1038e0ebc6488c89190e115c1ef87c90f96215c42d87bd101e114c645871d21fe19446388c4509561512229c5d90d6223b21e2c04f051710d487b40c1963e1292039c0ed013e01cc6678cd519a61b3c05787c50e3a33443588ccc80e701cc060802d0515030606083a907360bb42e085d3078a11a42e7851517a6115c42e40c1813e01cc07685cf0b821f14060827505b6131c28a84a4878b01cc2e985c90b820ea41cd822f12fa0f14176845308c2286c2ac43c5813e01cc014897d01da1bf437d85cf0b820b6c0058515094a17d41e287c480e701cc40684dd178913ae43189270ee501ce2758a510b921704315855909d6174c230809f0bb6173c039462b8df6027c37e85f50ba603b42e784a7098e104a275c6fb013e1bf42fb85c90b820eb41cd84dd046a13ac2ac833504e607e40cc8be289d7137407686fb013e1bf42fb81c70bea0fc425484d909d60ab41d78bb289d70eb437d809f0dfa17dc1d48a6104e1137637d809f0dfa17dc2e485c1075a0ea41cd84530ab20cd4139827505de009c005819d03c9114e37d809f0dfa17d407685d30b9e170425484a70a2a009c00583c50825054e42d8b0d22e101ce26e851509d633f4680839b07520bac644815300e61b4c3768a4f10c62a1c534845314de08fc3158225106219f6437878289d70e6c1d482eb149e29ec22b886289bb009c568800a8367437c3b040ed81da2f1426e81b30df61bdc2e785c10f2e25f226ec1b3130e19f40768bc5004e) (q (ReplayFast.packedGroup 6 0x4de2ed83f107f610b40cd84790c0a178c2b0806f026e1b5421a8cb8826f11e42ed83f107f610b40cd86050bc615844ac86090a4a11d435a86ed0f6e05548c181368c1310d45b245618dfa0f34501847713d504de1fd847900de066c34f86b50d6e1584358843500de1bf437d86f90dee32ec21d8651026e462433a89a30cba282a2b0c6fd134a10ec09b415588f2066c35a85250dda11d43da8c47100e178c21686b107f601bc34f83f10bb61bf42e785c90b821584304855313de2c6c23b811d14162774369865d02aa2cfc06685128c13178c0cd8479085a0fec037869f07e2176c37e85cf0b820ea41cd8609023a04844ee89ef06ea055423b80cd1416197c32e8aaf167e0bbc28a84a700622d32304c5e3085a11e40cd86b107f601bc34f86a107e2176c37e86fb0df227fc58d84771416197456d91890ca22b5c1da8cba8ac3214c2e485c10cb61a1418282ff0ac2468c2a945618dfa255c0588a7c833711e41fd806f0dfa1bec37c86ed0b9217045ae89010a4a066c2a98b531326162c5598a9715d6042441086070c1211d42b087e5135a047438b89e48fcb05dc1a4806123611c5e376817506ea1ed462381568b731c5c2dc419b87f6176c1f889af234601cc37c86fd00de174c2e483ad075207b40f78031001600740cd844b22c602b44978a4300ba2c4223cc3fb0dfa1be43f288bd16a6151c66c8479234e01ba45ec6f90df61bf41fd87e516ba0fc44d7806f117a33d4341865d19e62d248c48650917b17242e0855307e2176c37d86f721d6333433a83f3231244dc65b47e587f601bc37e86fb0dee17242e0869f00e633c43678cf521d633642a988f9222e44f433a866989b2127a1fdc3f10bc217741fd87e50c4218042ff8073117a33f451e86691912061c3ab91710bb21c5442290fb14e20fac0178b21036129c62e985c108a2119c212802b0d3e2e341f64669806207141f683eb055a136422886691096212487d9117000a109a51ec0730ba6170410d917307d6119c427822f191122f603985c90b8243ac2a9807321d61bec37b8cdb0a8e28f45ac81f522f11f9603985d30b8233c43f2846700560fb426c88bd22e2445c422913d0cca33d4875914b19b119963678664917b061c45e822f190d22f637d86f7117a184448347e5950629c21fdc5dd07e2176c37d86f90ba617242e08a1f233a0fec3108603162a111489b87e50aa62d5c2a38cda8fcb12ac2e985c90df21bec58a8445120a1c7454b87ff0c8233ea1fdc5dd233e0fec23cd1a319e90fee2ed83f10bba287c8d58051233e467412286fb0df2241437b8b6308f2174c2e486d10d9e445c314880b10760fec58a8445226e1c74255864119e50fee3f28b690dda15bc3208cf30e3a32dc1fd8433100d46ae37d86f90ba617242258b93162a10dc23b8cb6a33b1bec37c86f716c646748cf91a319ea469e3678cf0a34743ac039519f8df61be42e485c119b2154c2a38b56a33b1bec37c89050bb618848ce8b17962e18328cec42d086a32e423bc3cd075a0ea423b519b80320f028ccc02321d12cb60e581ae943f0fc437d86f9135e17842ee8a1e950745cc1f54a8180322cb253fc7c30a8e44f424e47fd8df61be437b8a7f15021ff45414adf88a22b7a8c4c5c90b8212842a95145a28a099a40fc715103d461600c8a8ca2ff0ab413b827097fb071c5fe51798df61be45ab86a115c545de0fd8192a2bb061400c915ca21748940cb4b9b9736442c630517585da070a8b9c3ad073600ac0188234a2c72e5c3678b9aa2bf217c356515da4360efa0cfc19f04e5454e91587b6a29b04940338092950b10b4255883694e329c437e86fb0dee2a128a5c547093d452637d86f70d061b3c3338907228f212488b5111831244448655143830e436a89bc3ad07521ef40f75133a3220322897cc911a120ae4655512d856e2b4a885c0172216216a893c019032544960498466a237114421247fd8d421ff2887c761219e06c259dc0ad012d1c3e38781b094e7109c59d87d694e3249c37e86fb0dee29c43078a72a21748941de49ed93da249c5035109a45e0f6a883c30d0d35440e2b98558a203024486e50ef804a0f32871c40b07da14bc2fa50e184a618ca86ec38502dd4366299852b07d1435e265840521a3007c1e74cdf8c422c5c3054cdd87e217e266ac0210349334e04d809504a202b2668c457084d333e35e922b23d13326274849a998f10d41e08429195312ac29f84a6993f0ab40e14c9d89562d1264bc2b90361322e16081b098ff136463ec4ab094931e614c827298e30f44634c4ab0c8d317e0fd914c98ab0aec1344c4586ae09341d84b8d89b219925c5cb8d17160ec2614cc29184e0ec261cc3f90bd530ce34185ea985f2cbc7f64c2b896a191a611c2b9219530763418642981b06940e381ae981310ec21a8d7e980b10ec21a8d6c980309643194bfd84ee069a5fbc2b915cf06c40e38ae7034d2fce1fa8de2953713a454d4beb89ca0f725f3c48307d52f8e0ed81c08dbf471436f4bc587fa26aa5e0c7d908512ee614d82709733252c40642a183c60a840d34b7389362d9e1f884d907d92d6e340865096ab13641ef4b4f806200ac7084b4ba3c206f25a2c43507812d063838af50fb220d259ec7910e152cce1868698965f0fd44d54b2d877a48940c94b2b89b20f72594c1d10361) (ReplayFast.packedGroup 6 0x278c68183b3086a194422284ab07720554911862111be1762057c943015e18843e840af815e26cc37b894300ea1bec37c85d30b9233ec38e8651088a32e42558435077202043e092230d3e1f642ec8005085102be4d980730dee43ac4a180750df61be41d4839b015e1b3c2f188d9120a197432f88f51192140c1f082ef14222f4a2f1c5e3086a27ac65c49f383a206ba2f1c5d92446178c4f5c71d19f5178e057807500e61bec37c85d30b92111458a865d0cbe2c1454a8cfb1972178c4ab90ff18b926ce35880af00e61bdc875894307c61bf437c89b30c421b3c48090db100a181c21d8a0b2252458a4d9c0730dee250c03a84950df61be42e485c102aa1a0c4829171222e200440585eb183a19040e38277095626cc65289eb04e526ce13b827f027231724a1c0730dee43ac6728ceb136633a43588943015d26ce03986f721d633ac67285d30b921c742228cb5086a02044a1c6cf19cd107686d87d9222e44f420e842484cb1bec37c82648def1bdc497c3e324811c7e1f1800a8def17242e085530dee174c225871f128624bc67889b3030e062447f8c8719461b3c4cb8cf493672e4c02685d30b92112c87b913f1596273a497c5d30b92112c4d9892f171d26ce2e985c908961bf437c89b3139e2b2c89f88fd0bfe23e24d9c6fd11ba2c2487b8621009a2e5a4a1c3ad07520e8c1cd8cd9171624be026843b08522374879471f8ba6172422586fd0df20eb41d483a30736151c66b8cd9171610ec040869f1622188466d466999b210d465944eb80e643ac4d58cf4883b114433483ee87c701cc1f1803100562eca1f1c6fd0df624bc2fb85f500e600bc01583e307ca107438f8bdb07520e6c0d5871f05de13ac5e94565830e13b41608564925f01cc0d585cf0b820eb41d4839b005e00ac8c8817103da24bc1f2871f05de2f2c5d18bdb03a20b044d989f501a2250a497c02b179606ac4f9871f07ce0eb41d481ed005624bc5e949f3875a0ea40d581ed005600bc1cd82ef179627cc5ed82c11745280e15b90ca93ff0fc41ed49ef8a1a0baa4f6cae5021626a24f5c3350ab2129a4e9c3ad075248440f789d287f70fec67c49a393462c3a4adc6f901022c2c350895a902f1bf437c881693cb20843ea49cf875a0ea41d1839b139e10ec5c38435139f32dc21b8b92935f0b6c07749ada22a06523afc1850ebe06524d1c6fb0df22c543008a2c9337152424e4993809e10aa4acd0f30849255e00c83bc925f0fac8b989ec82a7054c5174907896a0efa45ec0310385218e8a3866490af1e4486548138df61bdc48386cf19f11f9613b8717803604ec065406f80de17fc05746b5866a04b22b0c4e9102511e609d812687af0f9c00541e7899212920aaccfd21d6336a09bc65d07ad01d6039813700ea43ac6848cf903360fc41d4839b0d6a05543dc82ef168e079a0aac1370d6a32440c383f10fca066c22890f30e2d01d61f8813700ea11441f5802b17bd01d61f881370ac211e43f2819b0e2e1f5c867807507da00c45948c9080eb04dc0cd83f10fca15840aa87170fb644f467185c90b82154c26c8075101a30f203ac5d30b820cd4096812b08ce33e437e86fb012234040fc862100ea2c3a38bccf90dfa1bec2e985c9084e2f7c026802b173e34043109129088a2c3a23ccce30b9217042a982ad160e1c5c01783ed09b211e46488187222e44f44068c3d17be0cd452547e599f210b41fd8b1d12551c5e68485cf0b82144c5a386b780620fb22b0c13703360fc435b82ad0ac22a7c0188479a36a11e41f54561855a00bc1f683eb0a1a158489746b7995606243ab879522e2200486582770df61be435b86531a091ade13b8cab19f209fc6328021034e071c2f386211a01079e2ed86fd0df61be42e985c9075a0ea455c8ab513e618042ff81e7144a2a4c108844a82ab176c0aa8a068c130aec42b45e387520e6c875850305d9066e09b86b70336176c1d683a9192207b45b685dd00de162c3768a1f0ac6061c3ab87150a4a178c1ff8807109e06c443a83730c111ade03986b587e200c41f585db075a0ea423c81c1224207ba304c65f0db915868da84798ba61704117846688ef09fc888419b826e33e42ee83f10bb61bf437c819b135e240454b88210c0e10b423b847882ab0eb41d481548337178c2ee83f10bb6066c21686050ac211e609b83fb886a33020cdc5dd026e0fc437e85d30b9217040cd90f70312061446f88f91956319422584450ab20cd41088073225245cc0fc419b800a17645ef90fb00e600ac431842482ab2aec1f5413787e21bf437685d30b9217041fd806f08f2066c350869f0d6a1adc358813702aa149430484451612237c56285590bb20484091810921f6266c4e7859902ee43dc212804d08e246c2304c6fd0e2e182447c85d921f61f942128451117a2f5a3f2c6fd11f2176487d9117227a12ac1d9871d0fca136424c842508a22f2445ec07300560faa3f2c06f0dfa1bec37b8b3f0cba19d424e89e28c130ecc2e485c10aa61c7430447178ba617241e783c9003e112a304c5c90b82154c24a806f0df61bdc8c4867513c61b3c67d41558dfa1bec2e985c90b822d4458785530896111400f8b22826f11e40cd83fb00de1a8437e86fb0c0a04dc57481f5148104de0cd84790c0a0fec037869f0dfa17242e081370212156458d81f51475))))) (q (q (q (ReplayFast.packedGroup 6 0xa411789911f5a1de40fc81fb04aa25f47d58fb307020c241d8835d0426356421d888d00c61cac39488270faa29d430684290d4622c23bcc1850312061c7c78991045e00a43bc830903891de61bd831b030a062422381871f1e26447d6822f0052052c4cb8fab1f662294786811d02c60cb437483b1046e077412e825b1f52188445688bb1102240c4498349111a0dcc10182210cfa1de2452c0050a9a046c3a4874b0fb621844c984290d561ab430286151149265e12a8351076126460c48185030e3e3c4adc22f00520702446c09d031206140c38f8f1bee08bc04b88791f5a06240c28fab0b56061c7c7822f111a26440fc837b12fa3ecc184899703ba09747d4862112b5265e0028451031206147d5843b084e1f6c42f831b088e2b441d8895b065a1844786854d0d5926460c481851f561144028800503f6095410c839306ae0d7c7d986e90876109c3ea88210c1a182c35886111f5e239432b847f08921344225488d831206140c38f8f045e01444468059114a095410c839306be0d4445f88b11f661ba435088c092bf076c2fd495b912601644564905888e21e44828227045a256a493c30b038524164828447124e256e49789438ee60ec2497c0211257083c4fc4927920a06245f18e25038a0e0c1718e2d1c4e18c47178e290c421b3c481490583ae0702442c02910f121f60be8181135d21ee0be817f066a0492227c18302fa21e2223c44711b244840c4818718ce00a45da4447888e008c0058185030e31040148ba8888f0e9c0c1817f074217542e583ab07320614223844f16f6006c8f2444f830605fc0c488d90f062e02223c1830baa172c0c48051088e21ec46c8c93089e328421e888510f92366010817f03024652445c843078122160c08885004205fc0618199007a227a43dc3ab0742111c028821890f308bc049444780a217542e58447030605fc43c88a710f6016c4454879830621e403088c980b221f243cc18302fe223c02e88789087453c24e481789ce456a409c02301891ff60bf818101891f9e06d83df0e7a1f4a3e8c37b0b42048c0b647bb8a9a10aa3d9c2571669198686790df07ba19840d8470f830e0adc38747b18ce22cca3a1c52f0d3516de2d885b50b6e1a841b48cce8e3f1414252471d862e1eea17fc2ff0c761a12388c5a5070619cc37346fd86be1b2237dc25f01591be614b826e8def006c06146ed805e14341f746d78aea15ec25346d580fe01e412b80aa828f17140a386698986188e06580c5062246422f1c1df05a6070a037c06f1889175e0378a548ba701bc3a1459780de165a2e7c06f23b5172603787e686a701bc1a945c180de175a1d8c06f076110764f689e087f704344c843e3a446210a1d6c2770c8d0ea600e807e8747191c24e839b8fe2210a0cdc019077e48940ca40818bd2317c3054073838e069a037c71f00de020403783ad07520e8c1cd80730042318a039c06f00362e7c1fd8073031607fc1f1819b083a2a020cdc06f0dfa1bec1f8819b0bea33ba20ec06f0dfa1bec0e385f708390fee03783fb003e24aa28dc01f088913ae2cc837523f5107667781d318c90f8e03986fd0df6174c2e483ad0746112c10c89a2877316641ba862a84cb0ee41e04209a2e220045544135933227340858ac2815f257c4dd8113137102060118cc080eb21a43aa813480e733e4037c07307c6174c2e480750f621114104806f04ca02043678cf521d602bc66c8c570a8e061420e426580e601d43d8892f139d02be037807321d6336405790ff04ca328a037c2090ba6172403980750f62111437e86fb075a0ea42fb85c100de1b3c2f181e509d6282c4e790eb0aa619a42a382110b9d13ae2f182090ba6172403980750f62111403786cf0dfa1bec2fa83f10bee071c2e0851b0e22154c8758cbd191a13ac3df87c1219e1f640d789270849146e2f182090ba6172403980750f62111403786d70daa1bf437d85f50df21bb41d6839b0a82153434f8b11162a1844311860f14b62bfc11a809107c22744582817502ae146c2dc45e38412174c2e4807300ea1ec4222806f0d9e1bf437d85f507e22ab42f18c61189a265c4d58b0d243501be03780808b9f1bf437c85cf145628fc2ff8a3a8bc71bdc03a8aad0412174c2e480730f6211141d483a30bc61c4421a8a0b21d6265c3348c9504ca32ec155827f0ff91c4637e8081102e256c58481f10c2229622f1c7110dfa1bec03a85f507e217dc0e380730f6217242e085530bc643ac028843b173632f2388c6f70ba6172403980750f6211140ff85e30b9d1bde0c2807300ea1ec437e86fb0bea0fc42a386f721d6297465946f7830a01cc03a87b10dfa1bec2fa83f1141632f490d89568bc7172403983e30b82154c87587b28b9f07ec37e86f921a6205a104c07500e61ec465c807519e21bec37e85f504120fc462e89ab0773061490d420999e201cc03a87b10dfa1bec2fa83f1155a32e4644818714b905560c3875c815f062c66c85470b9217042a9807300ea1ec465b85d3088a1bf42ed86f90b9e33cc26b84b516022ce459b8437085e273c1048211146d01d60578cf100e61bdc87580af19ea250c03a86cf02aa1c4467986832292204c1569171100217ac5e681d112fa321a0aac3e3001600744e940af80e61bdc875894300ea125437e86fb0df2174c2e489b3015e) (ReplayFast.packedGroup 6 0x7ec0408447000a000c39490ed1042018c5e2860d013a41243588e29004a41dc0148a15143e24124f2c8b511ae111c04080c1041e082c47588b1141622a431881fb000a062400188bb08a22794310843b084e1f543948063013a389401481c1120a076450fc38107612796002843b084e27943054a0b9152030410586310422083c45181891b1236146c78621114b234445289f98aee1b22458c38311621b92475c8d71152030445a820b0c6202048da897d01da06247148e25145a188447548d78102062446b897d1c4d235e06088b50416083c040844711ae0ec40ec8307038200240d348d78312030445a9071042222a4105863107020e0c45d88d7090a02b246bc0810312221471348b583f2228e04080c103ea07dc451819d034a075c06081f5010207dc451819d14b20d3c45484470c620ec41bb837d236a25f407688b4833b00240ce81c0914707d489d80c091032204451804111ad22d60c48e251c4e38a445a8a0a9153030404081db143e17dc48185f90a72111c5128be3115206fc00481a5034e082c4fc4a2d9c52115c7104a25818202040ed8a1f0bee240c4018447044e08b40f983b1034a068c1ad8025089222b45034a1f818202040ed8cd5088e030404081db041e082c0f9863317c606fc2e6848d0012257c0d3830d13f30ec417182a91665240e0ed8313061a240651681a691df0fcc1de48d191a2240c3508900911712d444548c18d421a9447e48bb918222d645a88bb0c2a23aa45ac6110c1e22d2460c8ef1206184c46048df8a7214d43de45d38b36174a040c187031202047fb8a25224203023a7c6210c15050e21b83bc8117169c86e408593f20ec2040c1870312021479080051ffa1eec04087ff0fa902160c481870182237c00e8211088e0014005808b0faa109c216807b00fe05040a1808503f23fd41b08333115a200c521825d076102160c48187010a382a045c18703123ff43ff80818312061c50f8ff10182237c00e82110e9e022c0d48ff5010209dc2628ff90d62191a50fc189030e1d3c0028ffd0a8e2b2246fc74f0312061c06080051ad6291c7f6802501023fd421d84270faa20843ff8a1f03f606a413b8a5b1ff2237c3234a1f887606240c3860d09aa287a538d1530d79287e7fc88df8d623ff246dc54709391d3e2558081143e061c0c48fed1ad610dc5388005084e1f543ff90ed0e523fd422488db0e9e30bc7f7474f8312061c1f88d6b018229d43a780210312061c0608ff5034a06a40f08ad104ee229c0c4818711be22b42fa86010d02192c3218ff88e9f06240c380c1000a000c0fd80630082382c44f802b0e9d29d60c4818707fa3fca50fc4ab0102022e0c481870182200c00e821103523fb453a8a7d1fea2a4c3c1825b0312061c06088031486007410881a91fda29d453e8ff515261e0c24584450b02111c54186330762287c226808b04692a4e2c1844506c211fc244844c9507061c0c48ff71ffa3fd406088031486007410881a91fda29d453e8005084e1f5c4228a7107e2122c22286330b761604226846108ce00ac04583ed03f207b426c83330bea3c84340892d0cca3fc42808ffa94fb030400e8189030e084446d807b00fe096c1ac8ff515a222b42c286c894eb06240c384351fe929c60028003153102060c481870182001401287bd07a20fc421684270fae1f5486f880110420f6c7f781870312101c7f983f1018200947fa80810c423fda523c005000610dc52383c094b7289c0604a258312061c22b8a251c1529660d4830f034929561fe83bc9487084400e8803061e06a2512c02b1fdd27e6060820f144a27e2520c03107d51c9e3938046910722bc44a8059110528fe01081a0947b1f243fa8aa8947715ec2e04a378a1a03d2516c009038528ae01883ee944b00840604a1f841e07e41a78355035222b400e8025089122a6107800913f1113645488eb0c0223b2224c44d0b8e1122508c8a911d6180c46d48ad915a237c453860111c5281e0c481871fea08bc71348ad915a180c2ff88ae915b281c4564a0b8c42240a503c605120127d633b867f0a5e1a724f5c5a90dd11c9e39387c693c711fc23349d18426050403e40c1831206140c38f8f018225f46fb49a387ea0ef24ccc59f0dd121e618a80ee8d4712ac32a40c1831206140608fa71346061c7c786a3005221e404e822f0136114400280030382071c7d9854708561f5c3ed8723227a127c26c89991f620b9c74984e71f4a0fb41f88046933306240c280c11f4e3ecc2a386a3030e3e3c4d1822f0052026c228800508561f6c89e849d0956217c3eb88451f5a0ab436786670d4e1a0435786390ca23eba3d9c547133103060c28189030e3e3c4d186a3005221e4117809b13a2117c0e080c113c60e4c1bb81f90f66002a4f1c3090dd2278c17640c18a0603024f1c25b0a020fb433a85f303dd274e27e84a893a306140c481871f1e268c351822f0052026c43c848508c216742d184a8939f0c240e049bb87e60efa4dcc4a5220612a24d9c491135f097c31949a3831206146fb45d38a5a174a4ccc42b13231fb424f48b185a60ec2452c8f912061a9446848938612265a446c38101d6169c0b8482781da00c41c085ab01da119c0b8848101d60fb23bcc02d03891a8e0c281890d4637da395c22d03f11a8e0c48185030e3e3c22380050006)) (q (ReplayFast.packedGroup 6 0x5cc2ea85cb075647b467689a50c42092c2ee85df0bfe1804232899512f604d44bf887710aa1b6c342852105fe18b431b89a113021dd41e184d704ea19cc254456986821bc40be817f12de0d9c0c18917026e03ec2e883a702e617541d5865d0c5a33dc3a091ed0d361a7467689a50cb618dc310824b0db621c443b922b08ca1af417e8569130219344d0474182fe060c48b803f007a26542f9897a8cbb170c1cc86e702fa05fc4b7813701f60604337866d130a03cc0678c0a858f11a43cd82c681f7170c1cc86e901f517b60be817f138a04344c743fb82fa05fc1fd447b82fa05fc0c08939021a24fa20ec10b0ae2278209bc17d02fe06044a0810b127503ee2e583a10d92060c0be817f0baa18b420e89c7125203ec09b8243049624c46008ae0826f05fc4c585cb07421b245728571069a05f44e1859906ea06044a7818312521bbc0b985d507561d041c8846510ee21548c3865b10762b848f685db026e2b8c2f68abf08f6149c315413782fe262c2e583a10d922b942b8817d138616640c0894f030624a4377844702e619742948ad9100e1a2423d84730d622afc09b8acd07c2332a41dc17308ca20f40c0894f030624a42e883a708fa29d431585db0a521a6c571474182fa270c2cc83750302253c0c189290dde17441d3817306020bdc18282fd14022a245718a790bde2b8423e87410d362cf432d867115aa461c56c8517108d1d062ed85f30e822afc41d8527100d17be2ea83ab0bde47b207dc5cb07421b240be817f0c5a10744e3898b15ca15c41a689c30b320dd40c0894f030624a437785c302e617541d5863315c2092c23e860f159a11845a987b50c56311c07d815896a714742938ad907c22afa20ec17d02fe1a94350841c938f05f40bf869f07f70fec4e34b51830605fc1d083ab0432007c03c4b4d96ee10ec6164b49860e0bba4f8c04f064215343dd86cf13e10cae195827291d72cdc475443f802a006421f45218a4218e43424b478af2052259fc0eb0b4e05b259ec3130c9a1a72268c2570159132e26584d10b812ce60c38006925b013c4964b3787da12041f7451b80fa01dc2ba851a8ec320043b04b35898e27024d1c01313452c8619a8c78963b12ac0654b1b8b5a1b9a58bc29b0cad2c5611882290761110e00f8442962309cc183827491270ddc0d48893034d2c3e027845714ee43c43dd4b0d880a0f3a3d4d0db154a479a0abc367064e1ea40ab4b09880e17e2583c1db0bf1247e2e585c3123e12542a9485b83fe216a4f7c3a702fa0e640c0802f01de27bc0784b0596e2012c5d24b018536069a57fc27715d70c6c1334ae989d2282256dc4d901e12b5e07780f3005e143a565c02701292b26000888a87471ac41d14ac58636049255cc4e7056e282255ac3f1038e17ea559c3f51841251e0c1817f1565247e48f818302fa05fc29f804d009e2e945b88bc717a2049443d831b176a251c5d78ab3009a2dc42ea85cb085a111489480311786115c5574ab3803601e24a3c17d030244ac5698bd9055a0adc5d0850501e5247e55985c3030605f40bf85d5123e118404c8095141e0024013807902fa05fc026804f16ee049443d8ab8923f2acc1d3818302fa05fc1d083ab073200ac049844f04360134027891f16fa2e2c5bb884d16ea049443d831b1569247e1d3818302fa05fc1d581810f0601f403c81fb03e2007c09281e5183630546088c2d039210d448f8947007e2a02559cab3030605f404a8451085a14fc557484d82fa06044264ab38b86172c559855895771a2c3294ab98636060c0bf821b03e201dc55c4ab38baa172c559844a95732dd45be8ab5a41a2e02559c17f02fa0494004818300ee10b429f81f101321144557c00512b12ab63588b16835b006c0d6471981fe1c642d94a9f8b320dd40ab4a99869a1af254ac68b0bf51cc68e98730936b07ec0cb4945967a09a20d6c1ad16e20024227476b8956031a0d6c023170a002400683a702fa0e841d5839903022df454c802116f607244da8945152a1dac0d682ad019e03bc5ba476b82fe06043b8876b244644541df8195095609dc0634a958012060c0be821b15292a661d383ab0042079254ac09316e12a4e187830703852a0e2a5849e94fb0ec419582ec94eb092c23e874094b70c143424a598b5a05c2523ca5904ea463c1bd816f09fe291a52cc381111a05bc523c5a1095128960e281c304e209d41bc824f061e0a5c1d84a118a6614ac1f64a0b8062156c2ac859d09f60fba503c67f0cee13dc34e42178b76171c2334215842a085c1d849e58936453c1df4905806208cc049838123692076911881c851346ec14448b58552069a170c02d05c20712454c4e70935113625580c4818304ec092408589124382040c1c306fe0c1c03740638102281c0314081810a0204031822d044e22a406084470c62113401881c3116a0ec418388d691d7106c1f648d783e6068a45ac20f100606940d1802506b61124456444d9152020403182270c62021411780c1031203b451681f303461134508835b235102160408063045a089c060844703b20212458c3890b5a05ba451c4ab0191018e06088b50416083c04088a3088e00140c488d711d622c450589e520f610ec03187d5085214fc2a3854d20c63cfc095812d094e12a405e8ca71119018e21d88a9031241ac060820b041e) (q (ReplayFast.packedGroup 6 0x51e00d81468bdf0614537447d845a070209bc47d026d07ae2b88a9883d307ac1d281e88bdb14a452d45df803620e22eec04f0f750e36016838c8b6f0df44cc45b587022cfa2d8c535167916be017884c8b1b0e2458d458b871229622b5c5390e39158e29787b08abb124437d455b86fa1baa293c5810df9148e0168af086c316141b045218cc217aa28ec53f09d7136425444b980260ff41df447b86520a4c137441d86be15f436443fb87e6255a1ddc397074a0ba21d6c32916290e462ae85bb0ab50e3e27683dc871b0b9c0e2436985be09c2180c5770d8d0bfe19d82f30e25092e72184571cb9091e02e8206835b12e48e3873e82e7447c0d8415182fa060400480f080b7060c0bf892300b625fa0a7c45121f904de1258628826b1b3c3354129853a09ca087cc1b0ba217545598413035902be0be817f025202bc61d817d02fe04a4057810f016a170c1d085cb07321b2409b86e9026a2c2c3528b18826f170c1cc8ac70dd204d64a6869f0d422b0a098c68b0be9045e34585f6822709dc32b411190561862087c5cb0baa1114087844b003e05fc0c0838c821f05fc2ea85cb0896111400f818300ee07ec0be8129015e30b405a8181186a30ec358860d104a202c3fe84ab075a030a07dc991085102d6616818302fe10b45a6843500fa1e0c5a88c1a815f043c0bf80af016a045c0c1817d02262434290897108fa092c37a8181126a03ec1d085d50b96044436389750ac60d0409a862d06d233dc2ff89690262148c293896b12ce0f0c222413182fa06040bf89350ba205cc3da862b10da0bdc18286dd12c625cc32d8b328223043c0bf80af016a045c0c1817d02262434290897108fa092c37a8181126a03ec0b98637026225d42b183410d7a21a440385230a3a14a44b5896d12e6193420e89610c5a0bf42db410f815e05fc0be85c30732162c374862c816b02bc23d817d02fe02d44b281110306246c2238035806a29aa05ac5cb07421b240c1817f015e04344898521131a11f4125817d026a18b437780b50b1a11ec07d817307f6158c67b8cff0c4233b408785ed060a14a431588070d76214c344410f830605fc489803f007a26242f98978816b05fc0be8375077502be05785d5075602d43198ae0816b0604057894f021e2b8c09b817f1316060c494817d138605cc1d085cb016a1b244f640b5849614a4182834d016a05440a78718816b0d342b8847d049614a4182862b029a02d2087c137015e06044a7817f1316060c494817d138603ec2e883a702e60e842e58247021e0c0417b82fd14022a2453c85ef0c9e2b84316847d0b320bfc36386990e3a27b432d8abf0ae2149c27542ff8302253c0bf898b02fa270c0b986370c9a192c56a89ed0ad6148c538413781f62dba087c0af0302253c0c18929021e00f4500410f815e0bfc123810f030624a407d85ef026e11f457042ff82fa270c0bf837506da18b43278a88848f05fc057898b02fa270c1d085cb068a0d3453c867313d904de0c0894f02fe262c0c1892902fa270c2e88173072247a488e922b007e2afc38e813715aa15ac29185dd0c5504de31b864913da15c435e410f830624a4123824b140217bc57040af81f6060c0be817302fe04dc17f810b067e247405785af0b6a16c4291851d0a4e14a44ec89db1396277c1c7841d0c5a043c2ef8465048e092c4db865d13b9177e2e8817d06020bf44db89bd0c9a1c72087c5d1074e05f443b886b0dba196c34c86370c92043a20ec5c3073219b4373438f82fa05fc1b18369137e193c31640af82fa0bfc0858183123a04dc057803d136d02be0be82ff0216060c48e813701f605cc0bf83a10b96177c057838f05ee0c1417e89bf13be26f42f789dd08fa193c316866f0cb619c44ed85910dba21d4403841d0ce7192c363466f82fa05fc085864f0c5a060c48e847d067e17441d381730e6a1a6c599841d13c2176c31b8d070d7a219c43489fd100e1b6453a464f8b860e6433786e6815f05f40bf80af06d20eee31681358b860e6437441318742172c36440af85fe042c0c1817d123a17541d580af04960eea057c2ff0216177c0c1817d123a0cfc09b80fb0ba205cc232886b007e272c09a89bd015e277c38e86370c961074087c6bd13c102be17f810b02fa04d44de8137030624740b985df067e0e4401f89cb0cba27743aa84690dc211943fb886b021e111c1d085cb015e1b1c31b864f13b215ac09884b9006a2bd2057c2ff067e042c07d817d02fe10744f086bf0d7a18ec3008637137a02bc3ba8261064919762ea83ab0be247b22efc17d0dea1bcc4ee85ef13bd04d60be82ff021617541d581350dea0eee31989dc826b0bfc0be810b088e04dc0c1891d021e00d400387c7007e272c13b833f01f605cc0bf83910eaa04c409a856913b20eec1e18cbe8ad305fc0c0876a85ff172c1d0817f05fe1b244d442ff82fa05fc4b78367026e0d042b489a7060a14a417f45dd829e03fa17fc6f102fe060c48b817d12de03ec2e181730baa0eac1cc8cf705fe1b9c31685990bba176c8f689a50496188436f45dd82fa05fc4b785990de2060c48b81730a422694125847d08ca18ac42a86b90d1114862ea83ab0c650bfe378817f0306245c0b985d50cb60bfc2ed868710aa1194121824b12fe30044d242ff8cb603ec67b86f102fe060c48b85d102fa) (ReplayFast.packedGroup 6 0x2b32667c68b0ca1044e3c8885f04ce044c3554ae985762ba24f4c4e713d132ae2a4804f227e32ac87b441188ae1042666c6cf0d4d32ee2748cba9997061c0c28f989983061c0c28f0a932715244c94cbd84b602aa65dc2c110952e662a487f30fbe2e644c94cb9838e3372581c277038e2c0a65bc321128932d615d84e91095250e30f861a925724ac4a1484b8a8e04d4425849e996710dc6ba414f8bb21fc40a74cab876e29aa652c1db0349053e4068549009e053a54dca9b031245aa423c189108d2b062a48ac110d525160c489448ebb062415b81c90eb91fe63fc84ee829f13640a783ee994712d489f466d8732172c1d083370cd9327e21b8d34992b443c0c94c91a20e19523b1c763032532362b6868496b72d6c3034c898b4a1ba2643d17703f1319e15c90bc97970aec5e54c65856e0aec812469388161a4c2fa4c6387de3186630868b07c22d5e5ab867494f309dc53c4c618d1604c42fd825d15a12afe00b8abe933b1a044ce4c5fa22e31764248134921b0ab44864c57809a350262ac4e912c63152436c86d152d31360268d10988f0f845074c458d161952351c68b0d4531061088a26987b1a2c33a4c358a9a10a2617c68b035230b632a841d883a194a615c4090c652f8e1d88b1517bf0ccc0fc4bdb865a084c0fc4bd789b204d2040cbe303b6069c04081a480e701cc0d84bd3952601ba5aac67b0cea2d541f74bcd831244d45e64bd18a9a470a5adc6af16b52f3615b911117fa06c23a1c6570ca20c4c3a14835a44643ec41a83bc97973a3415b8f3082271abc0894aab856e2aaa5e4c38713d52f062d584668c1710f40ff860a9767061c8aa4a23856e288a4a2c2b712892bd600983fd15e92e8e1f884ab077d2e1e00c8b86935b071c4d64b9f886a2e325cdc50107dd2e5e22f845d0b812e4e283845f07dd2e3e0e98aa8971b488c87d883512ad2ace55982688eab000491187f10eaa0f024dec9bd07812e1e0c28a6a96f720745014b738ee206c25b7c187030a3e4a5b6ca5b012d0f162a483c490971fc44254b6984ee44425b1c7f30f8e2d8a5b2d2230fe22d8e5b983be96bb13a44174b598d5e19625abc67b16ab0e0c4f54b53857604d25a6c40b09ee0fb259fc04f0a9243e2435c04f10d5208e21a8822967b0c3434e4b1b89ce29ac2ec916d0fe20f7c211849e963316f40b84b0ba23e09a2578c4b5105d2b961f989a69047013c2a48823096a266a571c7df19a12b862d5816c95b311445aa4ad5896a22a2566c04b000d2b1e0c4854b06422042561c43d11dd26ee25a89ba957f012c8b54ab382361d2c3c94a9b8f26099a54cc6b11f412a2690d88ee95030adc53ec1c9221e06524f6c3f513d929e6357896894eb1a042f54a71855a1f9a537c1cb1439273e4e781c494b7096c4ef4a59a2de2a6a51ec6b11855287615b81b094270b4c0e24a0989ce45644d34a0383962aa2500c4b50c0b09fc30249fd896a09924f6d10913452786117838c93bf07040e2830903dd27767d481d11f1d18f60e9863c93b728f41ed49d985ce19ea4e5c3fd03a62a02305c5d921b62a5c9118805222a255c30585e1224d1d8e3b1860a938f0c8431649a992ba26a44ab482589ce20924dbc3f5096a26da4e2c3f507b5193e2a4804f0c9d270e2dd85c708c126fe16e897c87bf139c1ef49bd97821f024dbc3bf245e269a4d4c6030bd1269e27383dc934b16ec2e2851093431674881499589b228aa4c8c3f108a229024c7c50307d9263609d80c49317171c2bd86d4931301dc509807e930b1d0472a498186261a724bfc3110a6246424bdc17f030601da4bac12f023124e61ac8357127225d24bcc80b0c8d25d61cf835906ae02ac03b497383ba0ec24b8c2dd037d25be0e381948747151c1d143b982ea0ee24b6c48b088925ae35886aa92d3065c3068763900a1d8a4b3c3b106fe09d24b2c28f0761258e898849a92c30fd40cd494fa216466a4a6c397074a07748ba49418b9a24fe22286d492770e1c33b493980fe122c03b4935838a28740e049338d06182243cc4ed1c0d0b4601682d110f2070a498cded08ae3792494c45713e1246e0c0891a924709fc736491d9ce609fc716491b82fe030a48bc2510155215e278840b0d6d1d960ca88570ec9244e1c386e88d8715dc361490d8d9a19da43bc3f10d6d21d63b4879510d121c613f886890db43b425c486b8a9210a2434c195038e327c865486785ba09c242ac3170d39214e16d8270909b06143ab8019100d211e0278a6a907b072402444f9805e102c27c83ec907710d42124839805e4902412c8070fe62032403c04f000d1fde36e8e148fdf13d425e84a48f7703e402447b1a2120efa3bac73701b11dae2a4804f22091d56210849c8e8309fc501473f866a09ca38ec50d0e3300bc1f646fb958210a231ec1950c7a17aa375c1cb0dc309fc0ca46df8d9a1ab236ec43504c91b6e0278de08d7f0ca41d846058032061488b875704ca202c3b486470c0a065a35ec6b10c191aee59c87568d73151c89f46a5855a19ea34fd15707b51a2613486ad055a1b3433f467387ea07240cd466f8642152c504466d8aae02ba330d191232614c41f4465d8186465c065464f8fde12721dcc6ef077118260c486088c9b013c499464986ee29f2316c18522251866004914c85ff0d8c17f42478486091a132c01904c9)))) (q (q (ReplayFast.packedGroup 6 0x183c7f341a18b0a1b1a0bac0df00c606140c3832f070a08b41c388cf0d6a226466088ff021622441b088c11f4105660ac887f048622ac0f980de82b3017419f88f9048a092445588a102b20844054415981be07c4031844702b206d411685c904d9056606f81f100ba018c0f28797061209b206fc8b901be08fc11e88f9067e21fa06fc8b902ea01740318447030e056443f80df113208843c3879f03420ca419783b101aa231c184830b08e6228206ac2f100c606240c382c3058a0354067865b11e2221c18c88fb0cbe23fc2d290d2834322e40c3817502b221fc06f889904421e143d3867d02f601742238189119e068444882f706c223f4378834108d20bc411183b085ef0d740fc4223831222e40ba80df1132061c0ac887f04421e143d388cf034222443c4867d02f6088c46388cf06c223f4378834105fe11a446282f70162221a111c8cf01be226403186b5030e0e0c16a88ff1bbe387408583031181037e45c817502b221fc0bd805d00c6111c22d80df025643ac1ae82751622287a06fc187116223fc06f82230c22185447c88e909062f0206fc8b111fe1bbc4678063088e06243c387850cfa1e7c3d3846d0b060e040b4816f0762037c16f85bd0672221c2348325060a0bf446088fb0e6a23122c1c27500c511b60318189030e0e541788169019a0b345b7445b82ea017403184470312061c19a8329065e463c1d880cd05e20b3422d88c682eb018c1b9836506e223fc4678899066a22c20acc1751172061c0ac8222867f017419f417580ba05d445c4159917201740ac817582ea23e419fc4910c6505d6308861311fe23a424285a908cd056633e88310f0a473402e815902ea02aa102c33502550686085833f064505d62e3846d0916124446e88f90c5217fc37e88fc82b3018c02e8447115643ac0fc831b06520cbc1d880a9030a00140288a4304063c647f4834b0692462c08c405d80c6061c1cb8237073e068402e887f04be095c12d90eb114208140ac889902d2093470b415980c643ac45588b9030a061c0ba837104461e140ac91cd00a2080c1a5834911fa0c0e1b08890840b017443f825f11f2068445c83970c22184c47f89eb11d1056647c86f5115606143c2867d239a039c448834908d2080c10282fb0606018430088c511f6237447e864b0d95039e45581850292160c2c288fd115a0d2c102405d834222e41cf823700c6061c07388a104aa097445590eb11f2056444c837104421e2c382872d00a2016402e889111ba160c0a440e7874a039c01ec03d11aa221a0cec20b0339161e17d846881cf071c0d088b9046e018c0c28187049a37d410588ab21d6056444c8bb101cd116e16187a10f120882126c02d05b606f2073c0e7007a43fc4434159834222e41cb8063148e22c40b788ff0b0e16ac2d3859511d223c422d889081cf03340bd818706e2088401e878b0cfa221c3ad846902b20bd42c988c701ce23c20d0c3970342093437488fe8f5b3e7c7d086cf1f3509361cb81a104a221fc12788a10f5a05bc44c837508e6018c126825110fe093c450825311f21bd40bd88ab21fe4414462829921e52356020919311a9441611b818503120bec8dc50ff86860d2446280b111212dbe16188c68f5b018c19a86b502e209d406f8473807a221a0d0c06303421ad42d585ad08e623fa0d0c25110fe093c126822700c61eb400d887305320682439c185030e37d23d6c5bb11560e7c0318185030e052444880591aae0a6451f4595872e05a42dd839f16de0522239d0ff11d1116e2398237030a061c1b9861504461e2c3c487050f5a21cc050845b0b2a016427288ab041637f287fc063030a2c8487988b921f3185470150f3830a061c1138df496df169c4788063095216b447f85ab11d206140c390f921e6198c46382db01d2002c00e83ef16de3e5287cc06305be19fa879c18721e6089c70d50f39172185473750eb866a07e25b7c4e516dd434e19786e69127224c1394faf894a00242e94d09a1961e3c86f838e810f01e424280870da9174e2e983ce9a0f283432a4d05809a10dc2144d038a8e1a9a406c80d0fda21aa2e9c3d10ba6129a4f2c4b513c928ee1e783cd0a5628ea5f3c40917ce17d2680c29d0e2d33fe09d898899fb00845e64cfb87ea07241d74ac3802e2b0a5c9c02b172521f6016887c99f30c441554cf381b233cc8654b0383522c0c0d248478026211a555c189155533de0c48a6a992b072c64a4973891a3002227c95b0052113c11981df12e506760d1819d034933d618d81f899e709dc07c80c899e300a49204cef8642013c4a24ced83f625a25b1d1910b8a0522001c5490005288e0c48a2290eb00c400c84b504fe21d45b146a589b21a92675c02b248133a6018912096b7115c1ed494392862d6a673c4e513c932e63e787d30f222fde38a8bf680e713940394b5ba1be433c1ed8cb9035d279600c89e48eab17643aa8a6a8007000c000913f076e43da4b7c27712dd17963108b5b0bc93156255865692c70c6c62a407392c6126c3f587f3219e1e540398c2299c741742738ce299cb0fc434085fa95cf0adc573407384ee098c039496389ca258c88c423385c608cc0e240d782ea05e406b48438a8e210a671c063105d337621e8d7899af122466b4cdb8dde1bc43544cd98bf6335e12e86329087210c5a24acd802e) (q (ReplayFast.packedGroup 6 0x256c1778fa11f323e6c6ab88a5087618842148f970faa045c41086bd1f3901b603190eb04e60d5c588827501aa06140c3812500da0864442809301323e647cd802b0b3a11843cb8483090222042fc86211f2d08661ab8447046e08841d88259040101b612b806d043108862bc855306ae111c11b83b104b2088211bc063030a061c16a8df48443080c07680bf01760f5c25241d583aa00f2101c063030a061c7018df511760b743734201830a08820eac06304ea09cc18381d504020354223818503f20d5c1d8825704b2080c11182218b3a167c1104223830a15643748217044322ec701420381260264015859d13861562100c2750b4216d40f9c391220612920eac39301aa018c0c2818704ea09cc4fc838305aa0b647d08f991f363e7c36789090d620a747ce40e7915a22ec81740d598f2018a02ec12500b30e0413a403d80c6016401e80d500ba07e4073828d0612067c0d3405d80c6017401e80d50312016422381f316290626149827281cf0354467803d00b2018c22388b903f2082c107819f07620e0c47f80e702f3066413940e786ca018c0c4818711422c0411d86c5044223f4460878506821e9c19240d5807a016402e8063088e0ca4197817901aa039c58a83b1033b075c0ce417980c609ac1978329066a111c16f82cf162a0ec410581a30352096c004814d81262b8404b40e780b2018c197803d00ba035417780df804e448206ac0d51172037c1b983710479037e02c83091142035445c823b0616221c0bc830d11f61bcc178806304d623140c38221051219f447e846906c20d1444840d580b20c24031826b050600f6031805901ce0cbc19480d5088e06140c380df05be0b3c1d8814d11563e640ea88f904be097401e41d58c02180c47e91a911b90536223899704ae00f601e88a081bf018c073832f01aa06140c380df1f3d039e06a805900c606140c38f9b01ce0e0c16c814c81cf018c13981d501aa016402e8063088e06140c38307162a0a5c07341d5919e06140c380d5188630fc02c8063088e22e40fc836501be3e7c16f82cf03aa228411d82210cfa080446283570762095c01ec03d10fd080619d858683ab018c0fc84470b9209ca06ac05900ba018c22382d5045e03540fc895b0b920686139806281ab0174117802900c6016416d82cb05aa26fc2238185066a0ca41d880d51d3e3f9c0d085b5012606f612d895a8343061425488f109d23f5206ac05900c60b54165844706520ec419a805d137e08bc37288ff11720b6c30a861111d223e412f8ae11109016602e897d01aa018c02c826f065e068406fc65b030e06147d08f9b0dca037a0d0c8c7034222e41b58059118a0bcc0c48187058a1e843c48221047207d445541a180b2018c0fb826e829b3e7c7d080df8d9e23fa02cc223118e016406a8187030a01741178c3f1886037c0318447162a1be4073c35b1f3a3e6454c88fc81bf01740318447065205341d681f105e20c44148830f1156221c45080df04821e6c234834b069223f40d0889080b301744be805d01aa06f41878059046e079202cc0d5030e01740de830f118e22e41b582210f161e1438291cd03aa01641cb81e480b30c3c0318447030a172445590eb03f2080c19480510762097412d80e710fe016444841d581aa018c2238185030e0ce42c1832f132e0ec4455825d04b63e6447c887f04021cb20dec8c711720dac03181850312061c450823b05ea08843c387330f3e075416281bd051e018c14e865b0bb606140c386971f3a1a0c47d41bd805206f206ac0630532035211ec2c311310356463805d00c6111c23d8159065e0534142888701aa1e1c11e88b9162a07c418a81a2847b111c0c38221047a08dc1d840d5850a221c4638159029a23141798189030e1e7c162865b048a0c6406a88fb1132197c161c58d11fd0916463815903122314179879900c60cbc23d8447030a0ec41058244850b231c0ac814d00c60cbc46282f308f60174223818702f20a1458a83b1117208dc10582211156068c33e834304ba11a437a88f8850b231c0ac814d118a0bcc0c2818901be1e843ce8789237e08f445c81f1048b0914455423d874a061c110823b047e08f445088f910fe078c0bac49123d90536031832f06de0db447f88990b5a1ba206fc063065e0cd40c4818701aa0b0c44c80cd01a605b42d388f080bb018c0a6817508f60534031829902ea056402e844700c60cbc1d8814d01be07c4146913a850707c40d1417580ba037c1bf844700c605340ba83b103e70a3418488d682eb0dfc14991f711ad05661378062829b018c0c281871bea05340f9888d05b60b7425488f11b8a381c2748dfc829b06140c38df502ea01740318447029a371416d858306520b441d8414d830a018c35a8ddd11322eac0c38df5174e05d40ac80df00ba111c0a6828307620bc416588c7019e221c18c8311062a23ec46288a1050a0cec1a188cf03e222aa142c1850312061c38991e90b661ddc8df879f03aa0a1434182c4851306140c483470c760a22141c18500c61ad46ee88990652233c085889106b209ca124c32904e509161a1828283e705d402e8063088e07cc1368223052a0ec2111c28f00c507ce0318175118e037c02e8447030a0cd4194918f0116437445883b1005a148c47885bf0b5623fc07a91ed11d2198c18c88f90cf2) (ReplayFast.packedGroup 6 0xec4105826f050635e48189009087a22b412f8230850709bc044806300da03ac19a803d22062c5a137c06300da03ac19a803d0aee15620bbc06300da0ca401e89f900c6022401e806d066a03ac11b8223000a0ca41288b47047a07dc0bb4237847a440c41b417780c60a341788187046e09c42ad8309061a0b343e881770ca640c466e900882ef238c44788c31166239444f88e1112e1bc40bb837504760a22111c08900c601b41978329088e06741d8828d040707640fa81a281cf22544718061115d0016101806d01ce0944228831b000a061c6be8d75044625aa129c48321c1094601e806300da0cd4075823d0112084400e807f048b15e42ac4231914e2324447420380c601b419a8329007a01445a3808901d6018c14c91032245039e031806d065e0ca422380e7076200f419a8089051a09c4184830b034608445a380c300420222073c089033a0e941018063007a01b4197832901ce08c4177827105360c04122423181d6018c0368335007a1564031806d066a039c044819d007a0e440c38573094a13642818ddf1c3a385c5878e0e81cf02240ce820b007a01b4101855b00c60cd407583910652061c11491030ab227e425285c50aea08c4013809704be039a118c7d10a2a00ac04d4203807a018c036833501d60e44044832f0652111c0c382370762082c0ce8203075a440c2ac89f90b6e1c7c2e385750fa208c407342038112018c036832f0652111c11b83b10416080a11bc28d059e09c2101c03d00c601b419489f900da018c01e85b70406094411b8089048a0a6c55d81a104ba18c2128c063011201b41978329088e067416e867710ce0c4c1d84245807a01b410185b7030e387470c8e171c2a1ac445f89090c2a23b211ec5750ab108de0c388bb1c2d080e0fb806c83430a6c0d14089830a061c0d080891be9080638f850505be0da405c80f2811301b411b80630652111c58a808901230b3c100408980c606140c381a1046e3e6c01e806d0b6e0ca42238b1504063e8418d8f9f0112227404886ad04e2216415682cd06162114748888901a204d211bc203030e0614031806d03423e8419a8cc101d60c6c01e80051f36440c1c884a509b22c3c7c9802b0a02026c04484511409088e3ee842a840701b418d8187030a018c0d08fa1066a3304002814b02361d2c43086ad007a1f44075910307221c7c04441a181d6018c036832f066a00f40d087d102de06f616d897c8343080c031806d065e0ca422381a1110a088c16581bd0761088e101897d0341080e03685b70079068603681f7034108061478270834303ac031806d065e0ca419a803d088e08040d091b500620b2c2ac81c10762085c12e8202840303ac031806d065e0ca419a803d088e0b6c01680ef049a0c5411141a184020684075806300da0cbc1948335007a111c28a82dd10ce19dc0df831304470ec412e8222840303ac031806d066a00f40ebc5c50ab106860758063030a1db410c81a108ce120c24086b70402075c7034201830a23dc45b88f30c22380a0ebc1851b8a06142768dfa8343018c10c876d030a28ac0d040eb80c601b41978329066a00f422381850b7616742cf85a10b36075c100827101d6283c505876d04320b2c1d88227034306846fd88791b89088674f8fe709da3f22075c06d007a16742cf85a103ae16fc0318447044203ac1d6887281d701b401e859d0b3e16842cd81d700c608041388185030e0b34167830b1d2202240754221830a061c1108df5046326bc04c420180c601b4135828f00da00f42ce859f0b42075c031832f0652111c1d8820104620eb48794231830a061c0df822104be02646fa4221830a061c45d8f9a840316842ce824f04b6097404c820083af018c14c8063065e0ca4223818704e207d451f83090762093c12d825d013222ec0eb8e16833b089c0ce421985ba19fa0d0c18511ce23dc87c88b681ab23d447b86a1119901be13a8b4904e501b603780d5030a061c6fa806300da08b4113844703420ec416582368343068414a806283e73c5c3588f1a82173c743678f18819f018c14682cb02b101be036806f019d03ae44e888901a223da067c22f00c6111c0c281870342033c7d08275060e2c541ac829706b63e640928f9d0d62330444d88d302162252048c23113320242067c063088e06241468b14812322741178063088e06140c38fa101d62c541838311119622240678e91004e0242075c063030a061c14b835b1f323e74358890881230b3418880ee811306140c387ac80df01b401e80630b420e1410c822900de0884590816c80df018c223806f16222c52037c06304ea0e740c28187045e3e6c0448091070a1684031844701d605b408f8273199601bc14b835b1f3a1ba47d086b1110624244768d570c1e274428d848911a103ae2d0815b01d607ca11bc28f04d90886031844703120ec414682cd04d908660368385007a16840b890dd0432047c0c3823510e60e7c105825304a2093c3c181a513f2009422488ad1c29086603181d585b609d2036c03d00c6111c0c2818701aa0754875827304ea2c441ab806d0b420e041d886e9041a096410c817105b60b7c7d08f991f36355c7cf88bb08761b3c233847f11c9086603181d521d62c4401e827306ae111c13a806d07020ec412c820d0b421ba42e481fb01aa0614002818702b6))) (q (ReplayFast.packedGroup 6 0x246a34bc69701e51cce13083a1073202bc19b872b82fa05fc093471182fe060426388128e17131c38f4709805a1d621e3c3c7094d1c1e25a89608e071f1400886e6889b05fc0c08277089a451237fc45714e51bf60e481ae8df31a1c130866c8deb101c1e746f1801e0d12377c0070fe51b9e1a287928cdb170c33646e58b8605f40bf85cb015e04942aa46bf82fa060435f46c788561b163ec83708d7f0b7c07746bd95de1aee42483648d73086c56f46a187b6001c3e9469789420312343c5c302fa05fc2e58553024d0a2e1d383ab16950016002828a8cfb001452e464f800a1dea325c00515e118ee00287548c6700145664629800a317a305c005157d180600286ba829f00140a745d9800a1ae22cac0051955164e0028af4878b00141e24587800a21b22c2c00516b9160e0028ca28ac300142b0456b800a182a2b1c0051635156e0028a888a6f00148724531800a1daa28dc0050c9d144e0028806892300144124035800a00d223dc005155911ce0028a6a88db001489f4469800a1ea222dc00521f908260028208888f00144174153800a054a1f3c00510c50f860028cde87af001438443ad800a2d021d4c00515210e1e0028a5e870b001456e4375800a1c0a1b9c0050dfd0dc6002870686df0014385436d800a1d5a1b2c005222d0d660028a968697001486d4349800a17621a3c00522e10d16002916a800f0014003433f800a27ea19cc00510210c9600290f6861b00148a04305830605f45654303800a28a2180c3b305ff17542e5844485fb00148aa42f181260264015846085af0b442218b0d0b810b4626684d30b810b3e0028958859b1e8c34342c5805e28da161c317053709540f6429391be15ac2038981019d0a463678616851b076414689008513168c28942858a6a2832141c437137901661bd805884df0a64138426b8386093c0e242598d8a27e40bb86c884a314c429b84a4846f076c09c423184b602b2111ce1708ae383a110c1990cad080e1798263050d06860cf90a70a9a3d5a0cfc5490a8e3d8a0c4c1c105d105ae58a822f05d20eb40b54187842207e20c2c29b112505e61358bad094d05de26084a682df07441fc85648293002460640eb85ce00b40e140d5818603242bf8148814f15cc2cf85c080c707740df403d807a15242a6908e807b3d542a38f48800b001429f8063088e061401e80a701aa05a425480eb04e209d4194832f02de05dc8da81bf061e0ec412e80e7191203b445d417780c603ac13a832f065209c406a8447044e25920b7c0eb12fa0352075c185000a00f405381690a7e12a4253852b01d60354223816f045e00a404d88850b46056424284610b82256c1f084c104b6158c2fa89de82df0614053803d1bba00142a68185007a38220b5c29504e505a65e88f1f0a8e3c4a075c0d5014e018c075816b05aa0b6c0b4416b814e0354075816b0b4e05bc116822702d200b407a8063088e214c13a83110d7d05be05380d501d605ac2df8177030a001401e80e7116222ec0b7877902d105be1cb863282d705bc86e82e102d505de07688270b5643748da40eb81aa029c01e800500c606144df858d01ce03ac2d5897d05aa0b6c0b641598906256c31981dd0c5d03ae014822f117626cc04b40e79fd2153478c40d5814e00f40028185030e33042a68fa0814f061c0c2803d01aa018c19a80050a7e04ac05380e7017e129a06ac063066a001429f812b014e0d640ac84470d6a03ac1c083b1007a061411382db05ba43ac2c6825504b2256c1b081c1104e223401888bb1fd2088406a415980c60a3c05340e79f42151c7ca40a78e7e018a01ec063164200f4031828d014e039c1848a3e81cf00f4031828d04e1029e01e839d014e039c108814900c60a34138830b0042030a067c025034d029e031828d0406033a01ec063088e00f40ac80a706520cbc1d8819d0d92001429f81870afa05e2053c03d00c6029c0bb4179894e01b20bbc1890d8905665908062807b018c590803c81d72d7c031403d80c6056401e817901d606742c182d5031247ba075c005030e01b40bc8159007a16fc002853f00c612a413a85a30b4a05dc1bf81f91802061c45d80ea82f3056401e80630532018c197844706520ec40ce80050a7e061c138806d02ef12a427f84fd05dd0566002853f00c6111c0c38b170536194c29a80a706520cbc1d8820b033a06840f0806d0d3609c433884a8814f018c14d8272807b018c223803d0416083c1d8832f014e0dfc14c8158814f018c197820b000a067c0bc8063014e0b540df40a78a7e018c0c3806d01d612a42538275001614ac16b85630e220b6428a83e707ca22ec2fd8630807b018c01e80898652062201ec03d00c6111c0ce83b1065e1caa01ec0050a7e111c0c3803d00da12a425380e70a561704044847f091612240538783089200940d28063030e001422380eb02ee07dc127896682ef018c0fc88bb065e1ba2075d0390a9a3cb2053c0630292007414c81a88113039c03180890292007414c8c7900f609c40538352811300140c383a9011240cc6be88ad0876124411840e7800a14fc0c38b2500d902260c3854d1e56350435880e680db01b4813854d1e4d01b62a385491e6500f60028187207a1534797400580c6111c0c3803d00da0cd4194832f01d6022411e8251168e088c002823702ee) (q (ReplayFast.packedGroup 6 0x60c0be85d505e10156007805500222de202ac037001a0e9c0be817f07420eac1cc81810e2223640078b81171619b422680c2806f0bfc01b805500b601842ab818302fa2e7402f8b710a261f7c2ee8451012a00ac5ca84571711017e00c805e80c3016c02a803700c221ec5bb8301016a003400483ad021d01860be817f123e049c48f80af030605f40bf8b7700fa0c040f8800901262e9202dc04d0b86172c02d855900aa005c0c1817d060a22140308c3b182a10dc0c88547184e129c2558bb280c3016c02a817d0b86172c2ac80170072060421b8061023233842a486f9139a03444a94305886e005c1d383a107560e641828371187630a42b4c54703210dc62988bc6860b170c2e5855900c3129c2558060823315340c84061802e0bf202dc87b006d015e27386f880ab015401b887b128e2e1402b8c1b009632fc2e1818302fa172c2ac854d015e2ef400383710fbe1d1c215842902321144030809903e2016a145c4e90df1015e00a805680bf23645bc405791b2312202ac31b0d7100de0be817f0c662b14319817d02fe1d5c01b80130c66015c01b8055086a017c4a386e71701017e319860b00720ab45c8805f19420adc641405f830605fc03e830500f207c4004828a80af18cc01b8017086e01562b48190806f18cc01c8037074e060c0bf839919261cac1748c6d056e1d6c305831b128a003403c8b8500ae249402a898280af060c0bf805f00ae24423adc17d02fe1d5e48f81268e57060c0be8885177918ce2e183a10b960e6419b8559015d143e25589bc83231b142144039832200dc2878038832300dc01c842d030605fc3198bfb16a210ec0c846bf80120f42319c037007210b40c1817f00fa2dd421d8bfa8aaf006c180c18302fe18ca01cc03700722e820c8c78316e900e601b8bfb0322300c0c1817d18160c0401c802b012a024c5ff8451043610943eb882b145e479c6038c6117f100e601b8c0b060200e42ab891f0649155e05780370322300c1d0839900121cac19b829d12350c0601b853f0a9a1cac5f04191806e0e9c0c1817f074218dc0c8855716ea006c3c18079055610b4180887b0ffa2fbc5f084ab0e222b045fa4557806e0e841cc804d0d72155c19b88d917ca00542394557806e1ae4026819104ee21ec3438be90e222fbc00b85568d73170c2e580af0c16156234bc76906d911360928127063614fc2264673885a20da2b4c53f0e55143e5f7843517f5064601b8ba10ad2143c0c8803717de060c0be891b001202542288437002e0f043e087d9009a109a0c8c03703222dd2319c30100f1182e0be817f0249174626c84a48b5f0fc43de455786362a6a287c02312350c160c1817f0f05064600d891a82a309fc3b2410d809a0d1201fc04d103500e62e1818302fa17542308094806f1a5c43e887b006e00fc60a803918f6043463680230ffa12ac28d410d807e1a5c43e803902a221ec60a817d03020fd463a802f01e2490426c8b7d0c661fcc3b6403982a21a5c43e85af0e2231d41fa8c6c806f054434b887d074e060c1d58181007200dc01d810d121500fe34b887b007e06440e488d91821064601f869710f60c14610819117490c1634b887b02a20fc40be8181005e1c7407880ef186e136415681b10ede21243358c3b0d9e30c201fc03f02fa1a5c01785af02a20fc443d85c3030617542e583eb0aae02bc0fb9124821b23640f2403f807e1a5c46c8c4f03222ea201fc15103920eac34b887d074e062c0f2887b0b86060c0be817f0b960c1401f890f123204342ac8920860b1a5c43d85c302fa05fc2e58181126e24f40868559129106460be81810ed505460a88191248200bc0138bc28323054434b887b060a30840c88ba4860b1a5c43e81510ba2170c0c1817d03020c1401384630d7e03c4077821b055a06445c48c750a1e1c448668caf0c161dc2182c69711b2054443e887b02fa06045e18b0516e22ebc5d4802f001e07240778345055a2dca0c8c17d0b5e060c23181f70dc905460be818102a20ab40778027001206442e885c315ae1a5c43e8baf0ce61ff20a8c69710fa0f4c182875702fa060435c84d902a203c40138bc7094a19ce2558697123609dc33946b98eae1ae434b875b178d1dae0138adb0d710c161828bae8d7305f40c080270d720ab4077475783220f4c34b887b0ba2170c0be8181092a143c0788027174a06040be85d107a6170c0c884950a1e03c40138757030205f42e883d30b86064424a850f01e2009c1ee87cf227a1dda0c8c17d0d2e080435f802703222f1a1bac1c9032906460be86970402060416f80f309b21dac3e7913d0eda1f2488a90df0d7e009c004836904ee21ec3bb877903222c141ba41918ef21a5c43d818302fe1e0c4bd8c1103f606423bcc69710f6060c0bf800f00222ddc3c18c108eef2a0c5ee476d8d2e21f443d8c1518f62a0c647476b8d2e05f416f8181165603ca34bc697030605f45da888513de0c162e185d508c20c123adc8d90e222ea467d8bbc8ce723643888ba90ce62ef23abcbd909ca2f0a0c8c1c903211d5689e83648d73009c0c1817d08c61ae404a474b8fb20d2a39ad0df068d1cce00c81948df31bbc24f46e78dce09a234bc6f90e661a5c0be8181001203bc0a884a1055a003448f817f018e09dc1a28a208d2f1ccc37c817d02fe060434b82ad16d2) (ReplayFast.packedGroup 6 0x163c28c41eb8f92197203ac1eb0ae201d2343c687121240642739024921313a4276900e92033b1c15c8f0691ff3bbc15c8ebe91fb39ec15c8e8c91f70b0483e48f98fea179a3fcc1c91c2d146628c83d508e21ed63fc87b48aab15d42ce85549083333c420813091ef14041f448f5957a0d22479c8b711e315440be48ed85be02d428285b70cfd0de643382dd06f1145622b89d514ed075e2cd81d70a2923a601782df0b5202d2473c02f166d23962a784c309450b4e17182d30231031606284a491c700ac5cd48e188760f8246fc3f104111a861fa84570d41237621a810e91b3013423948d78552448a393c9a300261c9a207c535081d235619a826c91a70fcc55448d1809a10dc1d448cf806207023bbc02517991a4e09d80768d1f101c2fa86930d1e14d43bb471180261c8488a90ed009203e438845c3880e170a097c72921da01941e0812f163923362de85c50aa51f8e7dc81d11f211f2e1c081188adf159c28f87cb0fc615ba465c27f06b21ffc321439b89360e6c32048c9805a0b6c46048c78b7e173428848c5809a0c920c8c01f0321230e004859d0b42026a05bc00905ce02dc07a41e58d1604c42fd825d03c92306138837986f209d245fc4c5094d0b0e1548a27105e0b0c32a48bb8cf619dc1be8c8886f309ac0e28a9306f118e631c88b986ca217c35346f782761bda45bc4a9094e13ec45ac4bf02f922ce21a9185085122c6011829905e30bc413848af8f7a121c22548ad804a1bd2455c3cf026212241b846278c4e10c430347398a261f7a2e1c3ed07d6170c39c428987da0a241f548a7806221b2215c48907610f1e26283c9078e0f3a1ecc3f500260f6421584d90a7e0efc25584a2914b071c06748a3804e44a2450ca750cf5227e2bd817c913b15fc26b489b853a09c244cc4b50bb10d4e1468299112a09cc138865d033a0d4a44bc939055508ce0148232912b0a64429489386ee0e04092466d87e619b234ac2bb1a110a1614286949123153419c43b7876e11b2447ca1b15b2293a146c2cb051922260a584d901ed221e00488838a022206254887f894a0fbc59b859d0ae628440be45a987de19fc2d4837d0dd121f62ce847f02f921ee29c869890f317ec61585f68e73168c1d84181880e14041f683e900121bd40c084a88ca71ce43c88cf28afb1a2c622857d0ca50bc61bb81a9034e0c241784873a1960cec0ab45af895616ba436ca63150e101c409c5a310250c6632a80230266032413883191662464a431c43d134521662a683249063008449781a70352095408c482f804222d2413c25b0151209615c8b2890370c540f6481380460f341e7847f05a1040e017871901e2040c20d446388c61b9c04d481187ea0ff47ac4807887a07fc4b447fd886a327a3eec12702e204aa3eac01b0276137487a8171024d1f4600d813b018a1c5a3b0c7610bd5143e252853f0a1d1f261cf83a505551f0601783ea8f5b10d42ad47a988ae19b23d1c457070d1e7e0e587328f3742ec13f8fd4810f002404347978882177a3c5c54f16491e2632287ff06b103164bf80c4810f04ec04345d396c213b43e7884916a508062e98a4704011e1e16d91b48f0b10ec23d4751869e0ddc3a840ab891e02aa074c0e913911dee18a81e48ef3002403f47778dea44e45848009062e2924531476d8b3e154a01bc037177118d618b81188be309742f8440f881e0f3a2f8c5f10c691dae013924086f70c6429e919082e30dec0b847638af61d6e243817c80e3122c0384379869e0de408c47578a8e0c923a3c01503fe10ec395c6210ec518fe16581c4893b1e4489e885f04ce127431f86aa889b009401881c1117a033c0d2837f08991c460048195077e09dc45146fb8e6a2faa1d5c4c507551b9e2428230846b0e7c1c9823503f11b968af83648d7f40d413f8ff68d7327740e481d31fe5080e19d82028d0f3aac75b84e51d5919b639a83da8ccb0d1c86f8601083e0f6a324c1c9039e473a319c0191689182e01184c70309175e5158b370b3a05f20c0c59d0ae612ec1cc817d030229ea2eac02702b603c22e9c2010a0a02d409184a88b9f00bc4c745cb805e1ee486a850309f216742ab8b370a9e05f22d6c2e70a1a172a1c4c5ad07121ba22e5ca2b0d6e00c40e288bd0b9623ac2f98bc90cf1172e2de8539122619e22e4c20d044e07e2088c62102220d1a2e1c47f0b8310341e645978d0219922abc4a5134212a2265c4c5030906461e6844103210c3e1ce830f01a912462a3845a830b12442524037806e0612248c0370ba505ae01b816a889b00dc5e943b1806e28ea168c03705a10b5e01b82d6875700dc7d740a7806e029a1d3c0371255020601b8080874300dc5f14399806e2e5a1b8c0370995085601b8214860b00dc3244301806e2c5217fc03714490bc601b8996832300dc2eb4183806e165a0c0c0370b9d05fe01b85c882fb00dc2e04119806e0ec2087cac9096a1bea07dc013136d03462a380fa816b0b7c13a407180e2134203ec16319a501861e0805fa1da0d6202dc5490649015627f80398aa212a201bc05f00aa00dc01c80610dca07dc02d807d174a2f1c2488bc3000e14c428d8b99085a12ac35f40af8e6a0f7a04ac4570bb901f60278ba480c31c4401b405580aa00344bd80370b86172c388805f0aaa07d4057405f806e1c44343405b8b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244e13b875a918f3d647af8f3704fe1e7a454c2b922211eee9208d448df7072c0aa46a3886a27f207ac1c905720552045c0ef011603d233bc4ab044116961fc86fa81d703ac01682e701ea071c3dd450787e229321d8c2770d4622a21b8c6770cf61694489838d038a231c29683b084a71a2c0188a9d04a62f9c2f1850703ba24ec1b88918947f13940118a3e9683139451f4b3d98ba1f3a129c031150e233c1298b0892770b4c08c893b23692cc646788bd04360ab40a98629132b11444ca4417838e233c45e821b055a105a595c6b104ce2c94321831d04724812592c47b0d6210b463848b1916231e2591c2b702a92c7613f8a8096371a2c0f285fb072a2c5e18485a50dd219da1d7c4e7075d2c56203871c938313544e08ccf123246a2474c50d11d12c2e0e8815480e7009465c80728b5f00948fa4073804a01cc2d78bea960b00bc2e14b018d2e243a57ec02f10d92bd63b3885a8a7b143401782c511d614f433d4af383920552578c43d00c127461fa89d095df07241a38359219e44540d8917f0eb52b8638f82e711db12a42cf867e8eeb23b42544695802209fc15d84ed15461a543b2878f00861dd2299c27f0a652b7e1fa8544956b437c86783dd156a06c2492c3f1124915de28084fb09e213142bb8a5d02f92a6654c83ea95bb14040f3487f8a0600bc43f90d4810300c40108080950300445404adb895614fc55f4ad989b2318a56bc1c121c2045a566c3f915971ea478c4ac987fa19f2287c4350a1d2b163058f0e9297252c37c489f88fe227a177c11903ba0bba55fc50309452af658581b0955b151c4624a9b88ae234254cc4f107312a5e15b8a8895231bcc13f827d19192a268b481b095072bcc1a44a7d87e2457253dc5470a9a3ce2097c277025d1fb637a842d095610a43f688da8f1312d43c4459f8b3e440a53cc675167a19fa053c675014e12a207bc50d01ed060e2628afb03060f2203fc01f00fd29ce1908266880b11fc53943c3922e121c1e1840511e2128a246c7b90a061c641e1848d094529ce24383e8922f15d42bd84a28a4f122c48b435b8a4e1b241ad882c94d7394c72c86cf1cad103e53189750012103a1d8c009076122d629588b48be309742f88ad107d51d0e00f90e9232115de3a18577117d297e0be84bf897e110a40fc81f1441297620183cf0792002423f8a8a949300c43ac425f8a0e097a4bac4071255032e4ba80ca878f101c1e34a47880e04ca51fc44714721bea4ccccd121e229da2c5c7df1331143e280850f0f4914be2c5852e8663129419884a88ea72cdc3a983ec944b1e94280833109491f8e3f18a2503a6400a51dcea903a23b3a51bc275069e09c2517c05f077928a600780111ab528960e487e2944307442f44661862219823adc1c90e6514263e092090a121d6a3a9c40b02f90dfe1bf8377072e0e4c3a94a1f988a29e46674a119dc612d476d463584aa18d2506c9a7147222a2505d1b503ee09d2502c5030aae1ee24fdc53b083513de27b907693df40342a3900093d7013c68649dd844e0ca408c41118d9e04424eac7fd1a5d0d4e0108352866300c419841b3836628c24e8c4b519cd08662db82189143136445049cd857236924dec4d903cd26de28987c690bb18cc21a885c93670e0c2544319853a0c624d7c2950655269613a817904e5241e1fa89068c8b19141b182cd85f20b324d0c01b19fd26663e38cc6932f0c548749192931f084c11a498386164642056c48f01591a4629181df0d2219ec2d285fb0a5b14b42884243872e090a4c0c08724811aee19780910231199e34186bb0ccd204e01883eb10260fb24bdc45716c11db62bc876c88d3070c0e281c7043611a2121c25b0299014e029824321cd259e0278dde924f0c5449349658a92153483449618bde0d22234c46910ca08224acc1c5139e277c1cb82ec82e70ae40b9495383963a5230dc82b0c35253e00a8d149293247c2f7876682e705cc5224947857214ca39bc2b70e6d24f62a38754926f009405c829f23260f3a2fac5fb19ae17d2495ccd90be9031606280ca908310d45a283bd09560fc44204763992e0ae40e386670d0217f21c1c68b187a19ec1c189988e3709fc48f460380620de2290c3f903a220042904533802229f2053c533014d155638d80a0848f180c123448d8b3a1d8c2528554866315cc508833085e3008414c82f118f1104e34581170bf61234209492580462c8a490c02302761f5409385bf0b561b541f4917b2341164e02684370b25247e0e988fd80220652231c02708c5016e027805a899f133c683434d869a23f2393c3f50e4d21660278858900f005c403407d8b7e01f20b5c37f02d50b5e00d82d6869b03345e54075869a01d22ebc04f18690c6626a8318866300c42eb405d866201721d3c021074d1a4e00d8692847b167411e435586aa27e243ec57510f91d8e2998762923700644a7463d802218f21d3c19d074d2466345865106b631122d2c67b0b4a19da488c48f1979085608c821503c22bf2455c3cd115604c434585bf19b11cde15d900a8b4f437c39b83dc8a5f19fc33b89a5118e169c297817c8e6f433c39b80d9008606c2487c1ff12a915a621d804d0ad1242e0f781e9061246d23aac755093d242622b8e648f93120c2334571890617e227bcf83108e426a12fc4f702f905d612f81748a33) (ReplayFast.packedGroup 6 0x12ac4898c4496a33d143ae8e8e963f1bb42868b5695df251c3694abb8b062aea571c01912852aee7af8b891ef9250e7c086411f151b4e24a81691e2e00141a583490002201491186d291db27a473c426d808609b47878f4912863d2c0e58abb1e6a055415682b71cfe1c7c28288ec957709b42e849439e923c3c2e88f3506da1da40e4801115e6065415b827f1cfe268c7a845d1928e3c3a136c26d0ba221767b28ac91ecd174613680430ba2217420d8b6f1eb23d7440ec62107fa2f1440e8a2090bb3dc44a38f3d16d20d1c7ad90cf10fe29bc74345d19e2a106c2e8426d808621741368f12918f3d5c5b78f6684db3d9c4a38f39003209b44638f6a84db450c136834890bb010c42e8942948f2ce457149a38a0a26ca42ec85d128e291c21a89a31e6e00641a4835906ca1b7491188210f2212ac420871f1ebe1d047404a47928e3d6c79e8359222a291c7be8a7d84fe1d6a523c34922da3dec50fc9bd14ed2176280885c9287250c50cc35921da2d724a1c5010aae238c6ee48f5800e162a463c27f06b244543ad441b8a02106a42ec4a50aae12ac53e88f68f5714041c187a4883712a42528557220623dc86c85bf08351dd600a87ba8217042c1a346d795323dd2352c64f0d4a4442369c64110823c6a320c4b50a13017c5a244f58d2e231a25fc5050ee912be22b89ec850b10d400c8a1f0956217448d86af04ee2aea136c80524462102085c82b1285010e021810b04da12bc7938f33072201b41b68769097e008c7948f311e5e1a0c78581e903a60a1448f44bf9e620d9489e84bf15de3c9225fcf0b1e523cc41b2913d06da1da40e98f2b10b6350400f90d708da452c25584e902660f442218e7b23b21422136c10b1e62010c1368f271e660d345bb8f24869b101c1b285d9227a12ac15f80090de909b60858f0b00863cc4008826d1e4a0d241b6916d000e01344b38d41114639ec4bd8f2c84db00442038473009a259c6a084bf13f9042e021810b1e3a09b47a18f7f16022bcc6a98df111460d32186c1c900221d7a136c10b1f1a3c7402183191f12182c7b68547039200441b6836515e61da442f82ad032a09dc136831b061a1aaa085c043021613d432046d187e20afa320c02315e60ae45a890e91bc1189e1f88132850b286413b82848a431d5c53085d889eb251c085449989ca23d451c8498891b123459a43cb8a42075e01184c7230212940eb84f509fe15642e386d708320f2a290cb35098e460436b84a509f61562257c60b00850f1e2908346847b3a0c01190e91bcd07ce20383ab098a0f1c543823d0791042e0218f1f170a042c78a81f31e1a0c8e15c8b0a83e73c5418c8f1b06ca202c1308547228645f440286831826303c78b81f3067230743138d030c820cec36886d3095e12cc3d5832282173c7c0858a4716f12c262088f1882173c7c0f9836510be042c681468f961244e43478b1e971727a47884b8580862b1678983b31589251e1b6876903920044579917f032915de13f8946850f15dc57d404380863c3c79182871eaa151c7a9835906da445438a81c900222bcc0ca8c97055a09dc79a826d06360f5c7a7428780863d4c7918f0f1e920a1c7a38f491ea63d541a390df1e9a2e1429f84a909b229dc7a74b85869243ec1b2885f068e20ac7a785ff8d9e115c66686170bfe1092143c87f0f8239fa021c043050e3c745c28f611f1a3dfc5c4c34921f60d9489e835921da151c21a883b12ae0f548a54b859f1a151c1a490fb1a0a354c00d90f51be10a1e0218495050e3ccc0368b77170a3c92377c4d90dde452a5c2c34921f634145c0cd41003643d46ef4b7589561762577c4e522951a8e1a390df14ee3e1a143cb75050e010a15fcb7d07d90ace21b804d17190a1e1ac836d222a1c540e48c9715de3cf435181c915e61d6c4aa8c97109e0acc15f8343050e08e460c8c1723752df626c914a96eb010c24a8f1f02d22dd45bccf1116ef139449e4b759e2e165e21a88c51a7e33ac6ee404380863c747b6859716e321bc7b04b6987e60064332855a90df2dbc7bf45979efe10d41ac83490dba43b487d84ab094e14fc4378df08087010c2cb8f29149b2b24795459780863c9c2cb8f0b055a3ccc5268f2a8b2f010c7938f2b086a165c79289a38692488c4d145979e163cac7998597149b1b7425584a509b218a479645979e163cac79985971e42172c1a6459784ea0c6c36e84ab094e14fc1eb8f2c8087165c156804315e63c4a021ca4d00852b2e25381d7094929361568af290df446c43745d19e220fcc565404386b243b45ae835921da0db439e82ad1e2e055443f8e79002619f45a280430956174406c45978b2e28141ac90ed16d229340e5815505722f1479e4a4d81ea3cea502cf1506b243b45e28f168b2f29345028f6f06b243b42cb8f57165e3d9a2cbc5971d061f061608af28b2f0d648768f67086a255c1f88347108a1f0438c84d91bce11747b48597125528165268a0516d20d1c8678b7096e749046a64b718392325c79b8f3d16df0fd433e4a0596d228145a88af296d30db43b4891304e129361ac90ed16ba3774015800b24822932437d0f50056003443783ea96bb3c445978f1696a30ae41608e7c907b03e441e4b4b886e2314654826496932e7c3b34b4788a63dc254cc4b50c75293600688d91a7d27f60158a9907d9)) (q (ReplayFast.packedGroup 6 0x3d8a17fc50700860bfc7b68f491ede3d9c21a8f690692488c4ab83f11bce1adc2e8897c85ff010c28382ff1ea600647bf88f50c8f00c402692411aa50bfe02185070c8e3d5417f8f510022199479a827f1e9e2cc44d683588ccb3d5401883310cca230217fcf550b9639fc17f8f3505763d3c4de862885ff00c419882ff0ccb13642408f4e8c8f010c28380190062172c32386651ef623d402686328ccb00c433283311696136431492411aa919961a38845055a25f419884d91bc237cc5a98dc28c8f172c0188a0b06620ab416582d50b6a136433286291ef623d4026800b1bda191c6a746658662282c2da82d5059600c47c088f5009a002c6f98d550c8f08bc4ad888505de01a419481f88c6749046a7462f90a20d1a2f5cb9f0691141e2838f0e8ba3136424045079e3e3c4c2838a188a531cd44bd45079e3a010c19884d91bba25f478c8481855a18a21f1c359069243b487d8013198d080e0be840913f9010e0488f0b0086080c4b08001009a377c6a088ef1e4a158c4518e7a858f43a473d89e91e59080e04880430c163c9a021c0910086293479140438122010c1018f0b1e460b1c7928f3317123caa1c8c45709210b1e79985471e5200641638f2f111610dc5c042c79e560a140ff8b808407024479180431e4e3cac1018b6f1e490a06319823d87c6191a101c5010aae238c6ef41e9855a44420d7c82110810246294823d0406010c32d8091072207a42e885eb0ba20d6488a8347219e072c4ed81b1035e0a0424085d90956141a140c36b1832305c7a28f410a8e247c4ae83f905e60a0411c8a09058d174678a8f75061a3cea283c359222a072c008871b0a0e1742240c71b1f150e460488529047a080c02181e9090218bc0e5866503960d941ac9115068e433c31b865b0722151c2ec84ab022606c4131891e8723072c1c88f628ccb0d6488a8f451e7a3cfc2a3885b041211b46a183f109564342317cf1112863c7a240cf591ef23dcc2a3845708da124416784ab000210b41e483f10cc90e4600883f90ba107a61018043012214a424a823d03d20e44396873103960d1c867880109022d442ec8547095629743178a170f3229bc74486211d0d1e6679e86211e7d1cc67868f191e2e074446f81550e3a0adc73c472d9e2a3dc45808de911de352a36fcf591ef23dcc4f48e848bdb3d8c74786d71f0d02460218529047a080c04889471e2a17ae5668f108123251c04845d1868e11cc3918801009a012402385e90bd617b4398872c8123125478a81d102d23c7c18c914302aa45f4156809104ea281c18d86de8a5308f4021865b0ba21e644898f13184a3d947ab8f3903960d1c1ac884f02aa1c8c400911506d60abc11fc1cb00220fe448f8049144217ac294823f152129d601184c723021c7c25280c509fa09124edcf3708a63d7a489c60b04051e6610187990376379a3ccc23d0406010c1a6c2870699167e1fc853388ae276a1a6c5010f4a12942cf84bb14f108f611e820300861e6453a89c1069a14cc48983590bb20d943ff84ab227a452c55d827f158a2b8c21683c907a20fc4006866495c70d6488a875700020dd2562c3650f22291413f85db183e3d6c51a802316552aee7af8f7d09ce2c046f78e8b11463542489c34d0a663e2c13f9111056e37cc8cc8e8e8a673cdc01180111bc243a42b18e7c869b2c544898abb056e0d342998f8a95770d347a24a75847a080c78f834d1e22250e1a487f11bba452c01184e721d239e2477c01f21e91e6611e820300861e644a388ee92270d3474748ef892a3c7c0b48f1b069a3c4478b8f19067227a418d80b51cf11e7e01585c28f330c64101477d9f023dec4f48e868daf115c05742c580562a1a11ec20300862b142e8860b1e720b147b583650f221d0411e42c5858a3d5c352c407163517461018947158913d645d8274858b3d9c1a3834921be43ec7b4845707b600fc1f88d49003e22aa136c4ab0e3d080e021826d0ba21a9410182c51e1e3d2c79a8f5108a70d6488a871a858b244c00c82c50dae0d641b684f521da2ce4336841f11dd0b1600c82c51285080e13686a50ba2010c1018f0f1eaa3d2c79a81cb06b20d1c1b287f5219e44f4537914b1cfe13642408f4708a60ab433d86811871120638e8b1f07e229d2101c04304da1a942e88a051576151c162835906ca445489e848103961e7c5649127229613641a181cb069243ec6828347219e18dc596815504720ab4103867f0efa1b343cc82030dc912067ac8b891ee10b162a383470692433c87d8d05058a12045718a6f1a8633ac6f04ae39a4e33ac6e144819a96006c87a8de8858b151c376871d08a2120441d89fb058a0ab45a34abb9ef22b247c046a58ba209b424a80430d4a3c3c01e8f551e960d9489e8347219e114c8a582ad09b219fc36686e5063609d2352c26d0d4a251c489c49502d2160c78d46a584da251c24a8f1f02d20d2c8be829d02520c6c35586af18aa11b22e8c26d00861a9478785d11e6a244c7a8830d84fe0c3247ec1c911f9244e4898f548da71a2c58f46a584da010c3698aef0d4a2b8c5ae854715752d762a3834921f634142c18def19d63542352c6a512270d241a587f122fa17648a584ab09b2333c61e86af0d9a340a352c9130d1600647a28f630c7612ac62282770d4a3e1a489c68b163e2d441ac85d9222a) (q (ReplayFast.packedGroup 6 0x3d1473e8f391e6e27a479f419f80622a742e18a870c06136400f84511e8a3ce43d9804d1a8505665c58f1881170274021807105ce0fec1c6897d011605641b881ae82b3010c03882e712fa3772045c04300e20b9c4be86331bc101c6021808b04c201c435181590366070c6f88261033e070e014884083670564351807100860ca42d141598d4602748cc87611be246640d9407182b201c43518df1036737946f98ded0822379a038c159013a010c045895b12fa077c35180711e3a3d847c68f6d1f0a3dfc00889e90ad216b47464071855a08bc01482610a464664176837707020dfc0fc8093003e07ec0388701038606cc008878c83871a547b541678b6a059c4dc4159813a229c021408b82b20f2c0458f451e863cdc79d834710563cfc3cc84570521022e1e581590086075c3ba8df10116067e2728e81033e3d5a045c02d05b607140e1826b03de022a3bac02912b625f411782db0a0d148e78f8f1116123c4a0ebc3cb013a05640eb43cb82b2010c1948de100860f2c19485230b4737c46f98dc30be2379a291c0310f0e089e16d8227011622f40f7c92703dd0f2e1e5809c865300c44ad822f13be0e5c1cf824304aa1e1c19b81f882b3010c04e81590652378402186a31bca148c2d1472d9b86379c00885628b4737c4272c34721be37b422b84e514ed148e016852305b621740e244e596c213947414329808602740ac895b12fa077c0ee860b06523d147a18f371e7e104479c4329845e0b54144c119065207e41ab827282b300c454e85c3150e007c0ac8de112b625f422e82310b6a22120acc031150e2a742d181590e5a119c43481f3156105660188a8702b20a240f9868e8d2b3d5c34a8e82835f37bc01681ae8ec3010c524809c8e5b00c43478a9d150e120c2d1846686e31a2c1b8472789ce24f2376c4c7094a460436fc4d90a7e1452351c60b013918ce0168378871b0e34173802d0dda03dc2d591008b5b228c6a9455d805244a20cfc19f0ac10bfe274914a83e707cc14341b396823d7a0d7c27f00221992056c1b312b9027602182ff0c6602747aa80ad1e8e06bc73f89e91e9d06be173897d1bc502b601880ad1e1e00c42d683791e6a378c1198b9312b625f4117816d038e090c156809b0eca242c13f8c611ea102b63ba8f0e813b18cc17f8043015a15741e986a3035e00a4119895b12fa08bc0e382e7029a1df404e84350e4d1a8e16e837904e209d451b802d09ea09dc19786810626277408c8971038e077439988110ec21b7a2cbc5470d8d06be0d785971bd906be00c8de11bd60d245008359244606bc6f7459788ae19b46f4455d815a0bfc31980431e3e3774098c97d05ce23b478c40ad85fe18cc021859700321a8c7ad819f086a222c7af872d1bca08cc4ad897d045e0b9c0a69241048602b42ae813113bd1a8e02186330b2e1a8c01888508eab12ac48c46a3806216b41198b9312b608bc0b6814d01364904373459785fe12542cb463385fe125431986a31ea6139401e87548d4721bc2728b770d4508ae014822b154d191e272864e8c670bfc02187b10c663d1c0cf8f5b086a23143df463385fe125402186331ea600f47aa88d30002191c6f148c78d8e265437c4647845e256c7a781c70c7d18ce17f80430c8e00c43198851918e2142469c491069211443f88b7d1455231e026924113d5191e32388508c67256c0e3822f003200c4428804d118e151c319863f87ae0d6418d9115190d17c62a38560851300c4117895b12fa18fc3c3800b03ba17c416a82ef21c60534194828903f201a405648c799d63552434c52305b61e1c42ec22d13ba09d2428c03106922e345cf88508f630bfc24a8f0f0b2f3c4478b81690b2d0bfe17f8f4900861ec478947cd84fe19923d8c8c7003200c47b38435075a01349208d4885ff0bfc0218f0f12c201346f18cf11a891ade3d883db09561f3425387d914d10bfe17f8043144a0fec35b885d170e0134434843511a610d44988aaf11df32a436e48d3805208cc117895b029a071c04e872690d337ac6788d4c90bb00647ad88f5009a1efe6f28cf11a8d1eee0ee89708d6f289450c43fb8a0a2b8217fc2ff07f621747a4455b886e2e321fdc2ff0086156c78e8f531eee1adc7b08f7f086a0fec6f887bf12b620047c281c711a51ade02180311be21c6c4be85b5066119961b2836d0f221da4434455b85fe010c2ad8f4d0d6e19947a346b79e963d541a388451e9a010c0188f4f08d21b3c15686670cd626f47a8455b85fe010c50286b70692488c3dd855b005220446f5843512ad156e1a49223178a00647ad855b10a310dc5b947bb9eb22dbc7b846b780860bfc50287bb0d6e0d249118043006221fc4208bc51bd52106117871b12fa273c1c082ec8d6f3dc41a484352446255c1f88de90b9e08bc35b47bb808600c44608331055a16d426c871b1be618a46f6471b910a08bc52d895a8d6f233c01885078486277a17fc2ff0a0e231c7a4450785fe010c2838f531e8e3d34332cf4f068e437c3328e7f005a0d2487d8457007e1eea332c97b1e9d141e17f850700862dc433286b70e360d248b69223165e3dec398c45713891c6e7ad836d0dba1da43ca84ab0e361cb60148de48e373cdc00c8f5d094e129429f84d907ae21a413186288d6f232456584ab0d6e0fd48ae46b78dba3d6a332cf8116de) (ReplayFast.packedGroup 6 0x222e15d81532222248c701486f90ba33a40c141038f72140c47384670b560f0c081485d90ba21a63058e0c90bb0204709834924462f1470a42938a02279c00387df0a021b1c2148451085a23dc41b82930806029a2e7c3492446173c3dc83f108a20efc56d845a90af0aec304899d222102f601082a9054213242679132810302f4040885712ce11ca42bc0bd08e601346888211100621460f089a08fef10dc2eb40bd8bb602f2234c03108d1040e47381028cd3171433446a5802e2bc2207c5cd081d090e1278242861f0c54187425384a61a9207bc02f01ed1c6611689dc86b716041ad46a1809a27aa324c0131451038e07189828a73004c52a44fb8a762daa260c1cd0c9108a600986a082ef060c1148eb91f4205dc246c04308bf013c4b04177a1ea221c81f82bb222209fc81e81e702ee080a114c1830452010c2a6848d11c6114422f448d891a0c842a6804f0056117c22883ef04061304089836e891b0c842a6848d1f360f5c7cf448d86421534316903b07ae40d222fc04f0d8d08a6015822902ee2204101c4f1040508a687a8887005608a47488f9b091a3e7a114d0f5110e00ac22f8eb31d6e3ad413f83590c5a445418d8197032a07ec0e381f90452220443c84d90d020f9a22fc4fb08be13c4101854f027e14e4095445f8056117a27dd0f5110e00ac81d9035091b0aec31484d908bf0fbc1f68b3708be102c472817c8307060c52484fa8787140c38c83c30919060e0c180bd0a0613ec4378a2a830702f40c184fb1c4a1f2428084d91cc63744730885d1cb91f260188a2b166e21a227dc0bd1c2510ae0c082170d1e13ec21542178756085a215c42b00121f24543442b880e10ac59347ab8d1e25d456883a50d31077e02781de817b21fc05e42818d620a02381c409081615fa05ec183017a1fdc021804f1c1638746fa8e17064215341eb8e1b0f561c0c70c47f78fee14042548883094a14fc2a884bd0afe102447b845108fe021c62686c68fef382c6e38e1d1bea386c70b82bb0c52444426c827f03ce386205ec8a7017a1cce1fd804283bf153436340bd90ae289405e833109b213ec42887f70d02077c7048e0707ce380a0efca25017a215c19884d909f6214420487f714821a040ef837b08a2120c2fc8107038e14fc250888b0e661d9c87d883b1cca39a41f38e6a9117387c71e8dcb1c7e0aec44540bd8062002c281920911ce119c8fe815f024e02f455f48b78016214427d855107de16ac8b384a28e671ccc13b865706c2031a3fbc03117cd060e0c18e13006223041568331144a13647318e610c5239722a2cef30c523bd2177c3350e7e26c400541838c16060c6fa818305de140425484a509561fdc02185571c1a15141f447f7894a172c240c551066a1cfc5af80bf13920492177c18305de010c70e804f0a9a38340028e1485df0bbc25284ab0fee3832177c4d91c3a386c70b848116bd060e512818305de010c02788b71c7e23d473548b780622304156833109b2289444588b70c5223d473448b791ea3992445ce390c5238f2177c03111820cc444684fb10ae28942e5888b02fa1024177488b8a9e1ad2177ca4108ce120c1778a508a8b0fc44db854485df0b5416582ee865723cc2a788b685df17e4177829706550f0e28183c3166921be28188e7005e21a623385bd11d5060e018818290a305f42a7885083bf1a6459981df1179217615d86288cd304fc3344851827e1f722bfc17d0a9e128c2bf87dc82ef153c0bb44c58a9a116a10bca63150e131427d8a5d08cd060e54e8a8709f6085c4f184670906060c34748418b7e24fa38ec02b0a1a1c742ea88e70eb227ea41fc04f0a921b1a414c8d91abd204622e8a8a8f7f0a8c8c947b18a921ea62368a6106491e362988a610a351df62a48694844b20fc112410b88ae042a08bca9512e6045a101c4fb0405104e0e384128eeb013417e47618c4e0f6a39ac4371b0d04be0268437025d0bf600387df086e341465482fc8e5b00ac531472b803e170a394c02b10d91b7e21b888a8d7707fc21e812e8d6f006400a8d928c1b072c59145378436213a1b9c02f1b9d01d67658505210901961b98729000e20a421d81ff0c1a14dc032827f00e91a5622b845a8d23296464545ed88ae264a2f2c4570d6d16b60988e388b4745b4518456f89b2220229cc31b0c59148e2168aa08a0f083408c44e588ea15ba1fdc04f08e50f2e21d8530871b1f648a1412f825e0dca1bbc01708e50dc63408678831f44440c7815485cf00bc3ac42919bf2005c687426b87e21792065c4ab092e032a0f7c1ff0a6d04be097853683af0ff410441b3802a07fc39541af87f21ea20cfc3fd16f62f120a8cafb0dbe22fa098c1070dbe079a045c04d1a8901c639a89c48087010c038808b02a204c43b08de51bd20d643fa8ded1bd60fe45c7415985ba0de413884f5001216c41e783d1090e14e420c41518052256c4be822f05ce141a098c7610d4601c402181311bb902761a4835903a61fc43fa86d11551022e0cf86a30086027403888a7011605440ac872d1bc9056678f8f1302b239e20a8c95b12fa071c1568131138205440d7896100021d9413f8e8b1ed627a47c141af8bda3dba0a8cf5f00220542098cf1f1e2604c4788419f8116027402180710d46067c0d782dd00c71a4451b8275065e277403186ba835f)))) (q (q (ReplayFast.packedGroup 6 0x34122e1c04b08e516c649391908273003c09c45ab801e11ca2bfc01d042228ca044c2d5011115660e983fd0e220d622abc79106c914060e983fd0e21100e43d85f68073182c20182f10071106e18d8338869b004c20d42cb8436060e18d81868303004c7de41479f2200546b640a7802225da01cc2cb030221fc28080390afe14d4252814703061e941a685570ab223dc2df80a70be6200a2bfc2cb0302100e2788038830306041a6850115f6060443f87a5094a154425d857f14f2100c47b86e916ae0e5434e457180223f0a0c1c501094a12f43d2887f0072003409d85510afe060c4c08079091e23da0c1c5010305143e0078d448a070ae4202c15517fa44421e1c013001e35b2165c039001a48dc1654323802600447d1429380220a4a165c3c3080a00e400680131b9633a416583231b8d101630583c30072143c28184050a9f004c70f45358026003c68a450f807200c4009800f0865140e0098e0c89f337d400c8e0c85230a4400c894e878700e400684b909e22cd41e1842d0086004442c8e0889e300440098df8897300440078d0e8907004c0078d2e88cf003c695442b801e35aa20dc00f1afd103e26482c2880b00345e643e9801e35f2165c5c307560b2a1f2c013001e366a0c7c2b9031d0f0e26383318e2e26344bf84a485f7004c7e1429380263e42040c3210101024600a8d9881031534559403985f6182c01c8501066221fc25284ab1ba614246e54039812201341988039010203f4017800b003a348c68982b90b962c2c68d40fd9bb2342c6e4801d04220ae45814091866221fc04883c31b950246048803901fa0a4a1e1c33110fe02041a4922322861f646638dd281230bec04880fd10fe0f92048c08106620fa41e182cb1b9237546ec8ddb1bae02446e843e981020f942e78e391c7e38f470f8e3b0d9e0ae433385cb1c690f9604083311b9237546e98dd91bb6372c15c83e4864737246ec83231ba10cc617d833100720fa4239804d009e344c6f082110c1614040c185de87d3020401c8331110e2f321f2c00506b218a429f90ed09b232742514331810200e41988e2d058211cc0aa804d038e200c6894331810200e4239804d06610efe00e821116050cc615b8365179a2124004801d1102347c6928bd71a4504e6387813914450a6e0d3829b03510bee178803880bf017c1df413984ee2292078c29f0271021e19d82fb044900e601c80f1066203c43d2853f110614040c083e51bf20d241b6922321f6144c20d8d050d4616744f180871a1d0f9601c894701010cc628084a5069a1e942a885b081e300e404081ab06da144c0788042850f10d442c40f190fe177201cc03915ba00e40788e2d1bee02041a492230f82372428185cb15f612947128e1f095612e210bc04d1a1d03c601c808101fa03c46fc8e071c06382415c8e01069218a491184d918fa2d1207ec217050d03c6040887f01e203d46ec40f18eba0202048c2b901f900e601c809110fe37240408359222a37446eb86eb1b89024601c80f10b9637242e58081030202446e9850f1b9503c601c8081035603c46e48081035603c401c833081e3140c01784f911ce1ee423385ab22ca03c4599830b05d60e5c3bd88788663376407a8dc4859710ac347840f066245ea01cc0810072140416583e507d20ab433d86811c4a38a47138df706b2072c31088f887d3020471286fb1bed0f961658081056e02041b681550e2a07245948dfe859700e4280808103020b2c15b8e271bee387c63e86dc859700e404082cb15e637da165c0cd010211cc048c1ab009a013c04881810a021e9425281830956154438188f7130234746908d0f0c0a345201cc08100720b2c06c815506da1c540e48df7104a37fa01cc081059600e2198c4830f550b2e15b82c11c5900e601c808101b20a7404080cd03560db42898091116e22045f384d90d0218ba01cc08101b2020406681ab02aa0db40e38513012200e4340862f09b212a4252854f0aa214d40be87030ae20fa214ec5c50b7a13c43a940398bf6102420583e5007215fa0c1c917080a111206cce2d1ce62c74703408181b221740408a25053a036442e803111820b54165818301130674044811883071a240218183009e217401880d911820ab419884d9144a1a0c4b08e068d13217406c80310662230444682ee8d071af473686291ce919d676b86bd1da9182677e86bd1df50a7626481e709e2226c14e8c90883712945d183e8869b0d3420d45b18e7e2d7c2d882d90dd219d22eec60902762c842ee460980ba0cd403745dd866a2d7c1bf806e877b10dc1ac90ed075226441de45b9a482342a20bc3030691036642e8a2501b10f9e2a685dd06421f6c3c8885f0d11036642e808110de03641f382871c3e2b2471343e781b238b47178e2b068e20044228e2906962a9434186cf07ce105c26c88771865036667480d88b3338ec081d1291a4103f6367866681b3040c06c803112b203f41438473009a10ce9208d1481fb00c407e8e070f9a39ca07ec0fd1c1239d46ed81d304fe0aec3b240fd806203f46e287cd1bad03f610d8347111621142288a2b09b224cc5a98e6c81b3040c1fe80d90cfa374a06cc3fd0062036433e8e6881b30ff415d836d06920d1c39e85132446211406b83bd085e10cc44084d901b2036c304866b01fa166454f86f30b71) (ReplayFast.packedGroup 6 0x108429c8d1a86e70d2401885eb171a10dc68e424784c210ac09e83490fe21f2426c914b1c7d067e706876b1d5104de00881d307fa257429c80470bd2091c3978136827b03dc01c813d033e1ca46fe433b89ba357a0cfc03901ee067c09e8fd103a2055415b82e71d310bae02686f0833f00e407b8f95149204f607b80391bfa00ac7db801308e601349208d5e81ef00e409e80f7033e0bac58a81bb0eba373a175c19f01ee00e417587291cad0bae07a813c81ef04f40cf82eb039200e407b8b87109e2bcc1b6804d04360ab43b4875b12aa09fc0fd81f911761a2c72a8ceb1b5d03de09e82eb007238cc008813d007211cc579804f055a0adc0218ecd02b603da175c03905d62e1c579804d0572395c6758db085d703d4846413d827a067c01c8b4f10d904f601c813d1c2200e44b0804d19d635c20cfc5b5033e00e457982b70eb200ac1b9419f8b6a004401c8473009e010c0cf82eb1c9e2bcc38e82b71dcd0bae01c85b50022067c239804d00722bcc1b682ad056e1da448f82630a7a0cec6758dce833f06ac57982b905d642e485b819f211916d601c85b5203a00e481081d30692114c9119023203e2f1446f8133200116d60188759027b2584027804304c204f42da45cfa48235c2215c5cf0062256c11782e113be0e7c12a825b03f222140ad83368607490468c413d807200c45768303027a10ac729804d12b62e7c0e38af4827b00e40098aed060600c4335804d07ce256c117897d038e273c156837f03ae1d946d4827f03ba36bc08c832d027a07e409281fb02b60a14035466b806217aa333c22f0c5f056c2314303807200c46d5804d06060d222edc32d03f1172e018822f139e256c0e3897d0cb618fc2e782ed129a0c1429f86668b6b00e48008fb7006238cc4ad81c7211649046c9858d8d2e216a2b7c04d1a25063e0c784728ab7136409a429d8a8e0a72061c0c30191151602680d08187227406140d18a8e10dc0438b6701a110ae01c8dac877b01341de43e7809a34621dbc119045a0b82002c00520c1050e00b8142875b0d2400b843710690cee8968d32860700e47e9855b1b550bbe3ca8bf683e707cc1f342eb98ce408215dcbcd1b9d0a761db87568407319447f8eac83e7136449641b3802e1b7a01cc87f00710206027808082ef1754527830b05d61dac1bf41358baa293c185837f05d5022e00c80171aad01a621d88c480b330146594039807200ac441806905e20162044c04f011501be146808880b304d402c803904061e2c0374135807200ac440406f8072010c015800b001a0fea02cc069007200ac005800d026a1ccc19a806f00b20bba09ac039005608bc505895b0e36277c2da825521d5021e00b85ca80d300e4015912100d2021c7d881351b1a055e00a88d881af07444274087807200ac3ac8135010e01a401c802b01ae3a4c7618ebb1a5a243c0268b4881af00e40348087026a0c8c01582c115e63e8c7d58d59086a01341d6408780d200e409a806b1ad610ac0348ff51f1e3fdc026843b010e07cc7f986b90365021e034803900560eb47f6406b8056021a034c039005644840358069007200ac0ab81f301ae3a8c77e8ed70bd601340bb4157807201ac034802b02ae3c0c7518efd1dea072c3a38177a48234ea0abc06900d6035e01c802b24820adc0708473009a2bcc6b3406b807200ac89080d700d607cc2ed80692016004c0bb40d7807200ac920808680d701a401c85cf007200ac3ac8f9f201600e40159241169635ea034c68901ae01a403581f300720ae4015813515e63a5474e8d29009a0a7209acceb0071035e01c802b224200e40159241007201ac2ed802b01c205dc043c22f12fa273c1bf82ec80d301a401c836d05761cf406b836510924444895833b0056220407084d9010e11ca034c68900d1036e00e915080d30aec0358ad303e601ac03485db052605da034c31b007200ac117897d139e07e4176837f120a01a4005406b8d1200e4015875900d6036c15c803915a60c6c0ab836d0e2a00ac0aa90cd043607e40fd813506063bdc2b785448607325474e867b1d3d055e0c78976826b254c7674115809a356a06dc06b022a0ae401c802b179a44ac1b683652222003419d873d000e212406b888109b2021e06d8086822b163418140db8cd604d406d86d9022a055a2c6c06b00720db415c873d01ae0d94424911122560cec01588810026136428980870cd604d406d86d902ad0c0e03580390b9e18bc0bac2b90fc60552035c0390b9e0c0c01c8eb31d721b3c757802b1d621884088821b06962a9430b84510136025c2c6817500d64484748468f887a14e2035c0391d661884367802b0c5e3aa42b5800b1a5610d40358b128c5f06ec01c45cf8c5e070a181c5cf06061a2601c868380564482181c0390692070c01c802b2482488c181804d1ae62f146ba45cf807200ac89085ce8c5f00ac117895b12fa273c17691b70702061c04d86e70125173e01c802b0eb20d944248881038613648068b53200d0d9e02783448657013c181429d870e219433e41f3807200ac14e85cf065607cc01c802b053a173c3d58a8685fb005c17e4087856e44ac3178155069244441a386f30e76433c06d90cd06ce08ec0434283802e0a0a33dc43507c1199e0b0812c8c0b0f0435289d48bf7071c46f45cf805620422e5c437151a)) (q (ReplayFast.packedGroup 6 0x3f5c1b28339101605540858b25043e0cf426043df866a13721e8c04d001e10ec52342c189da0b0459e8b60877326fc014855d1fb2002c6af84ed001a19920b4d1991bf902e636b80b91d4a115c2a3866b1a52007c0b4842d059d05a61e883cd09560fc434f88da81730ee41ef82df16be05a405c436991121c3205cc2df16be010c05a831b06d2008c22b883f0bda013c38687d70a2a052c86f84d907b603cc1f880b9079d0f7e7d98e930a8e115c6fb88a30cd635621dcc6250c5d0cee02787a883e7115c0f942f78f262184134890d0d5908ee22b8666813f08ec6fe86d7013d08ee04f84ef04763edc4f48fc284f30fe413c423b87be12b41ef8fdb08ae169c7ca82b70476010c1908819012908ee1ef8fdb08ae169c7ca82b71fa618343358d5f003e0bdc26c84df06760e248f58fd70d86154c1b283490d620ce42d0859d10be45b40aa82cf02161a9c18e89d707b608ec0e7843908ea0ee2306c4570a7e0cee7e9834921f644b401f831b0675169e2ae8ca71abe00347e9804d0d8a00fa1efc4e708ae205c5e8816907be150c4f48fa11fba074454b454380521c6c4be814b14e10f7e1ef87cf0f22205c29f84e7025627a42a18fa1056e1f9c439826885ef0adc2d38346825708bc227832d05ee04aa04fc09f1f6e3a543068df887330e648b08b288c1b115c7e185470cd61dac6ad409f89de027c6fe84570c1a007c70486678a8e0b3c530846c8c23151c335460d9a1e003c306409fa3323a64752809f0086013c1c8409f88ae3a942a3866b1a5244a43338e9122b613640d78e9b1d3a3a942a383891d420ce41b286b10636217c8a1810b08ca340c4028611013d0e2661e83830d160e24093836112a119ae026800f0d8d199e2ae8ca71a5200342b48e9c86e30dc432144ef89de1b5c7ed8fd908ae174a32ac457107d13be2778fc31f8210447db44ef89de199c02786548ccf3f6c4948fd889df13bc000800d0c5e43a46fe86558c8e0e447f544ef808618bc32a84ee8c5f18bc74c44ef84c213bc22b8dfd114604d46af84d90ccb013419f44ef84c213bc7f584570a8e456c70384d9114604d2277d19909dd195632a8e99005a44a441446558c4a18be75184111d4918968cc84ef1c0d18367008e090ad2343a1f9c3f30bc90f663e987df0f8e0f622f5c0130bd30fd42f2c34721be0f7463f805e8b973a547d18fc30ba63f022dac3f50bc916ae4d88272816f141405b871e8b2318047cd442f88ae01c2128c251085d103620688b48abf013c376455b8a0a12a22acc6c70a3a0cfa277c4111c1112b60d78fd088cb1a4c04180c0885f0c443a1442b931a0c4444b440b80521d621f7c04d0b550f2613883c909e90fb634588ba879309dc340864287330fe41ed4279903e2ca209bc54706e502860188759014200c40158e0d0ab2384a050c13712c20134123804d002249046b980a11aed091e9208d6c826f091c4b0804d01fe04f49208875002218ec332834706b212ac13b827d0e46200488a90ed026e346c6db897d0caa19c434688ea826f00440508bc5026d091e4b0804d086608bc0d6c95b02e725f44ef82ad04aa33d456940ff835a05cc07f813d10da002401586f516ea39da0bac0070fe61f7c0ba8009164e1bd421684ab048d05d62038a63150e13642288174835b06b40b980ff027a072464b87710fe221b4004802b005e1bd42558cc911b6376a0b9c1ad04f205cc015802f1cc218346ec4279835a04f415c8173005600bc0c786fb0392398c6e8804f009a151c3488ae90086346c0a5831b0181091e24d842709b211448bd41ad82e600bc01580310ab604f20bac49b084e12ac21683c882e71d6407fc13d07a6091c0b9802b02ea03d407f8e7682eb05cc0158247027a38f401581c9192e1dc43f88a6d05fe38fa0b9c247027a0f4c0b980f501fe49041bb8dc081ff006431d84ad0392151c1ac8af306920d944278721222a0ad415b82af0fe2217c3ad8955229609f413182390dca336c2c884ef0ff61d1423280ff02f601120b9c173002211cc026842a82e704f4123801102ea07240b98c970ee21dbc39287f1068a1e440268c2304f210cc21788db2296145c26c84e907da0fbc1f8840b073201242af81ad01fd10be9208d9a82eb091c0d58174848f091c09e842f005600bc2adc3490fe2387470d82ff1b8d10be2178247027a09841a4814f0fe2010c920855b056635f42a3914b09b204d46bd85611a55156e6268e1d01a23442217c2470b6a091c130813d007240344f78e0d2482402c0a783490ac2010c3f88ea90ab6452a1b9c94b0d8d091e123842f027a21d4018801904c2053c1a4866500862d9413b84ab15da17a41b2885f06921fc40188373009a348c68f8d211a4a1b3c5988547057e1a9c2f98b58885f04f4008803104c2053c0218031248210bc2e585e992b608bc317806a8b9738fc68a85398a8e01a2217c0312482424c84b90991c6e172c3338b30885749046cc4247848e0a4c215842f0056384c01580a11c2d10be21792411ae60dde0268376885f0ff433e902f01430ff433e81d306920db41a3872524461da440085390286257448f85e9085e0d0c31282070f021c1405080468857091c21585b580563832215c7e306da1da49208d6d10b64012123c13d048e098421580310692488c3f887c909b2127c9208373009a) (q (ReplayFast.packedGroup 6 0x33ac021811b12b608940e3804f026e411c6bf885b0ed22e6209bc97d055a256c2a583210cde2acc26c814b14561b9c442411b80d6031c0d580930086329c112800d007a413c07f80a113c2046a063c06b0052031c3ac8043009e04dc8248391208104de4be82ad064209a43c98ca7001a0d12063c06b0052329c0218759001a421c32a909e812701ac014809319d6329c112800d013f04dc7e140938052027c3ac8fb480d7060401480c7045e49040e78173119e01ac0e3812b012604f46c1906320be1d1c8304173818e047c0149241194e08bc4ad809b035a41840e382d91b06418c3a3905e825704f47d3411f813e3f12063c0290eb2062467590f5039e256c12181c70126031c08f812b02e615146c48d8703ae36120b9cd8f0b2641ba095cd7f2092411c3a39044823f3e8c6ac85931f51031e014818919d6073c87a8243045e256c0b98093972633ac1178093039e00a4095844f169a154c091811f0b6215cc0fc8357018d04de08a8136831306b40148759045e329c92081cf038a256c16c81c70312114414482d5a08236042c9905285130a24824866d20d50a2601d80af051107160149241045e026e04d815b012506b6014822f194e49040e781ad05aa0b640bf8188835b08bc01481c505aa04ac0d642d5994e006c117809a838b056c23c81ce8383058c2a9417f938605fa03ec59d00f9026e01481c5126a0e04049c0290136024c37381c0846708cc014822b0bc6246408c411b809e08bc46781c7005219345cc85f30e9a1da40c981fb03f20c6c8db811b126a052c6238b5485133b0c76087471a59090e014822f139e46d403582ed066609420dec1bd030208bc014897d12b6273c16a824305110e0e834906712ca18fa16cc22f0052113c115812b17b6230c16c855286df186c1a34329880617e217dd05f208641845618d82831308cc0148a13038a2db40c442d98b8e270c59d42c18582294c52b860f0fd10b0610d87e90c2a184c57c4297809a0dca13dc33503a905b62df816c84a308bc5ed80290c3217240b089cf02310896453832882ff16742a941798dde1cb208bc5790aa502d6920833516be1cfc0bc80c10aa203a201dc03b016a089201dc11700760ee4278403b822e000404f803b08ae05fc021827b098a0bea0bfc00d0016329c874833516be2c4413d8649135e11942ee820d05b2046208bc0b5022e37e422b83d0822f02d40bf8251022e010c39c8094822f027c2f5803b03021cfc13b8b5f055a0cd45888457016a3a547c88fbb05823f0416c8297022e3efc1b283490d620554405916d0c86071c67283da852f1f8c2cf8fb884a3115c1c18fc282ff115c05a803b013e23240bf81cd008602543eb90df138a02543ef804f16723e420bfc8c908ae3f0c7d081cd0086013c59c83d8822f0a5c18090eb02fe045a0e6d0e9066a056c2d54181845e2d7c39f90eb05aa05fc4ad40e796be010a01dc03b1fd23eb41288f190642039c0e6800d013e06042658fe506723f7a128c1cd0076380c006809f0302003c6b1813b098e4434128898c863f131c215910c839b00ec0e682259f7a0fd433e8fde80cf019c0e7c15b067d073601d8e0300763eb47f481cd1e32039c02783210d8e0dbc22887490236052c5078590839b00ec7d68fe918b2316c04f840b1f36466474f82b7039a01346b19111098e1f920e6caab128a1c3c18e831f039a073c11243df869214fc8b684eb14ed0f4613c8e008733153434a403b88ae01c401d4389809a04c21c1c2791fc501062768b528077010405a8fa31bf2115c006800b004e00a474a8f91056e0d240aa916d00760f6a13dc0010dd902ce49283da8083115c1dc8fc30082077c0214041877237e404f810901660ee47e18fa31896115c2ac8115009a1dac74a83831f220adc1cc8fb907123efc1a4912d222205548b6831b063a0c7c13d81cd07b6490409d80c110120104047808312290e261e9838909b213cc2098a88870708bc5ed844f07050ee604f83b588ae02e626380b90949064600f818509760644254855114be0ec622085c0832313f420681908167115c05a8fc30b9602cc6fc4383835e3ee2059c0b31f450cfe013822f08c60702059c4571f8227c47878027013e02cc920811480cf056c8748a0f110a121403384610aa2484a059c33f0d8e136429f85d5242602cc251429d88ae156205cc4d9150502d6305809f81723f5404f8fe9016a000414e40b581723f5405a8d630ac6380c3b58e9e86d3165402140b9817237f405c809f1c12151c0858e0085bf45b44e240b98172027c22b8fd304f310d44f6410b88ae042a05cc6d7017105a655a878f0fd60ec486540b9813e02e40b48ea508ae151c2ca866d0b06456c0218e9b1d4213641c44169804e027c005800d08ae0d2431d864f22da43ec24b83db076a1092085c435059d02e604f80b9069243ec3238fe108ae151c41d40b98c8e3faa04fc09f1faa3ef405c8e9f09ce24f47f440b9a332380a05acfe90ad23f7a04fc09f01723edc7d18df908ae3f0c4f484110a8e3a547e0802705be02d45af831b00862c3c1b4883e8173027c05c8fa71bfa05a474c8fdb0216010c10fc74b0129042e7ed845707723e541608fd916be0ab47e983d102163f44310827882173f6c22b8a8309b2357c00f8fd30e7e09dc5af82ad18a2314c1ef853f0706) (ReplayFast.packedGroup 6 0x44404e83d300ca394c0318e591cae0d248b690fb12f602540738dce82b316840744111813a0f4c032811100c70b7403181588223027403281111cee39bc4f484571bb220fc073c2db01cd044651f809d80220274718811100ca0b747208b5f03ba3792088ce471c9a392c72080650a8e15841eb8dcd0636075204ec031013a07ac0328e331c7e38f40188547029e15846f1827b1b950276453847300ca180c0c2809d1ca229ac7298e571c9e3964310811103a6086c1a3863f1056108c30b409d80ca180c04e8dd51bb637446ec8dd31662074c23481b50a8e18fa04ec0650c0600c40f78e6f1cee39a404e8e60840f1fc436841ef80ca13a41ac834706ca2084415913d093e452c7388e631cd6152421084230e9e479c0eb8df283d70de403241dd86f200243c641d7843607ec8754185806201943c3827b044d01960328041007502160428ec713763b02042cae515aa41b2020c01100ca01041e98a2d030a0214020806507a628b405c4085808201941e98a2d010a06160388e1e810b01047118e2900ca0f4c5168e2f0a8e27a46e4802d225215bc22d4041810a019402081850bd20d248b68a1f1c7106161a4916d030a38cc3988e52830b0d24911916d0ac611cc0c283f5138a107c4ab41859c7238fc6e581af0822193c71a8e3d09b21a2c4ec4109809a3452020c60b00ca02141a4916d06ca212423981091ca60f9c72c8457035e007c1ed8e4f24620fc44558dcf0082395a084c34922da158c0eb84570ec103ee327851d0d290346345865112320962042c085091a019407d80d08207006c19840fb81f609fc1ac87ff1ce217ac3e68e651c7200243588c69030903ee22b827f06b244540ca81c7032e07ec88882ad0c5a0c6c1a390df06962a940fc821b06de187430f86cd0c9e0f6c26c866307e2178433f85f91cc103461a390df08e601347368d2108ae193c0d789c51cbe38ec2cc8191005a39cc2768dd6810b0194068827f01f6394c22b81af06b20d1c1b2862d1c9e445486f87910636065c0ca89c507b621c40fd81c71c660fc400481f90bf202141e640fb80ca123406881ab0206042407d8e388213019424680d1020604240ebc7091ba904262b18064820709fc08481ab0dae0d641a491110c5a44548b68363032e0654120833d05ea06bc239864714ee013416484db0f421e74166877f0f4e232c10386b1064d034672a8e6d08ae03441a482df1c75034623980d1009a00b408140fb87ea09fc38381d7096a03ec4e889e503a61f1c3e184db0f2a202c3e286451489075e25a8ade839f115c1d441ad8b3609120c4cde700963462068c5631bad019603280d11bf506069208d5c81a301946fb8aed03020194018813d042e1d6468780d11bf106060328e088143006c4c68cf90e2d01960328e2100ca0604008848d039e00b4050860b0992079c71887d10eea345a050c0651c9a060424681cf005a00240088e4904fe062468b813b035a39140508e31086a1ac467689a0831309fc0c48e44839f49043ac8d17169638c20c4c04d03dd06060328e41091a0194726801102ae345c00d8e45039e38c442184ab096a1c5c4c68e4904ee0a8c0c481812446390c4d583f1248200b4095c37b025646420e7c0651c8a04ec00d8e4d0eb200b40e28e49014209fc1d189a109561c5c4c683112349071600d84d502661c5c3df898c8387132406241ad8276006c1d5831e8337154c2e385750da906263c9876714e6065c133804303f60c6c2e489a083031a5c48f40a1874a07aa032c065006206040328e2f0072028470f8e23006215120c0d2411a25028603280391c4638bc01880a1153a2a1c39584d908a215bc3d940a180ca38bc01c8e231c4a074c050801f1c4e38a42ec8a390411028603280111c5e00e471185470ade231a032c0a10302019409e8031031203fc2f1868b18c631845f3825f14822b5c2be83f1038e077413b819b0eaa24ea0c4c875006215149208d2080cb00c400c92411a4a39ac02680648303028409e81810062229c2788547086601344634181914e38fa032c84700c905ce0e983fd06920db41ac92230ed21fd44d440a183560282091c01f0995038600c80151b2102de21b84351ac1026e0358067016e0384205809b02e63b0c65383231b0e41c422b829d009e048c79e417381c200a49208d7f1b123024257409b81c2102c01d806b002a013404d804d002a0144604895b038e216c3b3876921f6162c0b6ccd12091059e00a86ba829b006400a8d2e816f02dc87440e1807600a4070822f12fa256c15681c706da2b4c3b4831b190d048e117806b005209445ed844f0e36150c09184ea813741c42da904681230064048406780ce01ac653800d0456026c399414b87ea050a09bc15b024904ae2e6892a80cf01ac01c802912fa070c38d806702cd026e014800b045e273c4be803900ce026c18282508237013c37c40c790a625bc126409394223b2a040c04f0f6101ae0358093010233ac021811b045e06f4653897d12b600341bf81c7018e278409e838320c5046e0498081037a04aa040c09300d600a402181bd248225f44ad8759055a0dfc063833f029604dc08d808120a1046e1a587d9151e046a09bd0a7217e36cc54d908e823702548314093812601ac1b440c7845e00a40a686e7046205b45074093837a01ac0148093018e))))) (q (q (q (ReplayFast.packedGroup 6 0x176425588370f7a121c01185c50a76112c0bd85470696176419d880509563cec7a08799106e1ac40904245804643a487a82688457008c7648a0d21ea417207ec22b01fa091413d8e491cbe06bc736427b8a8e008c1b2833906da1014405885f04320bbc144821b01ae398207ec02305ce0914290804d01fa2f346eb40fd8a8e0d943bb84051016217c14480fc848b151c7128e2b0a720ce406b82cb1a2508ae1158e6305ce39340d78e70842b22c410a827b0522091415942198636098c10c81f8848b24bc07883010046091416482cd00e60b6416e83bf056e3c0478381f31d150b262a382c906763cda122c92f01e20c040118245059a0b6416d82dd8e4e14e469c42db900608440f083a085b3151c03483390eee199c18d8457030e34da166c2cd1d8e27a483b42cd8a8e0d24034833922da1fc418d8a0d030e34b2122c547048a0b261648ee3056e14e41df8da2859301a419c87770636061c69842b3842a0a4413d81ab00661d62148c023080e1e7c37a8b270956133410b86c1113e45ec2fa84d90d020a44358839a85231e7c69081b5809a06d213dc2151162008c58290e904f60a441598def1c5601cc73981f31cd90ace2a3834906ca0cec3f8880b10be378424c8405051237c2148ce491c422b1c6f2427b80462c14874820104f50a2615683490fe21ac419c849f0d4e098c26c86cd06e109ee2a382730a8e01a411d8d1e84e701a468b4215916209cc13d80230456090c10a8289179a1b5c83d428981023a3a10ac023042a0a0e1a383650692437c89e8a0d05d634f213dc0230f3e08aa139c023160a09cc87480811be509ce8748e4d1ce2115c1a490fb007e0804692427182320cbc1394269868e0d9412190df227a283477b81af1e09094682887771db5093683487771de1091601190590a72360409d865d04ee24dc1d184ab02f5090e7728bcd20b9085607880230276197413b82a5126e08540bd816109560304093831b0a7e45146718ec8846341a45e68ef0845738bc3bb8dda82a710ec42c411f844a08ac0a9811f018a008c874823100761c0421680c5004643a429c88591aba07140214153818a008c87489c1023e090401d8e971f9a32ec0a9424180763f3a115c2250456047a118c34721be3f3c7528fdd07f2269a115c03b0046089406290e904563f2c2a380c500460ce403485d906760c6c6ae84ab0086030426e8443038108ae7e78ea5044f0d941a3913d21be2832112c1bb0189033e0118b210532033c06d830f05350776513882f03ba095440d421983f62c9210bc80301b608440f080bf13110826199811884030844100420389aa04cc4178701055217cc1ad8658840321440d24059876601620f7c04d050507ae130820280eb00e403a406380c61fe20f1c06509f1051e009850e8117022c0a340ff831603fa07bc18b01ed077615485ae82f7006c4c6415980722d3a0a9c03b1f9104be0358f948083062c020409b81360192033c06700c903c60f180f080c7062c031406b80d60192063c017025d014e0bd8052818b031c01d8dfb018a38242a38df906da0d2487d8d051a1e20e400d84f10c76144c2558ddd0e2e2634700866108a220ea062c0c51c121c0421688590eae37740ee8216818b38242a381eb018a38242a38e0500ca37d470181ef009e085c1738ddd248237140a98e0119761ac41b283390bb2381c405831b0956030426e80a102b20f220f7c0231c0a151c0328df517562e9c8a1835906da116c3ab917d0fea1c5422c8455085a2c9c6ff89f31652074410e861306d6185451085e70dca340c20082f906821acc31541eb9bf2160c70241df8b762102003c547000e0dcc3f987df0012148c21441dd804648dc0e241d5802618ea0bac00f02e906d62a387ed164d054e196898e824310b43034111869213b42d140c79bfa00e4062c03b1bf5027674c80391d2d0196031803b1bf600c40328df92482343c14883bc80cb018c01d8a491bf5018e0328063018e0b7413a8379001208040a98121013a128406240c780ca048413d806500c604840638dd51bb204446ed40c780ca018c01c80c7024206d406685eb00ca018c09080391c96391c726811196be174408841b59c6238f471c834908ae09ec8b68b611b95048602180c709e20fea062c12101890446088806482a70b7413a82190951044625284810951031e3058062813b129c43389d3017e1f72031c06500c602740da8dcf0222394c3198e570032115c72c836d02a61da410d80c6836b02747298065013a018c72c8111036a395c16e801908ae077c5af8de6836b13b43278e5282230274720803100c60d241598302813b018c032809d036a075408881dd0c6610bc6ea41dd8a8e376416d8583113639ca0eacb770c8e39c20dac09d00c600642b1409d813a01940da8dcd0c66392c0318e4d0a8e391c1eb8583063604a4724409d80ca06d404e804d009e010c018827b0b71027603281b511a602720dac063003201940da82dd06f209c413a8a37006209dc5af832f09ea010c189804f107e1c6408c89490f76092a0dac063036a392c73b80310a8a490469141b589d2018c03285610c9615242a38e750086061619a8128822339dc3198dda813b23246ed406380c638cc031809d00ca044471e8e390c66372c4f48e3e822338e42088e3e81cf012c6f140638022) (ReplayFast.packedGroup 6 0x38aa0f9c04d1a35078677a8f03103a3bf2073c0e71a29056e18781ec81df056c01380ee83a30fbc6c041b58a7e01a209cc023099a2c32090c86b150a266a086c43b009a073a07cc15d0181033e0bd89370e2d02062eb881514e501ce68b8e451bca054c72640458c1606ac02280fd008a22c40228023010243a40c580cf00e6034c09090f5004643a408f80f9021a290c101411fa0aa2f3476f410d804643a40d580f9021a080c09d880304222bdc0f6410d8a8e0432069cee9179a4182039c04500460204874892f0316033c07880731dd2418415b83bf027236aa039c79f00e6415476f82b7077e04e46d0407380e6431c36b8efe80e70c0407c80d305b6061c18d811f1d863be4743807303e63bf208fc54713d22ae4838410d844e0cec74340f9809a1c9c77c800f01b3115c2cb40d39a6a27a46dc4081808a062c0678e51008a062c06780810046399c7358e651cb6199c2a381d101ae0d1c23686130c2a200431c85e681030204022818b019e3942040c0450316033c0118081042e20dc45687bd085a0fc47228e6b1cca151c10c4081808a062c06780230102347473581b51c890206022818b019e347473589090c21018e10581e119a9016e00a804b0c010116011811f008a0c6402d808101a6018c09983f1068e437c5ad90510eba3b6a069c0f721ea388a040c06302660fc418c90631dd6072407b82b721461bec2b290b3138242f2031c13307e2008c8748e5300c60d1c86f8b5b1c81018e18c80f71c45016e0698063010203642a38701085a0c648a1805b155a1f640218425038a115c698875d1b010366380842d0632008c02d8aad0086071487a8d130eba342a040c08101a61c04216802300b60d2402181c5050600440868da68103034c01183490102071487a8d2509720432031c0d302660fc418c84d5004603640318701085a0c641a48859155a1fc48a580f909ce3a240e28d3681f3415c3ae8ee080c71c04216813307e213540dd806281b341ec78282b7039203641d790aa81b31bd437d90c281a71c04216813307e2135401190e901a6036417380f88433115c1ed90f1084903e62a3914300b60d643ab8aad0fb2010c3908001084a115c68b883d02f50366069802321d204cc1f882e7068e437c5ad8e4c81a7008c8748701085a04cc1f884d501a6018e1ac88590eae2ab4390800100c6347c6f6804901f205ea069c02321d239c2022c11f047e0364166802304320d641b291150f2208ac87a823b008a1d748324045868e437c1b2879106b2445439083490e82326c64c9051039200445798a3512aa115c32783db032a0af415880d3043a0d0c1fb82eb008a1554389423b9dda085475f422b9b9e2614711421984d2418a06cc2cd023e08fc011822b0a8e09ec1ac834906da445406c90f5043227a423684ab0eba072400885ef0a260654026804304ee1c5c6c04219843208ec77142198a8e0d6488a81c9002228d44aa8195043607ec13f8ec3083607e206cc54706ca44f41ac9115052227a465d846d2296036425582c90dea0862164c4e308da145c1a390cf06b21fd488a872106920b740e48a6f0df638ac5db80d3096618f400885ef12aa01141ff80528523372410a8dd684f709ec14881bb06ca1e4489e914b09ce42a43a0905685233b141868f0084f737547148b1d1cd908ae13d835906ca0d1c88a8791227a437c86782d905be1b5c1488729059229bc11542df9e12085476442d99bb638bc3a08e7484f7432483d8b1d1e0908fe01190e9023e08fc166801103920db472a82d91c4508fe08f827b059a0b7c1ac87f5222a1c8401190e901ae2bcc48f836b05e60bb40d785a5179e08fc71442ed86b244544aa81fb01ae086c1b28547004643a417381f90636392424e8e2085bf008c87482e71c9a06bc864845320f509ee01190e9023e0b3413d82dd8392004472f8e2505b20db213dc02321d2047c13d82dd0a8e0d9489e8499229613641b68769039200445798955109e065415681fb043607e418d86e50d9a19fc48e42dd839200441b68e751c5e0b663b486e084f7008c58290e9023e09ec72482191c4215dc72542198a8e450c1b2917d1016392471082191c890b364a3811e859341bc86287411ded0aee08080c885670a245224291a0ba42bc58e8ee484f7008c8748b051c9909a63cd8a811dd50206040804284a301342f7424d885a1c02112c27f074508661448af2842b09fc47e4203844e34d2100c00f1a35048677f8bcd20e9047e11280cf00763f1a067c1ab023e033c07ec20303b9033e07e81210402086401190e90356033c0dd8251049a2f347768ee7042a086c06b424da0be06bc83142458642224210cc02321d23bc43bb88b120d1080607e81211c9e080472081af1ca508060d58023019e388c17382ba824303f401188b1024243a412680f1004643a449783010e5222c41288201042a3bb415b83bf1b5e04e60268138842b008c874834906ca1ddc20287911016086417582670afe34ca100c34921f60bac6c182db20c6025479c412181fa39644588e2300460d243bb90fb1b9e2c1472081210402394c04a8de682430f9c3788d1881fb22c410a80fd048a06ec01190e90242151c011833b179a11b425588370f7a0fc424384190b8a14ec225880302f6071c7408e850a663a22090c5d9095620dc3de84870832)) (q (ReplayFast.packedGroup 6 0x13468f400385e2000a025c021053e0aea001c045000624bc0258c411006290c0e3808501261dac180803d030e0c6c06980c902b63b32069d04f208e0ce482540858096036c13b8803038e000c04240c9988201141df82b701a502160228e1f06da213c3ca821b0306099a025c00300420214064804b21ea035a025c0451b26003c847904301be3d240258ecc81af011400180c920fe008404290430256422406b8b0b06922f3410d82ad22da223c76640c9810a011400180df0192011467e8ed11db214e469740d39da23b5473f8ac71db102160228003010a38ca064d04f1afe02c629c9046810b0114001808501ce08740228003010a00f402280e7004201141b6834908e61014058846d0e9a1fc40a3827704c6032c24f40b186da11cc3ca83e514e6051a042c045000638cc0018085224200bc02280b11c3d02160018085008a02c41a690410ac63aea058c021008a2f346e54085808a000c70f83490fe20db43ca8021008a000c49782ef080a0ab404281a9034e071c16f88310c6a040406484ab09361364079815f0dd219e471e4085925e008413b829f0162099c08c831b05c9000e1788003010a00844978a4301b609dc1b6879501a60c0487a818715d6052a069c36d0f2a036c13b8803038e213c10d81870636099c71140858042034c87a8003010a05fc0b7404b809632da0bfc02101a6000c06f8349179a488c7748edb10c634ca0b7d06920c2360c0a98f3881a7000c04280d2829741445b7906081a7062420b4085810a024c06140858006008404290f5001600bc6e78bcd06ee360a042c00300420214095814b002606ac1a4922301a6069c14d8315019212ac02f83c107fa10d485840d386ca202c1a5917d0692488c010812b046224bc02281ab04ee0a7c15482f50602034c0b7817f0d6206940fc8643038e0c6c0aa86a903d6197c17d905a8297037c042c0030692488c68c814b1c81000e1788003004243d40428c411006036c0e3827706da213c3ca821b030e0c6c13380130405030e10880210d26268412d81a4810b000c01090f5001600bc04280f1053e069c18a80c90956030a042c0210006002c01790f5008a07441548a27105e19741b08221095606845e6808483a30084001800b005e43d402281d1034212d46eb41d1804201145e682dc83430d6487680130c0a374a0adc2b71579030e010835921da030c5e682bc8187004c3fe83c0810b0d3431d400380060a6406d802100060a64590892f035205241058270800702140108003018624bc0e88c411006036c52181c704ee0c041a3836d06b243a40c390cf0f2a1ffc18d81b104ce08fc0ad84b50341086613d80d483a3000c042892f01be07440108a27055230b41bd80d483a3000c04280df008a0be20a4c021053e0c3c0d3408580060214049c211004204ec57b892f14860e82042c021000601140d5812b010a037c0a48093179a0742042c003025600840d580850293289c41782a905610216001812b0042000c02280c3068e0db41a490e921be433c3ca92230fe205241a6808482932b9c28181e0825724bc07882ca8127024c76f86a51a61000e022812b0292036c00186a108e5052609582a904ee01141a3836d06920b6486787952446084492081490436061c18d8267058504ae10c80210256069c06d824f062a03242558268849f04ac1764219804204ac06d80c30432140c5b78e6882570084497829f04ee06ac1b6800b0f2a00cc12781190666057405880c1055a04aa12ac75104aa0cda0d0c44708da139c0d0425586fa27d20adc2c91d8d04ae8658218824b14bc1c5812d024a1b8c08b40c38356030c166802101b6069c0d4892f04aa0c0c06a815b061e43a44cb812a860724bc01081a9034e05fc1ca8317162d0b360228021018606ac1668277053e0a9418082f521d20db43ca82f9030e0c6c3a888bb04ce1a043c49073078a3d0217cc00308e60be40d08583009e3d7a17cc34921f6158c54c84f71d16025478442f580420b3414f82a505960c04874817f074206940fc8397077622ec4fa91e310a905fe180820b042207d40bf811885970c0403182db02320e84199817f82c204b4092817f0af202642a985bf09a1030e16580db05ea06ac01082cb059a069c02282ed072a0c5c18a83090192030c2de852b0dd219e2176c021034e071c41882df866606ac427815504360ab4005803302ba04b4092876d0715000e0018146859706ac165803322410b2e16582a5053e00840d582df05da0e5c0f6880305eb1a8420b42ed866e0464172c20b23ae069216fc2a5053e09dc1b68795049e046417280b0849f008410581a504b6093c34981f90636099c10c42cb804206ac165918c85bb0d3410142cb853e0a9415480630232008402282e5016209dc1a3834906da433c911879505b20b0c108826700160b2c0a442d98692488c00982c30d4233da058c15d066604b409285790162154c2cd80f282df429477690c102de42d2166c2a9105e289c0108c2f05610b267648a3d1d850b0e2a78e2b120e388215ec5871c490ac614d82c3062e1072148c43715590a0e2a388dc827f01341d6407d9496009c09b813f00fa154a13dcb630cb909a668b86a51c8908fe48082b711f508ee02682fc8457132446b421d869a11ca101c2031c4d08662b78a2d07520e1c39a42038c82) (q (ReplayFast.packedGroup 6 0x404c305900f2036151c1b683650f2a202c42f80810566405a040d01b0bb212ac1ac8821068e20044e090110a7235bc00f85210cce0f3c20f826a807f00fc75c8457015e02e4813403f82b600fc1da81af203900fe0c5834921f60254021834721be020401f901f03220bac6ba403f869243ec1a390df08ae00fc30590231ae209fc02f801f14720f6a040c45713fe2c6a025c0b30116062c0a48019085e404c80d804b0a8e210c46e88470956405c02180812026333c48c82850d9207ec0ff85810bbe35ba025c1492026012c040c1732021012e80781490032404c21a8e0f2036062c0ae901704fe1ac40258081100e12ac02181031add057680984352036062c345828503fe35bc0ae811f008505762a683210bae43ec17b414b8dba32a40854149a00a3aa47ff900d13d2193c80084d9094a12ac0d790031366402413f805e816702cc81c808b205e0524803814b204214e470b88a31aed052e81790390a0a1c7c57d84ab0d7e017c81a4149816640bc81c90150116006421a87ad2052052481085471086237425590351c2e3114667891904ee0a8c36480810602270c50d8f2c829340e438f89a309561afc14090348167022c0a480b320263214640903308ae151c2ec8391068e0b3c02690df14ee0f6c27084e48167052432d80cd06921fc40a5815d18ee31cc80d914b0bb2145c70780b30eae124421c843108b21ed20aec34921f6115c01f815b1afa228c70e415b88ae0d1c86f85470bb20b3c255842d159e0f6a0a5c36d0f2a0d243f890fb019a052c63b8c7320363ffc2a3914b0bb2006421a84b1145e146441d414b8316115c2f680430296403436e810b092e193a0a5c547229617645c482cf09b2138426d8c6f18d6383421c8431149e0ab452291c882930524809901f0ab614fc70a8695009a1dac6ba414982920d2438582eb1ae21dac7084149869205245b786dd04da403a0a4ce0d05d6009c123408b8316019c0458ffb029200e47f8814b1d4e17c47fe414b8316019c045814905ce00bc7f68839027e35aa0a4c18b00ce022c7fb8fef02923a9c0c580670a523fea0a4c18b00ce022c7fa818b00ce022c7f78ff7028e3fb401190e91c15051e22b8278811703fc04540b3809a0522045c18b00ce022c81b9019028e402c0118457069245b40a58eb70dae02cc812414ba1d2386a0a3c18b00ce10bc81b408b8316019c1b687950116051c0a58eab1546405c30584d50d0e215a0a5c02321d2383a0a4c8a31add051e1a4916d06da1e5401181471c2e43a47598aa3071e189c81a414780460d248b6897b0c16051c8748eb908223ab20a3ce1d08223842045c18b00ce022c80a900702572dbc817408b8316019c095808b1ffe403c809901b169610d436e88591ade383c255804300361dac198408b869245b40c58067085e25ec0cf808a82570d243f8818b00ce191c7ff901320360f1465a914b1c1e010c75584d902ed022e04588d91ad9047e09d801b0ed6070a079c083014a23c409340f180560afa076cbf31bc619f46f540df88fe026206bc45707be0b3a061d045078e413205ec4570bda1f5c3ed90df227a0f6c51c899a80971ac402540a9804e20ca051c33516be2c443e54089a3d6154a031c77900f60504051811880bf1ac44bc8364809708f45a2400385e2017c0258003008a018c827834921f600e482080890126412404a8f348113411c1a490fb1afe3024026816c80c7000c025805f0072035c82a801306920db491190fb198e144c0268f370126360202fc1ab0006008402590e900be02f4207405f80be0084025800321d200e402281ab068e2f3440080631d963b447678a3b07f22aa4769406386da1c540108bcd00be24bc02590e90356018c4018a4301b6024c0e381ed192e0b9412a81e080c70d249118021179a017c025800321d200e406b811f1dba1a3c698405f925e012c0788063000600848748039008a0d245e690fb00be3b2c76c8ed51da202240498ed3012a39fa044c4831a5e02242e18e7e81130e840fd878480bf0db43ca892f009603c4180805f01b62bfc0c3405f86da1e540108bcd00c603c4497804b000643a401c80d704863b8c76f8d31087a11ec0fd81a9074209dc5398e8080ab013407d404b8006012c01c80451c3e17ac710404b8096051c022805f0356012c0108e3f1bc6015414d82770aae29ca02ac04b00be018c022800300aa022429a847280ab008410882171312129c0d684a48097000c01c8021008a06ac061800b006601541d280f1053e040402580a9082a03ca02ac04500be000c0d580390042002c01980c3125e015408c833302ba04b471b81b51a2901560618449007203b4031841500a9017e095805f028e04ac0d58021053609dc02f800300720db43ca80d71bca29cc726405f808a06ac0018039082a0084061800b0a6a00cc06f804b095609a41fa805e81bf06ac00180390042002c01980c3125e011406f80ed0232112402a414794860522079c1a7097a130c184844901e605f431880ed092503ce27f815f01e5015601080c304160694413825d09261e2c3f7805502f904ae49780f100c6046406f80030072035c6f280e780260fea06fc003007200840d580c30666002c019815d025a14fc06b82731c89035e2f5800281a71324513882f020e08ac110835d13f10326282867e810b) (ReplayFast.packedGroup 6 0x51c81180a91d6a174c0d78b6f207640ac0c89008828f27a48748eb480fb005402086831f3900560458015202e00e4811903d0a8e43d4015800d00fa0a5c6bc407d802a33ac80b4015828e402430581472012005479783352046054475a808b114601f20a8c6d72069051e8188147206900560a89017002a402402782292069054601c9023002a40241788f9d003214c421a9030802b00546bc8151202e33ac70c415185e23e74008860b2046195481a40158c16408c1788f9d002a0f2c818414b8532036a09cc261007d04c6020812b80763e4a091c435203d03c62e6869912bd03b60d78e3481d71bc469240cf83b22a4c0d140af800e38340958e11015e00d444c8e1c811704ac70880071c1a3854067808b1c1602be0958e11000e38340758e150a120f1405784ab1bbe340462640af800e383470a8435025638443ab8e1c811703b40458c41015d03b670a812b1c22001c70680cf806a23742a38e1c8117001c70683771a21001e00380231c3a04ac70882230ccd001e0458319006a03b40038dc68117382c0458e0b019e00d40ee80af815e0312076c8e90246386a003c1311c2603c400380ed1c3504c60678e0b116203141a4836d0ed2247c2f782770e7e259a091c65b02620d9489e8e1d0256384417f81228263386c707802302562d0470840ed82561614708400781e2101c0678e0b025638441788a65018a10b40088ac11bbe04c462680071c39033e31b80ed1c1a033c045c0f1080e04ac708802315fa29946e3842d1582377c09c83b10262022c4b18e1a827304ac7088d11189a05d2098c40700460f3c2698a6502722bf41d8825f22f621f449040f18956008c37a40cf8c6e03b47068e1301e212ac0958e110692114c87d87f1018a04846ef82e7019e344462686f082470b9c6e340f1825638442ec8e1c81db00d470e812b11323842075c00d006e078a063c263022502562ad8af3055a03242db81f880a7034c01a860b00a501be0128b35098e19a4457405386b220848768003025600e403786b100a638c421a867d178a181c1f88e430c3e2c1a029c05301da000c095819d06922dbc1758d1504222682037c0391c9a2dbc71f4053809e014c0378e7108ae0d243d183a922da38fc21689ff21dd01be02980d3006a091402780471c5e0e647144053809e014c09880f1050e39c2029c06502560314027803506961f6402989c7170e031a029c0471c5e02547144049807239947228e37024634740268150808f011c095806504de011c095806f00c9011e0d5814a806b00d4024804700a6000c70c80eb009e37bc108819d134103ae0298035003e012472a85211ce9014e1f78d208093182c01a404780d6011470c4035806a3924024802f1bae011c70c8003018a2bcc15b89471c55012601a8e491c76490409f8d20808f00d47248ce900c900d671d815b1caa057401a8e1906921c941a4916d00260fd41ee89a709b203ac6eb403582b6395471d8bd50006031400c834906da45b439292230ed20fd40e4898715be25544e289570092011c26d84e1096211bc029803482bb39cc0ad8e5516ee39d20adc5eb1c7501c60388a2f083e11ca0a5c12b0293000c099c947018904ae43480390bd6383a081ce3916de3992078c60b0b5903466be80172019026e04d81bd00c9031e0228e3e81730c7413e82668167011476c40af84c20102045c2d70182168426e404b89920342020c18b0116012c035809b008200e44ad81c701664154057858d1b0102ce0c5806b0c1601040c5809b015e062c035803901c2256c0e3897d055a08bc059876504fe420c11d8da2816700a403584c903ce041c119867113be19441cf89f8815f33c4020404b810e3fd404380af1ad601347fb80b31fda012c00880391fe207fc70588e11fe605e47fe40b3810e022c02580af1ad63fd421b801100723fc40ff89cb1fe60a143208ff8815f021c0258ceb1c15012e0438ff70116062c7f780af0022012c7f880b31ad6013406c8ffc816700440c5804b1fe2007c7fe89e91c1643a4753404b88ae02cc0258d6a81673fd4059819107f63c82059cff30d72167a057c0871fda3fbc0578ff11fea2e247fe40af810e3fdc7f7814b1fe9021e057803f0116021c0dd8e16810f00e481090390a8e0044817818b200e10d4421810f095640d404383f107fa40a462282a303c9021e8038039204240e42a3902f010e22cc6bb804f19d6052479640af815e062c01f808b0166094c3948e1500461bd42558729031604f470e82251c3102ce05780b91c2a02cc0998e1303a6237a05cc0af004643d401f40b39c26114c70c40af807e022c057818b027a00440599005201a383401592410ad235b2059c0b91c2a02e40c5813d002210d406380b3189a00240b38d10818f052429880428173062c09e802b19d6040c059c18b027a01640598c6118c60a141f584d903fe0fc46be899f229e452a059c13f1afa0a0c6bc40af831600fc09e80af0316401480187e3201a0d2446f8e0d0fe203c2057c18b007e04f4057812b0292385405980b903fe00240634149807220e400d813b03be066c3ea412b805633ac05c8103a06615146ba40b9816615ac2a2902c81672b246b940af8316211c0214081985a07e201fc0b3007e405475990390256401c30587272041012e0268558807f02cc045804b007e)))) (q (q (ReplayFast.packedGroup 6 0x406c093814700da007c6be866b08a20b140454151a072051c81381271e66195400680bc828f00e480d81271e66157c81c413d800e04ee1f488d91af9049e003813b024e406a09dc7290115049e6be9033021a40e200fc01f024343d404540af811643d40108087011643d400d8d57005604fa043c087024233ac0574087824e3c8c01c80872001049e0038121807240048028d6d0a724032043d00d010e401208fd0df100222841ee407f9f8a000c807407d80fe10b403e41058c42072c50185e70a4a1a1207cc003008503ce10785da81df204c2fd844c81cb3afc01c8ebc81c7001c6b640dd9ffe40340278391200d021e0438f911fda2b1c00a8c410a7235b2043c0871fd9030e0038f22818300e409e8ff0816b3c9480980c1202e030c18d83210169030e060901701a6403c0618861144e0aa4417854d0d561abc06d8d6f087619dc56040c3a1f61fc459f81211ffd0306027854d018225ac43090fb0fe210a421684351ffe2cd4090900e81830c847f7814b02a635ba05ac1291fdd028e05189608157028c055860b1ffd02ae1f190128147013c0038f24814341dc6c58a9b2095018625a8060813300a40324093804a089a047c4ed1265023648185f6810727e41aa823480fb001c03e407f94860844401802521de01ec03f825b1222050416d81ec80bf10b40919001106e12ac80f843b1ae2036c1268277204e017c00a407d9e4e01b4027832480f340040038d71204e01dc8078159027d01de80080771ae20174793812310b101de1a490fb086e013466890208067155c1334007806604ec03b807d0106134c03c81270aa616fc0478077006601f4022806b000d01e603b8083011a057c16887970882006c09d807900fa08340558a64811b01f403b9129006604ec05181710b7e0234047c783197a200a046c03300ee44a4051832d0106135402e808d011e0aac0ae86f6811f01f400d813b074a2622046c077006644a40fa80a2810701dc894805d02f61c5c188808301ba13ec0ae81c50f7a084c050408382f61c5c188807700fa44a4022803302760304093832d0666233408c80b5041a11043498cbd0a4e038c0df800680fb01dc02e801b194e01146758093026101de03e817b0276006c03b808d0af615cc0418078811b054403e817b00ee07d4046407780fa05ec03b80330276006c4c581df02b501f603b80330276006c03e81df0fba154c466898b0c45023601984dd018215cc0e0407d811a084c1068077006604ec00d807d09561c5c3118311119a046419984dc80fb01dc04680330276006c03e88cd0186188a03ec09919d6023c03b807d00ba04ec00d84dd024e0c6c077842d04ca01840b6812a8107020c093409999d6023c03b807d011a08343bd821303f60dec02e8147006604ec00d80e509ba049c199816302320c440828717013205f42bd80ef80f2020e04192408133058c28880a500f21ebc24485fd0dd21f8c33c836d0ed2029c04c89f702aa27ba053c0a703263a52072c077006604ec00d80e5119a188a072c08d0066030e2b985530b4207d4060408d80ee04ec00d808c81331cdc7f680c32081023e03b813b00360844046c5df023e11142e2857b0c4501f6019813b003601ac653819d0422262203bc07d00ee00cc09d801b02f61bdc046820d0426046418382a301de262c4a084d6811b05ec2ef811f0af6111203ec0770276040403e832d023202d4106811f088a15d492080dd024d01f606080dd248101de19980f88067006c09d800b01ca130c25e803301e601e404c816302fa12240b0808d011e00e43d7842d00ee07ec01484c9098e12ac02e82110dd2059c00a8293025601f435f827f05823fbc1fa8fec82cf00cc09d801b0016039426184bd01e601dc0b584dd098e01e4108831b085a07ec02e876b0956059c0b6c323225a029a0b5c01b0276002c07284c3097a00cc0798079085a01dc0fd802900ba131c25580390a7e0844098816700020c920b3c36d0ed200e4030895500763ed204cc01b0276002c07284c3097a00cc079807900ee0304093887d03e202620a8c5df023e1112019c0e5097a130c263801b0276077c0be811f0422039425e84c30036131c09d815103be05f408f81fb0072002c01981670dee09dc06286970022065a0b3c10101ba03041a8820d0411054600d806501ca12f426184c70276077c0be8211023f1a4c24585de81cb006c005805d02ce047c0a8813b02f6079c07281c282cf04ec10887830bbe182c3c5896c82bb037409d801b0d26020c4c49191072e2c6203ec91b200a4034358896880bb017403e415b8aa61f7205ac13b003601e412b85de814704ec00d84dd018216842a985c50ae605ec06e862280fb04ec19a8205018216842a985730aea1c5c2ef8295041a028a02ec13b00ba490403e80b4823f1c5c0bd83112482047c05091a5069e11920a8c01b014224e438b41478276224c174830b060e1bda054c04f18ad01f64d7873f066a0a3c2838464807f05ac0fc40158116005480480a906ee35e200ac01523323ad200ac07d202e02a46bc804d002a3fe401f90351f3a40c421d86ff13320fc427387bd098e408a054c0a91f3a005402040a980fa405c81a80a91e5e013c0a3877d2045051e0548f2f009e01f480b90350c1608a480440a980fa405c81a84572062007400a8ff9207a) (q (ReplayFast.packedGroup 6 0x492012c015004600848d980150042008c0128027001e06741db4027873a040406a4025801e00543b9801500460084497821880470054010800f194e005414c8017053e003c0ce82a5023208b46748009004628b400f845b06662f7c29f8199025a11f40df816501d1008e00a800f033a0a7c1528119045a09dc01181f9033207a40df4023863600ca00fca2d08b629ec4b28f44803b003c00a819d023208b417189f5037e0df48e04017802a003c1d3801f001e00540108ca7005a00241c9839501a6005c0d4821903f601bc00e80390046014c17e8da08047364484090870f0a420a00bc015003e003c1ca80d3045a009c0168021194e00e40ce8009002e008c0378333033206fc156838105c6224c0968025017e14fc00e834906ca129422d82d52446136412586530c122f1433a4017802a003c0108ca70012182c00e8016804f00541a9800e803f448400a401d81f6040a00bc03900e5005600780992482003c032806b01321d640de8039013600240208d5d05fa3ed2004c00f001201ac032809b013200e40de8041009a0602004c009001e067400a8017003a200c06d8277194e002c49c81b70232061c18d832f00661b6a00bc00f0012005c35040158012003c0ec8a4312b61a82004c00f033a00240ed8015041e007c08c822d037e0b8c4178025803e076c194897301e2300200fc08d120625cc4af4015801e009c1d34009801e067400a801f2242002401289890282009c5218118804f08b45ef4025a242003c00a801f006201340f98085035e345a011c0f317be046200fc19d005208bc07980cf074100560078015002f00a48904015801e08440fd804d03e6021468e81af07c2345c21a80ef1a29003e00b800f004e01e4011400f802a003c1148058802b003c012801500b2401c1c8801e804f003c0128050801f0084026808b004a003c011801500b2009c150801f0a8e00dc6b68d75021635da01bc05501b5009e011808b009a00940078059006e084452180db1006009c15381ed014a0c041728af700f6047406f40379ada2dbc6ba402780160844521880303da0e5c57b846b00c5009607e800e8047007c0118025002f005c01f805907a602b2012c00f188203f41e14023802a01640458473009e02a4021801d058d005e0078017001e0614011801506d20342011c319001d005600a800f063200fc0128014802f008401b4015801e00fc00a8023002e31046b84017802e03f48004023807e3fc402c83d30125005601f8473009a013c036400f801e00fc00a812f0022003c01f8015025e0d241b685131e4e0944011402580b201dc00f4015801e016401f9021002a3c9c012900100fa407c0868d70804b00fc00780151e4e01648108123039e01340114015809e003c01f902100b2017c0e7400f802a01641e98027001e04ac04380570422022c044854901460094874878d08ce139c36b880d1aee10ec817408980b23cb479580af0f463c8a02bc015001e01641e980270256022c043805900ae02247968d41015e3c8c21b81ce815f016401286d721d239ea044c0590a92028c012882d21d209dc3c684670dae022400f40a380b21a546bb81b3200d015e043805900ae15240518695200e208c81740a3803a01643b5882d04ee007c05e8089a05e3acc1d184e7095619cc406408780b2013c054896700af3cb43b586d71cf5003e043800f010e022401380a3004a022c026805921d2007c2a3805707223aca051c05907a604aa044c087009a014602883c308e5021e00380af004e005404380e300b20f4c01f8d571aea1b04012892f0d96007c04485470bb21ac4255808b0f7a43a4051852d09ce2d0a057c027002a021c07180071aae20dc25585d9003d021e44c801e80f3001c6bb4027802200540c58059003e151c03c808706920fec0458043015e19ac05180270eb2038a057c2eb00b2115c05180270eb2401a051c0071a55021e25a8a7f15bd01e62b1805981460164015808a80b302d402c804300f2053c0514059814601643ac80ae80b301040518759010e0cd400f805900f2151c0878129002901e603c875902b2028a03cc0b50146030401f808702b201e4793804f0186007c2eb87d90709030e01f84370b9d01e601f8078816b028c0108120815709dc06540a381460fbc6b740a38156028c7c940ab803e001c05a403f807200fc1f780ab1add0166003805880ab0a9c16d403f8072015409580c301ba00fc021821f003d00fe19a8b5f0e7e2c4413b8359222a022c0e68007007e182c32489b481bb00e402a8130818717ac06140558bd60154061c60b200d015602a84570bd60d248b690fb0c9e0f6c07d84d907e2013c254853f084a10b487780c31ad902360ec808c81a3021c06e8f22812704e4095406d9e4e008e0038d70803f04f40118eb9003e00e480d8093201a0544816811114ea40fa011c01f0072406c049900d0116228c09d401f81a2007c7d080250046048480d4023803e3e840689027004a01b4093808a803f034400f901b0116008c813806d024f43a475c401f803e055c6be401f803e0346806902701a2001c09340d19afa013406841278b2a3cca068c3b301a211ca056c06b0261018e004806280cf019c09a4093885e40e2036c0931afa139c24a8365227a127c003806c8127024c7d084e7206607fc056902d02a2) (ReplayFast.packedGroup 6 0xfc0208005002200bc07b813f007100160078025002200c4004802d0006010c07b906914f6003c0278004807f0024001803f01ce010a020c01101ee039201fc00f0062002401681c915e60d6415b9115224e41840ff8039800e360a018c009128e00b600780250022002400180c5005633ac6af804d086e00b41f883eb08a20e34213402d802628ba012c3f5002601c2011c04d01b100761b2913d0bb21d5c248914b0ace163c23785170f6e1f8421f847280230024022801d0012000c01180110012007442683490006004c00383671e2100760088377001200746c08003128e357200ec00f001206ac00e807f198a330c6ce90a706960d241b687d924461da421b814311a23414132851f0b1211c42a087b7238e29f425b401d804a002400e836d0ed20d2c3ec83650a8e176468285830956368c3ad80c715e500961bb8da6803b00240018fcf0012000c1488d5c802300240018fb500223d1c00380e111b23642008c009003a003c83f90870a8e32c465680031f6a0c840278011107e146c08d8531031e251423785170b1e159c3da401da082002400189471f6900662ca8022802f001c324400f80a6007401680170c1600940078e3900963752007c00f006a182c00c80d70c9e10d426c89b301d9007600b801c805b005c0168e27005a005c00c834706ca0d2486f882b10be43ec7178e291c5a29dc28e85fe805b005c00e802d003239bc30580d7086a38f2016c00f001206ac01a803f04ee1324083865704b20d7c041401d801e006401a85eb0091005e0048019006200e400e90e9001a0104023805100aa00b42f28b4b1b7236d46df80171b7901560208b6f003101463b5801c808f00743b58041003a1c7c255855b0a7e07bc023404b8e3e12ac36e8030808f006400784c916de36ea020c01d001e00c400480450ed6010438f84c9212a2c046cb4041807200743b58009008a00c402080f51b31010601c801d00120114874800d009a0024018818f00810076023801c8077001c697401d801e002400c8025008a3b54769801d03cd00e600c80250012011401c85eb1d7500e60048045001e00643b580a1008e41241c48d7e801f003c0298009000600ec0218051003238bc10f8e28801f012c029803b00a2009401c800e80970024001803b0086013c874800d0c0100ee01d80478bd6006201dc009008a014400c8025068e0d6486f90cf222a00ec023804b109e06c413b821b055a1cfc4478eba80a300c4004800304fe0d6488a80510096010a028c45f0061012e00480450062000c0038649032a011e01881c9001100fe454800880330024022803f001200c41ac9115042a006401280391dc600fc004803106b244541a390cf03921bf44aa8c97043607ec04a90ac803300fc01280090062000c01c84c9008e0064239823b009e010c0038d310e3e2734579404783ce00fc0128009006203d403a403f807e014c01c9053001200c4022904106b22d2c6c08501248100fe029803f0072416c004803120ba182c820905700320db438a81c90dfa086c82a88ef0c7d00fe0128039007e0ab40238ebd20ba41542ad80c90a7e1b3402590590d6222e2023c0250012000c01c84bf16be09d47728edf00860c6c2a6833907da3b8a01fc031006f2bcc00440258012015401886fb000600dc1b685130086011c01f8039004a11dc239804d000e368c0258d9e804b00c4028800900aa05540c686fb00a6000c01b836d0a26010c023803f0072009482e405580a60024001803706da144c0218359222a011c01f803100720adc82e80550326072c012d0530096415482c87850049015601c804700a6002415b8003006e0db42898043006241540ff802480a300dc1ac911500620dd400440478bd6014c0048003006e0db4289804300a2009c82480fb009a011a029c009000600dc1b6851300860d6488a80310e7e2d7c13b82ad032e075c55b4047800e35fa01fc009000600fc0278043019a06ac2ee80310012009c02380510f8241342179078808f011c028c009056e2bcc01840478062002401c87c120b5010601c9085053a427201fc03708e500ee0238e1e806f00440184033809a1802018c009000600ec01880090006031401c84951f4a3f3c01980271f6a004c003876b008633bc04e4033807200240018d5d008a192446c40318012000c01c8241007601147da834921f600c46ae87f71a0a03e429f8335134900c60048003007200ec0228fb5069201741958042805b00641f940298012000c01d4027808a0022012c0071b01008e00380428043293c52581370a16045a00fca4f111e13640fb8a67093d007626c864e802f0fc41a390cf06ca21241a58aa50d9e0ae43b186290c3e0f5430b401589b2019a007cec51d923af410f8e7c80130054010800f033a002400b8211000e31040a58ce9194a329c4c48145004609dc14f80bf023208b40fc801d05c20c6c5658033003d008e06d8014802f0054010800f004600946538016804b0054010800f051a2c8444a82490431005e0078015004608dc00b8021004a33a40138a27142a20bc1d3822d06660b8461684cf22421a6c0dc8124804f003c00a802519d200840118237002e002401383a7045a0b8401a834908e603ac29a82010a42388c6e78e57011e3902013c00f002a33a40ce892f074e0b4c11682e10666))) (q (ReplayFast.packedGroup 5 0x2efc71f8bbb0a8e0a240038109003900860138013004a0064014862d063600b41568023002a00140108ed91da60e44026803a8043003c0104029805a0ab4011801f000a009c7a890a11daa00d452784d9005100b601b80188053151c8ad84572135008e00f80250012009c00c8005056e11dc36b909a803f0094004801500520044016868b003e0adc2738168803f009c0098009004a000c00b8cf7009a009c0098007000a00a40088009004600641a487f1068e437c68a801f15e5008e0138013000e0024014801100320014059814d1a5e008c769402d801200a400881ab000a009c00187e3001205541568347002a004c003802d07f2047a016c00900320014013909116023652014c0090032001401381ab004a000c00a802d06da1e543b483471002433c31b865b0fc6287401782ad055e0ad429e8ecf005202cc5f68bf11da2029c08280b903fa15b2017c155001100b601280150da6009c002868b06921fc40168ed9229629b456c402d80120db43ca8347219e0adc89690cb219a0c6c13b821b010100a60048019000a009c3ae8ed2803f0ab400f40258016009c0029047004e002c002904f1e6a151c00380691afd006600480450012000c0028f0f001e002400180051f6e03140038029002200ac00b809e802b00140048003008a00647878007001e002400180051f6e002c7e08fa31f86151c08a82b9018a005c7de828b1096005474a4019800a002c004804500323cd4007800b0012011400380051afe413c05890428033006407a80088033002402280051ea6002402280070122001446c8d988017003c013800b0012000c00289471f6d002e0138009000a000c016800b0032009467590f5001a00ac0138009000a000c1b6814f0ed21c540218b5f055a433410d90eb03f6134439f809704ee11440cb8115092100b64a38fc280330524004400b8012000c012800b005604ca005c027004a002400280030356002c22e83eb0812123c3f18537012d002e00780090b7e171c0128553166e136401380050006002c021803d2482006408d400b80161ad4102888d01762352012c0090022251c014401980060114324401381f20022002c0050012000c1bb8019001200c40e4802d000a0094008801315e61d7c1ac8365109e0ab4179911504360dac89381fb068608e401c80ff056e098c13f81d5095607e401f802f0a1a16a201fcd3d1a72151c089403997062dfc6c385b30c82203a018c0250022002400180c519d600141bb80c5005635a46b0867d040e0d22016c009128e002400280250022004c00180c519d602dc030853101f21cfc1bb8d64800b003c012802d0062) (q (ReplayFast.packedGroup 3 0x11400680010012003c0058007000a000c2b8854b06420db41a4846d0e9a1e543f882670156127a005c00b0012000c0088027064500461fd8006801f0024022800f000a00240018fb7000e004402d8d928023003c00280090016410c003908f06422b4c15b8ecd003643a47194007801e001401380111e92001c0078011000a009c00480190d6e00cc6c94011804a002400c80270006004c00b801d0022007c01a4011802a004400f8005004e43d4015800d004242842a38373009a33ac6cb4021802a004487a800d004a002400c801d84fe07243af4015804a00640028027005200b400a801300420d2c8be83590ffe) (ReplayFast.packedGroup 0 0x383fb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37341 : (runProg 6 (evenMask 217) (s37341,get4 s37341 0) p37341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h4 h7 h9 h37 h50 h51 h57 h68 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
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
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s37341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7590,(R u1 Z4 1)⟩,⟨Z1115,Z5368,Z1115,Z1115⟩,⟨(R u4 Z1838 4),(R Z6280 u119 119),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2749,(R (R Z7090 u7 7) u118 118),Z2749,Z2749⟩⟩,⟨⟨Z299,Z4033,(R Z7736 u118 118),Z299⟩,⟨Z1325,Z5645,Z1325,Z1325⟩,⟨(R u112 Z2061 112),(R Z6429 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,Z7298,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z594 74),Z4713,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1430 32),Z5797,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R (R Z6700 u119 119) u125 125),Z2229,Z2229⟩,⟨Z3318,(R Z7392 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5122,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z6058,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z6983,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3533,(R (R Z7482 u118 118) u125 125),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3810,(R Z7614 u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5416,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u37 Z1880 37),Z6314,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,(R Z7119 u7 7),Z2841,Z2841⟩⟩,⟨⟨(R Z377 u7 7),Z4293,(R Z7767 u125 125),(R Z377 u7 7)⟩,⟨Z1348,Z5686,Z1348,Z1348⟩,⟨Z2110,(R Z6514 u118 118),Z2110,Z2110⟩,⟨Z3109,Z7317,Z3109,Z3109⟩⟩,⟨⟨Z654,Z4794,Z654,Z654⟩,⟨Z1485,Z5826,Z1485,Z1485⟩,⟨(R u48 Z2254 48),(R Z6898 u7 7),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3351,Z7412,Z3351,Z3351⟩⟩,⟨⟨(R Z930 u81 81),Z5173,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1650 96),(R Z6106 u7 7),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R Z7004 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3577,(R Z7500 u125 125),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3847,Z7688,(R u4 Z160 4)⟩,⟨(R u32 Z1212 32),Z5503,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7138 u7 7),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4417,Z7830,(R u74 Z505 74)⟩,⟨Z1380,Z5713,Z1380,Z1380⟩,⟨Z2168,(R Z6568 u125 125),Z2168,Z2168⟩,⟨Z3184,Z7347,Z3184,Z3184⟩⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨(R u32 Z1523 32),Z5854,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2303 37),Z6933,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3434,Z7441,Z3434,Z3434⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5257,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6132 u7 7),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7036 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3635,Z7529,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z267,Z3871,(R Z7713 u118 118),Z267⟩,⟨Z1254,Z5561,Z1254,Z1254⟩,⟨(R (R Z2024 u101 101) u119 119),Z6396,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3009,(R Z7161 u7 7),Z3009,Z3009⟩⟩,⟨⟨Z545,Z4609,Z545,Z545⟩,⟨Z1403,Z5743,Z1403,Z1403⟩,⟨Z2200,(R Z6650 u125 125),Z2200,Z2200⟩,⟨Z3236,(R Z7366 u119 119),Z3236,Z3236⟩⟩,⟨⟨Z764,Z5060,Z764,Z764⟩,⟨(R u96 Z1561 96),Z5871,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6954 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3489,Z7459,Z3489,Z3489⟩⟩,⟨⟨Z1028,Z5305,Z1028,Z1028⟩,⟨Z1796,Z6234,Z1796,Z1796⟩,⟨Z2647,(R Z7071 u7 7),Z2647,Z2647⟩,⟨Z3672,(R Z7559 u118 118),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7594,(R u65 Z19 65)⟩,⟨Z1121,Z5377,Z1121,Z1121⟩,⟨Z1850,Z6288,Z1850,Z1850⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7094 u7 7) u125 125),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z334,Z4117,Z7748,Z334⟩,⟨(R Z1331 u10 10),Z5658,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2070 112),(R Z6436 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,(R Z7303 u119 119),Z3078,Z3078⟩⟩,⟨⟨Z618,Z4729,Z618,Z618⟩,⟨(R u96 Z1444 96),Z5807,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R Z6712 u125 125),Z2233,Z2233⟩,⟨Z3322,(R Z7396 u125 125),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5138,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z6066,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z6988 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3540,Z7486,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R Z7619 u119 119),(R u65 Z126 65)⟩,⟨(R u85 Z1177 85),Z5459,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z6324,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2864,(R (R Z7124 u7 7) u119 119),Z2864,Z2864⟩⟩,⟨⟨(R Z400 u68 68),Z4337,(R Z7791 u119 119),(R Z400 u68 68)⟩,⟨(R u74 Z1353 74),Z5695,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6528,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7322,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4854,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1497 85),Z5830,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2261 48),Z6918,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,Z7417,Z3372,Z3372⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5185,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),(R Z6114 u7 7),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z7016,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3595,Z7516,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3855,(R Z7693 u119 119),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1219 32),Z5526,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1973 u101 101) u118 118),Z6362,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2984,(R Z7142 u7 7),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4505,(R (R Z7850 u119 119) u125 125),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1385,Z5724,Z1385,Z1385⟩,⟨(R u74 Z2172 74),Z6580,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7352 u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z721,Z4947,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5858,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2313 37),Z6939,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3446,Z7446,Z3446,Z3446⟩⟩,⟨⟨(R u4 Z992 4),Z5267,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6144 u7 7),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z7057 u7 7),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3642,(R Z7535 u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z285,Z3878,(R Z7717 u125 125),Z285⟩,⟨(R (R Z1280 u9 9) u57 57),Z5574,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2028 u119 119),Z6408,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7165 u7 7) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z555,Z4629,Z555,Z555⟩,⟨Z1407,Z5747,Z1407,Z1407⟩,⟨Z2205,Z6664,Z2205,Z2205⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7378 u118 118),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z771,Z5064,Z771,Z771⟩,⟨(R u32 Z1576 32),(R Z5934 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R Z6958 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3496,(R Z7470 u119 119),Z3496,Z3496⟩⟩,⟨⟨(R Z1038 u68 68),Z5312,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6250,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7076 u7 7),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3697,(R (R Z7563 u119 119) u125 125),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3769,Z7599,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1127 85),Z5393,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1865,Z6294,Z1865,Z1865⟩,⟨Z2796,(R Z7100 u7 7),Z2796,Z2796⟩⟩,⟨⟨Z346,Z4169,(R Z7754 u118 118),Z346⟩,⟨Z1337,Z5671,Z1337,Z1337⟩,⟨(R u112 Z2076 112),(R Z6448 u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3087,Z7307,Z3087,Z3087⟩⟩,⟨⟨Z627,Z4756,Z627,Z627⟩,⟨(R u96 Z1451 96),Z5812,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R Z6888 u7 7),Z2237,Z2237⟩,⟨Z3326,Z7402,Z3326,Z3326⟩⟩,⟨⟨Z904,Z5146,Z904,Z904⟩,⟨(R u32 Z1642 32),(R Z6082 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6992,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,Z7491,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7624 u118 118),(R u65 Z130 65)⟩,⟨(R u85 Z1188 85),Z5482,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1927 37),(R Z6334 u119 119),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7128 u7 7),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4377,(R Z7818 u118 118),(R u74 Z497 74)⟩,⟨Z1368,Z5699,Z1368,Z1368⟩,⟨Z2141,Z6535,Z2141,Z2141⟩,⟨Z3163,(R Z7327 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R Z692 u10 10),Z4900,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1504,Z5834,Z1504,Z1504⟩,⟨(R u112 Z2275 112),Z6923,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3394,Z7421,Z3394,Z3394⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5192,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),(R Z6119 u7 7),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),Z7020,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,Z7520,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z7698,Z247⟩,⟨(R u96 Z1235 96),Z5543,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,Z6373,Z1977,Z1977⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7153 u7 7) u118 118),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z519,Z4537,Z519,Z519⟩,⟨Z1394,Z5730,Z1394,Z1394⟩,⟨Z2179,Z6592,Z2179,Z2179⟩,⟨Z3223,(R Z7357 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z740,Z5020,Z740,Z740⟩,⟨(R u96 Z1547 96),Z5863,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,Z6943,Z2334,Z2334⟩,⟨Z3454,Z7450,Z3454,Z3454⟩⟩,⟨⟨(R u4 Z999 4),Z5283,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6154 u7 7) u119 119),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2483 112),(R Z7062 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3649,Z7546,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z289,Z3882,(R (R Z7723 u118 118) u119 119),Z289⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5581,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2035 48),Z6412,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,(R (R (R Z7169 u7 7) u119 119) u125 125),Z3035,Z3035⟩⟩,⟨⟨(R Z560 u73 73),Z4673,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1413,Z5765,Z1413,Z1413⟩,⟨Z2217,(R (R Z6676 u118 118) u119 119),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7382 u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z775,Z5069,Z775,Z775⟩,⟨(R u32 Z1580 32),(R Z6030 u7 7),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6964,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3505,(R Z7474 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u85 Z1070 85),Z5337,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1818,Z6255,Z1818,Z1818⟩,⟨Z2673,(R Z7080 u7 7),Z2673,Z2673⟩,⟨Z3704,Z7581,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3793,Z7603,(R u1 Z45 1)⟩,⟨(R Z1147 u118 118),Z5409,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1869 u68 68),Z6307,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7104 u7 7),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z350 u69 69),Z4233,(R (R Z7762 u118 118) u125 125),(R Z350 u69 69)⟩,⟨(R u74 Z1341 74),Z5681,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6505,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3101,Z7313,Z3101,Z3101⟩⟩,⟨⟨(R Z643 u9 9),Z4768,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1458 96),Z5816,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R Z6894 u7 7),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,(R Z7407 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨(R u96 Z1646 96),Z6092,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6999,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3566,(R Z7496 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R (R Z7629 u119 119) u125 125),(R u4 Z156 4)⟩,⟨(R u32 Z1203 32),Z5494,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u37 Z1932 37),Z6344,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2958,(R (R Z7133 u7 7) u119 119),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z501 74),Z4401,(R Z7825 u118 118),(R u74 Z501 74)⟩,⟨Z1375,Z5705,Z1375,Z1375⟩,⟨(R Z2162 u10 10),(R Z6556 u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3175,(R Z7331 u125 125),Z3175,Z3175⟩⟩,⟨⟨(R Z697 u10 10),Z4910,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1519,Z5845,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z6929,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3427,Z7437,Z3427,Z3427⟩⟩,⟨⟨Z970,Z5211,Z970,Z970⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6128 u7 7),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z7027 u118 118) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,Z7525,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z3867,Z7702,Z261⟩,⟨(R u96 Z1242 96),Z5554,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u37 Z1991 37),(R Z6385 u119 119),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R Z2998 u114 114),(R (R Z7157 u7 7) u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4581,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1399,Z5738,Z1399,Z1399⟩,⟨Z2189,(R Z6636 u118 118),Z2189,Z2189⟩,⟨Z3228,(R Z7361 u125 125),Z3228,Z3228⟩⟩,⟨⟨(R Z749 u7 7),Z5053,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1557 96),Z5867,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2345 u101 101) u125 125),Z6948,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3462,Z7455,Z3462,Z3462⟩⟩,⟨⟨Z1017,Z5293,Z1017,Z1017⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6162 u7 7),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z7066 u7 7),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3665,Z7550,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3977,(R Z7728 u119 119),(R Z295 u69 69)⟩,⟨Z1309,Z5603,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z6416,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3048 u121 121),Z7293,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z565,Z4693,Z565,Z565⟩,⟨(R u32 Z1420 32),Z5785,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2224,(R (R Z6688 u118 118) u125 125),Z2224,Z2224⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7388 u118 118) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5077,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z6046,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z6968,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3527,(R Z7478 u125 125),Z3527,Z3527⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5359,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u4 Z1828 4),Z6270,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7085 u7 7),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3716,Z7585,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7591,(R u1 Z6 1)⟩,⟨(R Z1116 u21 21),Z5369,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1845,Z6282,Z1845,Z1845⟩,⟨Z2750,(R (R Z7091 u7 7) u119 119),Z2750,Z2750⟩⟩,⟨⟨Z331,Z4041,Z7738,Z331⟩,⟨(R Z1328 u10 10),Z5646,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2064 112),(R Z6430 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,Z7300,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z595 74),Z4717,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1431 32),Z5801,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,Z6704,Z2230,Z2230⟩,⟨Z3319,(R Z7393 u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5129,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z6059,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z6985,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3536,(R Z7483 u119 119),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3813,Z7615,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1170 u21 21),Z5417,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1886 37),Z6316,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2843,(R Z7121 u7 7),Z2843,Z2843⟩⟩,⟨⟨Z382,Z4297,(R Z7778 u119 119),Z382⟩,⟨(R u74 Z1349 74),Z5692,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6516 u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3115,Z7318,Z3115,Z3115⟩⟩,⟨⟨Z660,Z4808,Z660,Z660⟩,⟨(R Z1487 u21 21),Z5827,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2255 48),(R Z6899 u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3352,Z7413,Z3352,Z3352⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5179,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),(R Z6108 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z7006,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3579,Z7512,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3848,Z7690,(R u4 Z161 4)⟩,⟨(R u32 Z1215 32),Z5504,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1968,Z6351,Z1968,Z1968⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7139 u7 7),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4433,(R (R Z7839 u119 119) u125 125),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1381,Z5720,Z1381,Z1381⟩,⟨(R u74 Z2169 74),Z6573,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3205 u118 118) u125 125),(R Z7348 u118 118),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z706,Z4940,Z706,Z706⟩,⟨(R u32 Z1530 32),Z5855,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u37 Z2306 37),Z6935,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3437,Z7442,Z3437,Z3437⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5263,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1749,(R Z6134 u7 7),Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z7053 u7 7),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3637,(R Z7530 u125 125),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z270,Z3874,(R Z7714 u119 119),Z270⟩,⟨Z1255,Z5563,Z1255,Z1255⟩,⟨(R Z2025 u101 101),(R Z6398 u125 125),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3018,(R (R Z7162 u7 7) u125 125),Z3018,Z3018⟩⟩,⟨⟨Z546,Z4613,Z546,Z546⟩,⟨Z1404,Z5744,Z1404,Z1404⟩,⟨Z2202,(R Z6652 u125 125),Z2202,Z2202⟩,⟨Z3256,Z7367,Z3256,Z3256⟩⟩,⟨⟨Z765,Z5061,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5872,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R Z6955 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3491,(R Z7460 u125 125),Z3491,Z3491⟩⟩,⟨⟨Z1030,Z5306,Z1030,Z1030⟩,⟨Z1798,Z6236,Z1798,Z1798⟩,⟨Z2648,(R Z7072 u7 7),Z2648,Z2648⟩,⟨Z3675,(R (R Z7560 u118 118) u125 125),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3764,Z7595,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1122 85),Z5381,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1852,(R Z6290 u125 125),Z1852,Z1852⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7096 u7 7),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z336,Z4129,(R Z7749 u118 118),Z336⟩,⟨(R Z1333 u10 10),Z5661,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z6440,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,Z7304,Z3080,Z3080⟩⟩,⟨⟨Z621,Z4735,Z621,Z621⟩,⟨(R u96 Z1445 96),Z5809,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,(R Z6885 u7 7),Z2234,Z2234⟩,⟨Z3323,Z7398,Z3323,Z3323⟩⟩,⟨⟨Z883,Z5143,Z883,Z883⟩,⟨Z1624,Z6074,Z1624,Z1624⟩,⟨(R u48 Z2404 48),Z6989,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3542,(R Z7487 u125 125),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,Z7620,(R u65 Z127 65)⟩,⟨Z1180,Z5476,Z1180,Z1180⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z6328,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2865,(R Z7125 u7 7),Z2865,Z2865⟩⟩,⟨⟨(R Z404 u68 68),Z4349,(R (R Z7793 u119 119) u125 125),(R Z404 u68 68)⟩,⟨Z1355,Z5696,Z1355,Z1355⟩,⟨Z2136,(R Z6532 u125 125),Z2136,Z2136⟩,⟨(R (R Z3130 u53 53) u57 57),Z7323,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4875,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1498,Z5831,Z1498,Z1498⟩,⟨(R u112 Z2269 112),Z6919,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,(R Z7418 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z936,Z5186,Z936,Z936⟩,⟨(R u96 Z1655 96),(R Z6115 u7 7),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R Z7017 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3596,(R Z7517 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3856,Z7694,(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z5529,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6363,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2985,(R Z7143 u7 7),Z2985,Z2985⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4509,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1388,Z5726,Z1388,Z1388⟩,⟨Z2176,(R Z6582 u118 118),Z2176,Z2176⟩,⟨(R Z3210 u118 118),Z7353,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z724,Z4951,Z724,Z724⟩,⟨(R u32 Z1534 32),Z5859,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,Z6940,Z2314,Z2314⟩,⟨Z3447,Z7447,Z3447,Z3447⟩⟩,⟨⟨Z993,Z5272,Z993,Z993⟩,⟨(R Z1760 u97 97),(R Z6148 u7 7),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2480 112),(R Z7058 u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3644,Z7536,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z286,Z3879,(R Z7719 u119 119),Z286⟩,⟨Z1281,Z5576,Z1281,Z1281⟩,⟨(R (R Z2029 u101 101) u119 119),Z6409,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7166 u7 7) u118 118) u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z557,Z4633,Z557,Z557⟩,⟨Z1408,Z5748,Z1408,Z1408⟩,⟨Z2206,Z6668,Z2206,Z2206⟩,⟨(R Z3262 u119 119),(R Z7379 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z772,Z5066,Z772,Z772⟩,⟨(R u32 Z1577 32),Z5942,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),Z6960,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3498,Z7471,Z3498,Z3498⟩⟩,⟨⟨(R Z1039 u68 68),Z5323,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1814 u97 97) u115 115),Z6252,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7077 u7 7) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3699,(R Z7566 u125 125),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3771,(R Z7600 u118 118),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1129 85),Z5394,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1866 u68 68),Z6295,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2797,(R Z7101 u7 7),Z2797,Z2797⟩⟩,⟨⟨(R Z347 u69 69),Z4173,(R (R Z7759 u118 118) u119 119),(R Z347 u69 69)⟩,⟨Z1338,Z5677,Z1338,Z1338⟩,⟨Z2079,Z6494,Z2079,Z2079⟩,⟨Z3092,Z7309,Z3092,Z3092⟩⟩,⟨⟨Z628,Z4757,Z628,Z628⟩,⟨(R u96 Z1452 96),Z5813,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,(R Z6890 u7 7),Z2238,Z2238⟩,⟨Z3327,Z7404,Z3327,Z3327⟩⟩,⟨⟨(R Z906 u50 50),Z5147,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1643 96),(R Z6084 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6994,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3560,Z7492,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3827,(R (R Z7626 u118 118) u125 125),(R Z139 u68 68)⟩,⟨Z1191,Z5484,Z1191,Z1191⟩,⟨(R u37 Z1929 37),(R Z6336 u119 119),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7130 u7 7),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4385,(R Z7819 u119 119),(R u74 Z498 74)⟩,⟨Z1369,Z5700,Z1369,Z1369⟩,⟨Z2142,Z6544,Z2142,Z2142⟩,⟨Z3164,(R Z7328 u119 119),Z3164,Z3164⟩⟩,⟨⟨(R Z693 u10 10),Z4903,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u85 Z1506 85),Z5836,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2279 112),Z6925,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3395,(R Z7422 u125 125),Z3395,Z3395⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5196,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1712,(R Z6120 u7 7),Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z7021 u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3616,(R Z7521 u125 125),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z250,Z3863,Z7699,Z250⟩,⟨(R u96 Z1236 96),Z5547,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u37 Z1978 37),Z6375,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7154 u7 7) u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z522,Z4545,Z522,Z522⟩,⟨Z1395,Z5731,Z1395,Z1395⟩,⟨(R u74 Z2180 74),Z6596,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3224,(R Z7358 u119 119),Z3224,Z3224⟩⟩,⟨⟨Z743,Z5024,Z743,Z743⟩,⟨(R u96 Z1548 96),Z5864,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2342 u101 101) u125 125),Z6944,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3455,Z7451,Z3455,Z3455⟩⟩,⟨⟨(R u4 Z1005 4),Z5284,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1765,(R (R Z6156 u7 7) u119 119),Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R (R Z7063 u7 7) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3651,(R Z7547 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z292,Z3884,(R Z7724 u118 118),Z292⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5585,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2039 48),Z6413,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3044,(R Z7170 u7 7),Z3044,Z3044⟩⟩,⟨⟨(R Z561 u73 73),Z4677,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1414 32),Z5767,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,(R Z6680 u118 118),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7384 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z777,Z5070,Z777,Z777⟩,⟨(R u32 Z1581 32),(R Z6032 u7 7),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),Z6965,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3506,(R Z7475 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5353,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1821,Z6260,Z1821,Z1821⟩,⟨Z2674,(R (R Z7081 u7 7) u125 125),Z2674,Z2674⟩,⟨Z3706,Z7582,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3794,(R Z7604 u125 125),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,Z5413,Z1148,Z1148⟩,⟨(R Z1870 u68 68),Z6310,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7105 u7 7),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z352 u69 69),Z4245,(R Z7763 u119 119),(R Z352 u69 69)⟩,⟨Z1342,Z5683,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6507,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3103,Z7314,Z3103,Z3103⟩⟩,⟨⟨(R Z644 u9 9),Z4773,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1466,Z5823,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z6895 u7 7),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3335,Z7408,Z3335,Z3335⟩⟩,⟨⟨Z921,Z5161,Z921,Z921⟩,⟨(R u96 Z1647 96),Z6096,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z7000 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,(R Z7497 u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3831,Z7630,(R u4 Z157 4)⟩,⟨(R u32 Z1206 32),Z5499,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u37 Z1934 37),(R Z6346 u125 125),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2959,(R Z7134 u7 7),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z502 74),Z4405,(R Z7827 u119 119),(R u74 Z502 74)⟩,⟨Z1376,Z5706,Z1376,Z1376⟩,⟨Z2164,Z6560,Z2164,Z2164⟩,⟨Z3176,Z7343,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z702 74),Z4916,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1520 32),Z5849,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6930,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3428,Z7438,Z3428,Z3428⟩⟩,⟨⟨Z979,Z5217,Z979,Z979⟩,⟨(R Z1734 u33 33),(R Z6129 u7 7),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2472 112),(R Z7028 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,(R Z7526 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z262,Z3868,Z7703,Z262⟩,⟨(R u96 Z1244 96),Z5557,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2002 u7 7),(R Z6387 u119 119),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2999,(R (R Z7158 u7 7) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4589,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1400,Z5739,Z1400,Z1400⟩,⟨Z2191,(R Z6640 u119 119),Z2191,Z2191⟩,⟨Z3233,Z7363,Z3233,Z3233⟩⟩,⟨⟨Z761,Z5055,Z761,Z761⟩,⟨(R u96 Z1558 96),Z5868,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6949,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3465,(R Z7456 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1019,Z5298,Z1019,Z1019⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6164 u7 7),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R (R Z7067 u7 7) u125 125),Z2628,Z2628⟩,⟨Z3666,(R Z7551 u125 125),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3989,(R (R Z7729 u119 119) u125 125),(R Z296 u69 69)⟩,⟨Z1311,Z5624,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6422,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7294,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u4 Z573 4),Z4697,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u32 Z1424 32),Z5787,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,(R Z6692 u119 119),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7389 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5083,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z6048,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z6969,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3528,(R (R Z7479 u118 118) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z1095,Z5360,Z1095,Z1095⟩,⟨Z1832,(R Z6274 u118 118),Z1832,Z1832⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7086 u7 7),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3724,Z7586,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R Z7592 u118 118),(R u1 Z13 1)⟩,⟨(R Z1117 u21 21),Z5370,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1846,Z6284,Z1846,Z1846⟩,⟨Z2754,(R Z7092 u7 7),Z2754,Z2754⟩⟩,⟨⟨Z332,Z4085,Z7739,Z332⟩,⟨Z1329,Z5649,Z1329,Z1329⟩,⟨(R u112 Z2065 112),(R Z6431 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,Z7301,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z607 74),Z4721,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1432 32),Z5805,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R Z6708 u125 125),Z2231,Z2231⟩,⟨Z3320,(R (R Z7394 u119 119) u125 125),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5133,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z6062,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6986,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3538,(R Z7484 u119 119),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3814,Z7616,(R u65 Z71 65)⟩,⟨(R (R Z1172 u7 7) u21 21),Z5451,(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6321,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2847,(R Z7122 u7 7),Z2847,Z2847⟩⟩,⟨⟨Z383,Z4313,Z7779,Z383⟩,⟨(R u74 Z1350 74),Z5693,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6520 u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3121,(R Z7319 u125 125),Z3121,Z3121⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4840,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1488 u21 21),Z5828,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2259 48),(R (R Z6900 u7 7) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3357,Z7414,Z3357,Z3357⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5183,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),(R Z6110 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),Z7007,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3852,Z7691,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1216 32),Z5505,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6352,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7140 u7 7) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4449,(R Z7841 u125 125),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1382,Z5721,Z1382,Z1382⟩,⟨Z2170,Z6575,Z2170,Z2170⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7349 u119 119),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z714 74),Z4942,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1531 32),Z5856,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2307,Z6936,Z2307,Z2307⟩,⟨Z3439,(R Z7443 u125 125),Z3439,Z3439⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5265,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1753,(R Z6136 u7 7),Z1753,Z1753⟩,⟨(R u112 Z2477 112),(R Z7054 u7 7),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3639,Z7532,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z272,Z3875,Z7715,Z272⟩,⟨(R (R Z1278 u9 9) u57 57),Z5565,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z6400 u125 125),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7163 u7 7) u118 118) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z547,Z4617,Z547,Z547⟩,⟨Z1405,Z5745,Z1405,Z1405⟩,⟨Z2203,(R Z6656 u118 118),Z2203,Z2203⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7369 u125 125),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z766,Z5062,Z766,Z766⟩,⟨(R u32 Z1574 32),Z5914,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6956,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3493,Z7468,Z3493,Z3493⟩⟩,⟨⟨(R Z1036 u68 68),Z5308,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1800,Z6238,Z1800,Z1800⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7073 u7 7),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3677,(R Z7561 u119 119),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3765,(R Z7596 u125 125),Z35⟩,⟨(R u85 Z1124 85),Z5389,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1856,(R Z6292 u125 125),Z1856,Z1856⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7097 u7 7),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z343,Z4133,Z7752,Z343⟩,⟨Z1335,Z5668,Z1335,Z1335⟩,⟨(R u112 Z2073 112),Z6444,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3081,Z7305,Z3081,Z3081⟩⟩,⟨⟨Z622,Z4751,Z622,Z622⟩,⟨(R u96 Z1446 96),Z5810,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R Z6886 u7 7),Z2235,Z2235⟩,⟨Z3324,Z7400,Z3324,Z3324⟩⟩,⟨⟨Z894,Z5144,Z894,Z894⟩,⟨(R u32 Z1627 32),Z6076,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6990,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3553,(R Z7488 u125 125),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R Z7622 u125 125),(R u65 Z128 65)⟩,⟨(R u85 Z1185 85),Z5478,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1924,(R Z6330 u118 118),Z1924,Z1924⟩,⟨Z2866,(R Z7126 u7 7),Z2866,Z2866⟩⟩,⟨⟨(R Z405 u68 68),Z4353,Z7794,(R Z405 u68 68)⟩,⟨Z1360,Z5697,Z1360,Z1360⟩,⟨Z2138,Z6533,Z2138,Z2138⟩,⟨(R (R Z3131 u53 53) u57 57),Z7325,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4882,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u85 Z1500 85),Z5832,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2273 112),Z6921,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3392,(R Z7419 u119 119),Z3392,Z3392⟩⟩,⟨⟨(R Z958 u51 51),Z5188,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1656 96),(R Z6116 u7 7),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R Z7018 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3613,(R Z7518 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3859,Z7695,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1229 96),Z5531,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6364,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2988,(R (R Z7144 u7 7) u125 125),Z2988,Z2988⟩⟩,⟨⟨Z512,Z4529,Z512,Z512⟩,⟨Z1389,Z5727,Z1389,Z1389⟩,⟨(R u74 Z2177 74),(R Z6584 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3211,Z7355,Z3211,Z3211⟩⟩,⟨⟨Z736,Z5001,Z736,Z736⟩,⟨(R u32 Z1535 32),Z5860,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2315 37),(R Z6941 u118 118),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3449,(R Z7448 u118 118),Z3449,Z3449⟩⟩,⟨⟨(R u4 Z995 4),Z5280,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6152 u7 7) u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7059 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3645,Z7537,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z287,Z3880,Z7720,Z287⟩,⟨(R (R Z1301 u73 73) u81 81),Z5577,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2030,Z6410,Z2030,Z2030⟩,⟨Z3031,(R (R Z7167 u7 7) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z558,Z4641,Z558,Z558⟩,⟨Z1409,Z5760,Z1409,Z1409⟩,⟨Z2209,(R Z6670 u125 125),Z2209,Z2209⟩,⟨Z3264,Z7380,Z3264,Z3264⟩⟩,⟨⟨Z773,Z5067,Z773,Z773⟩,⟨(R u32 Z1578 32),(R Z5950 u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z6961,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,Z7472,Z3500,Z3500⟩⟩,⟨⟨(R Z1040 u68 68),Z5330,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6253,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2671,(R (R Z7078 u7 7) u119 119),Z2671,Z2671⟩,⟨Z3701,Z7578,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3773,(R Z7601 u119 119),(R u1 Z41 1)⟩,⟨Z1133,Z5396,Z1133,Z1133⟩,⟨(R Z1867 u68 68),Z6298,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2807,(R (R Z7102 u7 7) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u69 69),Z4181,(R Z7760 u118 118),(R Z348 u69 69)⟩,⟨(R u74 Z1339 74),Z5678,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2083,Z6496,Z2083,Z2083⟩,⟨Z3099,Z7310,Z3099,Z3099⟩⟩,⟨⟨Z632,Z4760,Z632,Z632⟩,⟨(R u96 Z1456 96),Z5814,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R Z6891 u7 7),Z2240,Z2240⟩,⟨Z3328,Z7405,Z3328,Z3328⟩⟩,⟨⟨(R Z907 u50 50),Z5152,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1644 96),(R Z6086 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6995,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3561,Z7494,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R Z7627 u119 119),(R u4 Z152 4)⟩,⟨(R Z1199 u119 119),Z5487,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1930 37),Z6338,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R Z2892 u118 118),(R Z7131 u7 7),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z499 74),Z4389,Z7820,(R u74 Z499 74)⟩,⟨Z1371,Z5702,Z1371,Z1371⟩,⟨Z2144,Z6548,Z2144,Z2144⟩,⟨Z3166,Z7329,Z3166,Z3166⟩⟩,⟨⟨(R Z694 u10 10),Z4904,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1509 85),Z5837,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2280 112),(R Z6927 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3397,Z7434,Z3397,Z3397⟩⟩,⟨⟨Z967,Z5198,Z967,Z967⟩,⟨Z1723,(R Z6126 u7 7),Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z7022 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3617,Z7522,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z258,Z3864,(R Z7700 u118 118),Z258⟩,⟨(R u96 Z1238 96),Z5548,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u37 Z1980 37),Z6380,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7155 u7 7),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z531,Z4569,Z531,Z531⟩,⟨Z1397,Z5733,Z1397,Z1397⟩,⟨(R u74 Z2182 74),(R Z6600 u125 125),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3225,Z7359,Z3225,Z3225⟩⟩,⟨⟨Z747,Z5028,Z747,Z747⟩,⟨(R u96 Z1549 96),Z5865,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u101 101),(R Z6945 u125 125),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3456,(R Z7452 u125 125),Z3456,Z3456⟩⟩,⟨⟨Z1011,Z5288,Z1011,Z1011⟩,⟨Z1770,(R Z6159 u7 7),Z1770,Z1770⟩,⟨(R u112 Z2485 112),(R (R Z7064 u7 7) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3661,(R Z7548 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z293,Z3885,(R (R Z7726 u118 118) u125 125),Z293⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5586,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2041 48),Z6414,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7171 u7 7) u125 125),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z562 u73 73),Z4685,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1418 32),Z5779,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2219,(R Z6684 u118 118),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7386,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5071,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z6038,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z6966 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3510,Z7476,Z3510,Z3510⟩⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5357,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7082 u7 7),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3708,(R Z7583 u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3799,Z7612,(R u65 Z67 65)⟩,⟨Z1155,Z5414,Z1155,Z1155⟩,⟨(R u37 Z1873 37),Z6312,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7106 u7 7) u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z4249,(R Z7764 u119 119),Z353⟩,⟨(R u74 Z1343 74),Z5684,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6508,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3104,(R Z7315 u118 118),Z3104,Z3104⟩⟩,⟨⟨Z647,Z4779,Z647,Z647⟩,⟨Z1473,Z5824,Z1473,Z1473⟩,⟨(R u48 Z2249 48),(R (R Z6896 u7 7) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩,⟨⟨Z923,Z5164,Z923,Z923⟩,⟨(R u96 Z1648 96),(R Z6098 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z7002,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3574,Z7498,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3832,(R Z7631 u125 125),(R u4 Z158 4)⟩,⟨(R u32 Z1209 32),Z5500,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1943,(R Z6348 u125 125),Z1943,Z1943⟩,⟨Z2962,(R Z7135 u7 7),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z503 74),Z4409,(R Z7828 u119 119),(R u74 Z503 74)⟩,⟨Z1377,Z5707,Z1377,Z1377⟩,⟨(R u74 Z2166 74),Z6564,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3181,Z7344,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z703 74),Z4921,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1521 32),Z5852,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z6931 u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3430,(R Z7439 u118 118),Z3430,Z3430⟩⟩,⟨⟨(R Z983 u81 81),Z5242,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6130 u7 7),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7029 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3632,(R Z7527 u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z263,Z3869,(R Z7704 u125 125),Z263⟩,⟨(R u96 Z1245 96),Z5558,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2010,(R Z6388 u119 119),Z2010,Z2010⟩,⟨Z3005,(R (R Z7159 u7 7) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z543,Z4601,Z543,Z543⟩,⟨Z1401,Z5741,Z1401,Z1401⟩,⟨Z2197,Z6644,Z2197,Z2197⟩,⟨Z3234,Z7364,Z3234,Z3234⟩⟩,⟨⟨Z762,Z5056,Z762,Z762⟩,⟨(R u96 Z1559 96),Z5869,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2347 u101 101) u125 125),Z6950,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3467,(R Z7457 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z1022,Z5303,Z1022,Z1022⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6166 u7 7) u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R Z7068 u7 7),Z2645,Z2645⟩,⟨Z3668,(R Z7556 u125 125),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4013,Z7730,(R Z297 u69 69)⟩,⟨Z1312,Z5643,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z6424,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3050 u115 115),Z7296,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u4 Z574 4),Z4701,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u32 Z1425 32),Z5788,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,(R Z6696 u119 119),Z2227,Z2227⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7390 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5087,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z6050,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z6970 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3530,(R Z7480 u118 118),Z3530,Z3530⟩⟩,⟨⟨Z1108,Z5362,Z1108,Z1108⟩,⟨(R u4 Z1834 4),(R Z6276 u118 118),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2680 u114 114),(R Z7088 u7 7),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3756,(R Z7587 u125 125),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3762,(R Z7593 u119 119),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1119 u21 21),Z5374,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1847,Z6286,Z1847,Z1847⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7093 u7 7),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z333,Z4101,(R Z7740 u125 125),Z333⟩,⟨(R Z1330 u10 10),Z5652,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),(R Z6432 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,(R Z7302 u118 118),Z3077,Z3077⟩⟩,⟨⟨(R Z616 u68 68),Z4725,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1440 96),Z5806,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R Z6710 u125 125),Z2232,Z2232⟩,⟨Z3321,Z7395,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5137,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z6064,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R Z6987 u118 118),Z2401,Z2401⟩,⟨Z3539,(R (R Z7485 u119 119) u125 125),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R Z7617 u125 125),(R u65 Z125 65)⟩,⟨(R u85 Z1175 85),Z5453,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z6322,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2852,(R (R Z7123 u7 7) u118 118),Z2852,Z2852⟩⟩,⟨⟨Z395,Z4333,(R Z7781 u125 125),Z395⟩,⟨Z1351,Z5694,Z1351,Z1351⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6524,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7321,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4848,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1490 u21 21),Z5829,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2260 48),Z6917,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3359,Z7416,Z3359,Z3359⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5184,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),(R Z6113 u7 7),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z7008 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3591,Z7515,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3854,(R Z7692 u118 118),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1218 32),Z5508,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1972 u101 101),Z6360,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7141 u7 7) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4493,(R (R (R Z7845 u118 118) u119 119) u125 125),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1383,Z5723,Z1383,Z1383⟩,⟨(R u74 Z2171 74),Z6576,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3207 u125 125),Z7350,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u74 Z715 74),Z4943,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1532 32),Z5857,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2312 37),Z6937,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3445,Z7444,Z3445,Z3445⟩⟩,⟨⟨Z989,Z5266,Z989,Z989⟩,⟨Z1756,(R Z6142 u7 7),Z1756,Z1756⟩,⟨(R u112 Z2478 112),(R Z7055 u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3641,(R Z7534 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z284,Z3877,Z7716,Z284⟩,⟨(R (R Z1279 u9 9) u57 57),Z5572,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6406,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7164 u7 7) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z4625,Z548,Z548⟩,⟨Z1406,Z5746,Z1406,Z1406⟩,⟨Z2204,(R Z6660 u119 119),Z2204,Z2204⟩,⟨(R Z3260 u125 125),Z7377,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z768,Z5063,Z768,Z768⟩,⟨(R u32 Z1575 32),Z5926,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6957,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3495,(R Z7469 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z1037,Z5309,Z1037,Z1037⟩,⟨Z1809,Z6244,Z1809,Z1809⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7075 u7 7),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3686,(R Z7562 u119 119),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3767,Z7598,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u85 Z1126 85),Z5391,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1858,Z6293,Z1858,Z1858⟩,⟨Z2795,(R Z7098 u7 7),Z2795,Z2795⟩⟩,⟨⟨Z344,Z4153,(R Z7753 u125 125),Z344⟩,⟨(R u74 Z1336 74),Z5669,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2074 112),(R Z6446 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3086,(R Z7306 u125 125),Z3086,Z3086⟩⟩,⟨⟨Z626,Z4752,Z626,Z626⟩,⟨(R u96 Z1450 96),Z5811,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z6887 u7 7),Z2236,Z2236⟩,⟨Z3325,Z7401,Z3325,Z3325⟩⟩,⟨⟨Z897,Z5145,Z897,Z897⟩,⟨(R u32 Z1628 32),Z6080,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R Z6991 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3555,Z7490,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R (R Z7623 u118 118) u119 119),(R u65 Z129 65)⟩,⟨(R u85 Z1186 85),Z5480,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1925 37),(R Z6332 u118 118),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7127 u7 7) u125 125),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z496 74),Z4361,(R Z7795 u125 125),(R u74 Z496 74)⟩,⟨Z1362,Z5698,Z1362,Z1362⟩,⟨Z2139,Z6534,Z2139,Z2139⟩,⟨Z3158,Z7326,Z3158,Z3158⟩⟩,⟨⟨Z671,Z4899,Z671,Z671⟩,⟨(R u85 Z1503 85),Z5833,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2274 112),Z6922,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3393,Z7420,Z3393,Z3393⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5189,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),(R Z6118 u7 7),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z7019,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3614,Z7519,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3860,(R Z7696 u125 125),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1232 96),Z5541,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1976 u118 118),Z6366,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2991,(R Z7152 u7 7),Z2991,Z2991⟩⟩,⟨⟨Z518,Z4533,Z518,Z518⟩,⟨Z1390,Z5728,Z1390,Z1390⟩,⟨(R u74 Z2178 74),(R Z6588 u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3222,Z7356,Z3222,Z3222⟩⟩,⟨⟨Z737,Z5007,Z737,Z737⟩,⟨(R u96 Z1546 96),Z5862,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R Z6942 u119 119),Z2328,Z2328⟩,⟨Z3452,(R Z7449 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R u4 Z997 4),Z5281,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6153 u7 7) u119 119),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),(R Z7061 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3647,(R Z7538 u125 125),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z288,Z3881,(R Z7722 u125 125),Z288⟩,⟨(R (R Z1302 u81 81) u121 121),Z5580,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2032 48),Z6411,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3032,(R (R Z7168 u7 7) u119 119),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u73 73),Z4645,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1411,Z5764,Z1411,Z1411⟩,⟨Z2214,(R Z6672 u125 125),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7381,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z774,Z5068,Z774,Z774⟩,⟨(R u32 Z1579 32),(R Z5951 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),Z6962,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3503,(R Z7473 u125 125),Z3503,Z3503⟩⟩,⟨⟨(R Z1041 u68 68),Z5336,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6254,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2672,(R Z7079 u7 7),Z2672,Z2672⟩,⟨Z3703,Z7579,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3774,Z7602,(R u1 Z42 1)⟩,⟨Z1138,Z5408,Z1138,Z1138⟩,⟨(R Z1868 u68 68),Z6305,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7103 u7 7) u119 119),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z349 u69 69),Z4217,(R Z7761 u118 118),(R Z349 u69 69)⟩,⟨Z1340,Z5679,Z1340,Z1340⟩,⟨Z2084,Z6500,Z2084,Z2084⟩,⟨Z3100,Z7311,Z3100,Z3100⟩⟩,⟨⟨Z634,Z4763,Z634,Z634⟩,⟨(R u96 Z1457 96),Z5815,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z6892 u7 7),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,(R Z7406 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z908 u50 50),Z5156,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1645 96),(R Z6088 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6998,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3564,Z7495,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R Z7628 u119 119),(R u4 Z154 4)⟩,⟨Z1201,Z5489,Z1201,Z1201⟩,⟨(R u37 Z1931 37),Z6342,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2946,(R (R Z7132 u7 7) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z500 74),Z4397,Z7821,(R u74 Z500 74)⟩,⟨Z1374,Z5704,Z1374,Z1374⟩,⟨(R Z2159 u10 10),(R Z6552 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3167,Z7330,Z3167,Z3167⟩⟩,⟨⟨Z695,Z4905,Z695,Z695⟩,⟨(R Z1515 u125 125),Z5843,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u112 Z2281 112),(R Z6928 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3424,Z7435,Z3424,Z3424⟩⟩,⟨⟨Z968,Z5203,Z968,Z968⟩,⟨Z1730,(R Z6127 u7 7),Z1730,Z1730⟩,⟨(R u48 Z2467 48),Z7024,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3618,Z7524,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z260,Z3866,(R Z7701 u119 119),Z260⟩,⟨(R u96 Z1241 96),Z5550,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u37 Z1989 37),(R Z6384 u118 118),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7156 u7 7),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4573,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1398,Z5734,Z1398,Z1398⟩,⟨Z2183,Z6632,Z2183,Z2183⟩,⟨Z3226,Z7360,Z3226,Z3226⟩⟩,⟨⟨(R Z748 u7 7),Z5047,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1556 96),Z5866,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2344 u125 125),Z6946,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3460,Z7454,Z3460,Z3460⟩⟩,⟨⟨Z1016,Z5290,Z1016,Z1016⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6160 u7 7),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7065 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3663,Z7549,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3886,(R Z7727 u119 119),(R Z294 u69 69)⟩,⟨Z1307,Z5597,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6415,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7172 u7 7) u125 125),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z564 u73 73),Z4689,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1419 32),Z5784,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2223,(R (R Z6686 u118 118) u125 125),Z2223,Z2223⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7387 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5072,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z6042,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R Z6967 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3512,Z7477,Z3512,Z3512⟩⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5358,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u4 Z1825 4),Z6268,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7084 u7 7),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3715,(R Z7584 u119 119),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3800,(R Z7613 u118 118),(R u65 Z68 65)⟩,⟨Z1166,Z5415,Z1166,Z1166⟩,⟨(R u37 Z1875 37),Z6313,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2840,(R Z7118 u7 7),Z2840,Z2840⟩⟩,⟨⟨(R u4 Z372 4),Z4277,(R (R Z7765 u119 119) u125 125),(R u4 Z372 4)⟩,⟨(R u74 Z1347 74),Z5685,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6512,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R Z7316 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z648,Z4790,Z648,Z648⟩,⟨Z1479,Z5825,Z1479,Z1479⟩,⟨(R u48 Z2253 48),(R (R Z6897 u7 7) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,(R Z7410 u125 125),Z3339,Z3339⟩⟩,⟨⟨Z926,Z5171,Z926,Z926⟩,⟨(R u96 Z1649 96),(R Z6100 u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z7003,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3842,(R Z7632 u125 125),(R u4 Z159 4)⟩,⟨(R u32 Z1210 32),Z5501,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1950,Z6349,Z1950,Z1950⟩,⟨Z2965,(R (R Z7136 u7 7) u125 125),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z504 74),Z4413,(R (R Z7829 u119 119) u125 125),(R u74 Z504 74)⟩,⟨Z1378,Z5712,Z1378,Z1378⟩,⟨Z2167,(R Z6566 u125 125),Z2167,Z2167⟩,⟨Z3182,Z7346,Z3182,Z3182⟩⟩,⟨⟨(R u74 Z704 74),Z4926,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1522 32),Z5853,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6932,Z2295,Z2295⟩,⟨Z3433,(R Z7440 u119 119),Z3433,Z3433⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5253,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6131 u7 7),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z7030 u118 118) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3633,Z7528,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z265,Z3870,Z7712,Z265⟩,⟨(R u96 Z1247 96),Z5560,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z6392,Z2021,Z2021⟩,⟨Z3006,(R Z7160 u7 7),Z3006,Z3006⟩⟩,⟨⟨Z544,Z4605,Z544,Z544⟩,⟨Z1402,Z5742,Z1402,Z1402⟩,⟨Z2198,Z6648,Z2198,Z2198⟩,⟨Z3235,(R Z7365 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z763,Z5058,Z763,Z763⟩,⟨(R u96 Z1560 96),Z5870,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z6952,Z2348,Z2348⟩,⟨Z3488,Z7458,Z3488,Z3488⟩⟩,⟨⟨Z1024,Z5304,Z1024,Z1024⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6168 u7 7) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7069 u7 7),Z2646,Z2646⟩,⟨Z3670,(R (R Z7557 u118 118) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4029,Z7734,(R Z298 u69 69)⟩,⟨Z1316,Z5644,Z1316,Z1316⟩,⟨(R u112 Z2058 112),Z6428,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7297,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z588 u10 10),Z4705,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1426 32),Z5794,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,(R (R Z6698 u119 119) u125 125),Z2228,Z2228⟩,⟨Z3317,(R (R Z7391 u118 118) u125 125),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5097,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z6057,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z6982,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3531,(R Z7481 u118 118),Z3531,Z3531⟩⟩,⟨⟨Z1114,Z5363,Z1114,Z1114⟩,⟨(R u4 Z1837 4),(R Z6278 u119 119),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2748,(R Z7089 u7 7),Z2748,Z2748⟩,⟨Z3758,Z7588,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37341 ok37341)
