import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36315 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 14093889002893577404510) (lf 7305793449980110340134) (lf 1106053)) (node (lf 52231030431771) (lf 8855148809891132719132) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 9298276015816687157320) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139091) (lf 1157555959674814538) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 10403045515) (lf 3391821) (lf 8781596046065551425610) (lf 10403045515)) (node (lf 89464347826477860678582280) (lf 7527046288075924013086) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 1157540562082611208) (lf 128107132035209) (lf 128107132035209)) (node (lf 729121) (lf 1071931485487726600) (lf 729121) (lf 729121))) (node (node (lf 44533509398537) (lf 7526956208386795044880) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879653521) (lf 8043681228427855724584) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 738678859507204116) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 108861181181966) (lf 16846250187) (lf 16846250187))) (node (node (lf 1253401) (lf 9372080975723843518480) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 9150512897748741242926) (lf 138001394393243) (lf 138001394393243)) (node (lf 14295916741) (lf 1157532867514368038) (lf 14295916741) (lf 14295916741)) (node (lf 138555109834932) (lf 115458787917846) (lf 138555109834932) (lf 138555109834932)))) (node (node (node (lf 13221798021) (lf 2105585) (lf 1044926380263669798) (lf 13221798021)) (node (lf 8191210140627843104910) (lf 6862972507520915324956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 9372026966613175435342) (lf 117111747289221) (lf 117111747289221)) (node (lf 8191345281055680184474) (lf 1126030759531855982) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 8560118009301034123400) (lf 7379535385880762466334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129207314784459) (lf 738678858970333196) (lf 129207314784459) (lf 129207314784459)) (node (lf 9445732885817342951584) (lf 7231871351402665394188) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252833928) (lf 9371648630159615164432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515701) (lf 9372062974519473537064) (lf 1515701) (lf 1515701)) (node (lf 8191291231262545068174) (lf 1125988427461771284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69276682272814) (lf 8560199055398266290190) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7969822190145161560200) (lf 7600770210677578252312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 9372026952319524274228) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748167) (lf 13288128545) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654621479094) (lf 127553684439066) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 40134926016521) (lf 3490073) (lf 127556905664586) (lf 40134926016521)) (node (lf 3490021413) (lf 7822257242551085383708) (lf 3490021413) (lf 3490021413)) (node (lf 118210990497927) (lf 9298276037806919712880) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832804045) (lf 8559955857719852957704) (lf 14832804045) (lf 14832804045))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 9371873817837565493278) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1044923633632083980) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 7453376395475658784780) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 7600833256674315042832) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639127) (lf 8043699245025388494892) (lf 12416639127) (lf 12416639127)) (node (lf 14027448521) (lf 1125988427595989014) (lf 14027448521) (lf 14027448521)) (node (lf 8855513644349823500462) (lf 7305658332095684329492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 837756402579759242) (lf 7379508360984463310872) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228243487) (lf 7527172404258653405242) (lf 4228243487) (lf 4228243487)) (node (lf 8120901719) (lf 17248927854) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 115459727441956) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 92919001325701) (lf 3391797) (lf 7748542345840383574084) (lf 92919001325701)) (node (lf 100617059377319) (lf 8043744272225569259548) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 725160912994074632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967070935) (lf 111059801817096) (lf 14967070935) (lf 14967070935))) (node (node (lf 113810124955783) (lf 981891931754414110) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288719405) (lf 7600842277067709333544) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 882794047180668942) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789404873) (lf 90169483231246) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47282624069655) (lf 7600959357463881646096) (lf 47282624069655) (lf 47282624069655)) (node (lf 8120639529) (lf 7379508373079091216430) (lf 8120639529) (lf 8120639529)) (node (lf 117661972979906) (lf 1157562553523453978) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153054011731607728) (lf 84672461881366) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 85837127663781805736230924) (lf 9372026936926361485336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 9372026955618059157562) (lf 499761) (lf 499761)) (node (lf 16711884953) (lf 945864782056669254) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 8560199067492894195748) (lf 138004481663163) (lf 138004481663163))))) (node (node (node (node (lf 1597575) (lf 14093889002892771967038) (lf 882796793678037030) (lf 1597575)) (node (lf 52231030431759) (lf 6862945485923151052828) (lf 52231030431759) (lf 52231030431759)) (node (lf 1728707) (lf 9298086866831360507980) (lf 1728707) (lf 1728707)) (node (lf 138003542139035) (lf 141301337915474) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 1155085) (lf 3391829) (lf 9224444004624952574026) (lf 1155085)) (node (lf 128104984289447) (lf 6862972508620426952734) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 1071945231127920648) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1827025) (lf 7453124193896525578252) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849055752) (lf 9371630615761105649680) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550856885) (lf 8855355982071061905448) (lf 12550856885) (lf 12550856885)) (node (lf 131405666967695) (lf 10805739540) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 9530343438) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759285257) (lf 6420169582758764707864) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856923) (lf 9150548926545760272430) (lf 16845856923) (lf 16845856923)) (node (lf 119311307415701) (lf 1157536166049300518) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114800359) (lf 137449020801046) (lf 17114800359) (lf 17114800359)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 115461874925636) (lf 11208302727)) (node (lf 270365) (lf 8043564128240474112028) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 9298239993616737894484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241869901) (lf 8781280757807751200776) (lf 6241869901) (lf 6241869901))) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 59927477723173) (lf 7896044219945569435678) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410416439435) (lf 10805673996) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925351) (lf 8781397853597086302220) (lf 1925351) (lf 1925351))) (node (node (lf 46732801155093) (lf 7379409277394614468624) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 8855220876281263800364) (lf 12148056213) (lf 12148056213)) (node (lf 8781650092016033906830) (lf 1157516373765963798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 1044913186124136462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738724379) (lf 6346436649659320827928) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9150485880549023481910) (lf 12685058221) (lf 12685058221)) (node (lf 14564384919) (lf 13557309514) (lf 14564384919) (lf 14564384919)) (node (lf 1693423836756508760) (lf 891797395863027738) (lf 1693423836756508760) (lf 1693423836756508760)))) (node (node (node (lf 39585103085577) (lf 3440925) (lf 127557442535506) (lf 39585103085577)) (node (lf 99517413499013) (lf 9150422815860589019164) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 88520216551438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14832738461) (lf 84671522357256) (lf 14832738461) (lf 14832738461))) (node (node (lf 42882966880271) (lf 3539325) (lf 42882966880271) (lf 42882966880271)) (node (lf 91277957943850287122137102) (lf 9150566932148176764958) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 1157555955514064908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 7748542315054057996300) (lf 16040911015) (lf 16040911015))) (node (node (lf 810733705035423876) (lf 6715398548333900709904) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819292311) (lf 8855364991469339918380) (lf 12819292311) (lf 12819292311)) (node (lf 16174948557) (lf 10335035418) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 108861583835156) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952621706) (lf 8043618169236979400728) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325103) (lf 9298077849736501100602) (lf 12819325103) (lf 12819325103)) (node (lf 5973385241) (lf 1157533969039278148) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 137449960325156) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110511187435657) (lf 3522871) (lf 945863681135755332) (lf 110511187435657)) (node (lf 127005875364007) (lf 9371927859933582409756) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 747686057956655112) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038159) (lf 130851011411976) (lf 14967038159) (lf 14967038159))) (node (node (lf 7600770206283894702214) (lf 1080973874818842696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 7379508369780556333096) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 909815644944941070) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 7748371179367729233934) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118208171548823) (lf 7600977371862391160848) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 8043618181331607306286) (lf 12416639129) (lf 12416639129)) (node (lf 48933972369477) (lf 17248321572) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582629) (lf 7748371183765775745046) (lf 16980582629) (lf 16980582629))) (node (node (lf 103914386137229) (lf 6198817663272125448220) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564833) (lf 8855355999663247949896) (lf 1564833) (lf 1564833)) (node (lf 67626206978075) (lf 141300532609094) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135045110511911098) (lf 8781596025174830497828) (lf 1135045110511911098) (lf 1135045110511911098))))) (node (node (node (node (lf 10000343173) (lf 2105473) (lf 891803992932794406) (lf 10000343173)) (node (lf 86441664369572614550765582) (lf 6862963500321660567580) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5100863557) (lf 9150666036628746534988) (lf 5100863557) (lf 5100863557)) (node (lf 138003676356811) (lf 1071984265468428392) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289445) (lf 8043564129339985739806) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 725157614727577612) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 7453151215494289850380) (lf 1810641) (lf 1810641))) (node (node (lf 114908697059465) (lf 6420169578360718196752) (lf 114908697059465) (lf 114908697059465)) (node (lf 1523892) (lf 8855392010868080934952) (lf 1523892) (lf 1523892)) (node (lf 131406606491851) (lf 891801246838079508) (lf 131406606491851) (lf 131406606491851)) (node (lf 61579966644268) (lf 7453367389375915655182) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 84122774184073) (lf 7600761203478323494936) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (node (lf 14295802005) (lf 1157552658723962918) (lf 14295802005) (lf 14295802005)) (node (lf 16711999671) (lf 91269800181786) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 137452107808836) (lf 13355835527)) (node (lf 1319069) (lf 8043591149838238384156) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820701) (lf 7453124191697502322696) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 9297996769550045495326) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 1157532865769537548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1908965) (lf 115458116829196) (lf 1908965) (lf 1908965))) (node (node (lf 378330957880688661) (lf 6420223621556246741008) (lf 378330957880688661) (lf 378330957880688661)) (node (lf 12685058213) (lf 8855274919476792344620) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 882794047717539862) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485231) (lf 6124994653782087483412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 49481915793435) (lf 8855193843688383250456) (lf 49481915793435) (lf 49481915793435)) (node (lf 16980091053) (lf 9371900852629469298742) (lf 16980091053) (lf 16980091053)) (node (lf 14430134471) (lf 17248698450) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070709319761976) (lf 7305658340891777351716) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 92918464454791) (lf 3359007) (lf 15570141288) (lf 92918464454791)) (node (lf 1026915284316102788) (lf 9150485866255372320796) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120453701) (lf 141300800765985) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604059) (lf 7453223270889304653832) (lf 8523604059) (lf 8523604059))) (node (node (lf 113809185431691) (lf 3441023) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746023) (lf 9298239963929923944478) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 1157506477624295438) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 1071933684510982156) (lf 1908841) (lf 1908841))) (node (node (lf 954862087519248516) (lf 7895990169053459496976) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499287) (lf 8043744281021662281772) (lf 1499287) (lf 1499287)) (node (lf 8855378520966094717072) (lf 891801247240732698) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279995991999184944) (lf 9932996628) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 51129237069845) (lf 9298059816646293913624) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 8043735281518988918842) (lf 12819292319) (lf 12819292319)) (node (lf 14564384981) (lf 141300398391364) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 8560172045895129923620) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 7379382255801213173892) (lf 3473729) (lf 909835983628353606) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 6346436652957855711262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 17248092168) (lf 128107668906183) (lf 128107668906183)) (node (lf 14966972575) (lf 8560172030501967134728) (lf 14966972575) (lf 14966972575))) (node (node (lf 7600842271574514024582) (lf 1135043458626453624) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 9150404808059149271080) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330891) (lf 1157552657113350158) (lf 61029271330891) (lf 61029271330891)) (node (lf 9150666052579048063176) (lf 91268994875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 100615985488007) (lf 9298077826646756917264) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416524441) (lf 7896107279136445759534) (lf 12416524441) (lf 12416524441)) (node (lf 12544200349672429731860) (lf 1044925284308811812) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711983285) (lf 7231871356900223533078) (lf 16711983285) (lf 16711983285))) (node (node (lf 8117414157133615939724) (lf 6715326497336932417564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 9150512912042392404040) (lf 1548449) (lf 1548449)) (node (lf 67626341195803) (lf 1157562556476244038) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732019261) (lf 107763280150566) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 11074117765) (lf 1056881) (lf 8781559997477323096102) (lf 11074117765)) (node (lf 122606218076303) (lf 8043555121041219354652) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840344261) (lf 9372081008709192351820) (lf 125907840344261) (lf 125907840344261)) (node (lf 120410684874907) (lf 130852689133676) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 41784394874893) (lf 3408225) (lf 41784394874893) (lf 41784394874893)) (node (lf 6789194545579406164104) (lf 6863008537417445982238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6040436811) (lf 725162012774154252) (lf 6040436811) (lf 6040436811)) (node (lf 2105561) (lf 84671790792716) (lf 2105561) (lf 2105561))) (node (node (lf 114910844559497) (lf 7526974222785304559632) (lf 114910844559497) (lf 114910844559497)) (node (lf 1387141674337476628) (lf 9150666016837537234984) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 122609439662223) (lf 1157552657516003348) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 9224254820455253835790) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6789122479188201341064) (lf 6346391613663047041048) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 52232641470487) (lf 1157562554328760358) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114521783) (lf 107762474844186) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 13288439878) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 9371765730346996776988) (lf 29140078370853) (lf 29140078370853)) (node (lf 5772001351) (lf 9298239996915272777818) (lf 5772001351) (lf 5772001351)) (node (lf 14832853205) (lf 5682263782215928414216) (lf 14832853205) (lf 14832853205))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96768634421388) (lf 7600977379558972555294) (lf 96768634421388) (lf 96768634421388)) (node (lf 59928551710789) (lf 945832893064945676) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876133) (lf 137448349712396) (lf 1876133) (lf 1876133))) (node (node (lf 117108525703317) (lf 8855193839290336739344) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437260579666835849238) (lf 9150485875051465343020) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 7583965257) (lf 1157552657650221078) (lf 7583965257) (lf 7583965257)) (node (lf 131407143362735) (lf 90169885884436) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 120407060603019) (lf 9371720692151699734552) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341791) (lf 9150666024534118629430) (lf 4228341791) (lf 4228341791)) (node (lf 122609976533143) (lf 884769) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712016089) (lf 9224119724561060380708) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 110512261111943) (lf 3457321) (lf 16778215532) (lf 110512261111943)) (node (lf 29689901285415) (lf 8043708243428550230044) (lf 29689901285415) (lf 29689901285415)) (node (lf 57730333745223) (lf 725156514947497992) (lf 57730333745223) (lf 57730333745223)) (node (lf 6376054815) (lf 7231871349203642138632) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938927759) (lf 878288799225069596) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071953480082833550) (lf 7527046293573482151976) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912724033677) (lf 1157516373229092878) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500509225) (lf 6051225688587089690638) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47832447000599) (lf 7527091316375616405520) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639543) (lf 9150666019036560490540) (lf 8120639543) (lf 8120639543)) (node (lf 6107619411) (lf 1044923634571608090) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 7453376399873705295892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85835946946058649289785356) (lf 8043744270026546003992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325151) (lf 9298140900131284402234) (lf 17114325151) (lf 17114325151)) (node (lf 14564368585) (lf 909835987185123398) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 891802893421166628) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 7379454317793767399556) (lf 3375433) (lf 8781596043866528170054) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 8043537107742221467678) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1157533965012746248) (lf 114912455598217) (lf 114912455598217)) (node (lf 761945) (lf 8781559980984648679432) (lf 761945) (lf 761945))) (node (node (lf 44531361898509) (lf 6198790635077291409424) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686383) (lf 8855274917277769089064) (lf 16174686383) (lf 16174686383)) (node (lf 100948774286038799349235726) (lf 1125988427059118094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 8560036925811680657422) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 963857191877664902) (lf 8043744265628499492880) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 67624059232283) (lf 9298077843139431333934) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311307530389) (lf 11140382753) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980287669) (lf 9224119716864478986262) (lf 16980287669) (lf 16980287669))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 8855419050058031251528) (lf 2105529) (lf 2105529)) (node (lf 67626072629275) (lf 1157552661139882058) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599005) (lf 127554489745446) (lf 16980599005) (lf 16980599005)))))) (node (node (node (node (node (lf 1138821) (lf 14093889002893577404478) (lf 7453367402570055188518) (lf 1138821)) (node (lf 34636696838159) (lf 9150296715071022415900) (lf 34636696838159) (lf 34636696838159)) (node (lf 1614019) (lf 9372062992111659581512) (lf 1614019) (lf 1614019)) (node (lf 121510733439131) (lf 1157562556744679498) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 13624270987) (lf 3457357) (lf 1044946171472969802) (lf 13624270987)) (node (lf 89464347826477860678565896) (lf 8043555122140730982430) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 1044923633363648520) (lf 128107668906121) (lf 128107668906121)) (node (lf 106390194915959185433296928) (lf 6051171644292049518604) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82208726765350394861289480) (lf 8043465042451602014224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16174686377) (lf 8855337967672552390696) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 1157515274120101908) (lf 114912858300559) (lf 114912858300559)) (node (lf 137454927306954) (lf 111060204470286) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 13745439023113) (lf 5829873772398985314328) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 9298086850338686091310) (lf 12819325083) (lf 12819325083)) (node (lf 117112149942421) (lf 891803996489564198) (lf 117112149942421) (lf 117112149942421)) (node (lf 136354744402100) (lf 127553416003606) (lf 136354744402100) (lf 136354744402100)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 1071947978162143270) (lf 7231862348606289805445)) (node (lf 8191210140627843072142) (lf 7379481341585722294300) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840311429) (lf 9298276019115222040654) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224371956933029675162) (lf 1157562559160598638) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118009301034107016) (lf 7527109338470707314718) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410282221707) (lf 1157515273583230988) (lf 120410282221707) (lf 120410282221707)) (node (lf 1892581) (lf 7305658327697637818380) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 6198817656675055681552) (lf 1220629) (lf 1220629)) (node (lf 12685058213) (lf 9372080988917983051816) (lf 12685058213) (lf 12685058213)) (node (lf 8781587041621250719886) (lf 1157562553120800788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735787) (lf 909805197302775822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 8043492068447412797464) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9372080995515052818484) (lf 12685107373) (lf 12685107373)) (node (lf 14564384979) (lf 13288874054) (lf 14564384979) (lf 14564384979)) (node (lf 136354878636214) (lf 10335649818) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 40134926082057) (lf 3522841) (lf 13556875338) (lf 40134926082057)) (node (lf 99517413531813) (lf 7896044218846057807900) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151111) (lf 9372063014101892137072) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980353237) (lf 5682272789415183171592) (lf 16980353237) (lf 16980353237))) (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770711055) (lf 8043735266125826129950) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 1157552656979132428) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 7748524300655548481548) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670533) (lf 7895981161854204739600) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515703) (lf 8855355984270085161004) (lf 1515703) (lf 1515703)) (node (lf 16174948559) (lf 738678859909857306) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762365821102) (lf 7453232284685629177876) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981871590655615114) (lf 7379517368183718068248) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341871) (lf 8855337977568157040698) (lf 8523341871) (lf 8523341871)) (node (lf 5973401625) (lf 16778535034) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 127554355527716) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 110511187370117) (lf 3424565) (lf 8781560013969997512772) (lf 110511187370117)) (node (lf 96218610196615) (lf 8855419025868775440412) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 1157506477221642248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070927) (lf 115457848393736) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198697607) (lf 927848737299611694) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719377) (lf 7895990182247599030312) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769868) (lf 1157532865903755278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 128108608430249) (lf 7231862345302922264590) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47282624118807) (lf 7822320286348798918672) (lf 47282624118807) (lf 47282624118807)) (node (lf 8120639513) (lf 7379517380278345973806) (lf 8120639513) (lf 8120639513)) (node (lf 119860996235458) (lf 747687708901818404) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445818464106941382832) (lf 8559982887014198624278) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86322065875085) (lf 9298275989428408090648) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 9298276008120105762874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1794139) (lf 1157540566243360838) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447770) (lf 8781559996377811468324) (lf 1144052860663447770) (lf 1144052860663447770))))) (node (node (node (node (lf 1597579) (lf 17114816751) (lf 8781532975879558823974) (lf 1597579)) (node (lf 86440483642843358226989070) (lf 7379454319987958022172) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 1157555960211685458) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 24740957921293) (lf 3424597) (lf 1071984262045859944) (lf 24740957921293)) (node (lf 128105521160359) (lf 7379481342685233922078) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 1157555955245629448) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105567) (lf 7748272099076415275020) (lf 2105567) (lf 2105567))) (node (node (lf 79724190736521) (lf 5829873768000938803216) (lf 79724190736521) (lf 79724190736521)) (node (lf 12483739828) (lf 9298077839840896450600) (lf 12483739828) (lf 12483739828)) (node (lf 122609439695047) (lf 17248190484) (lf 122609439695047) (lf 122609439695047)) (node (lf 68726792233005) (lf 130851414065166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107210772) (lf 6862891440528599253016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 9371909855430677545006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368533) (lf 945847192018108454) (lf 14564368533) (lf 14564368533)) (node (lf 17114800343) (lf 8560172038198548529174) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 127556503011396) (lf 13355786375)) (node (lf 270361) (lf 8855220867485170778140) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 9372026969911710318676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369947) (lf 6051171642093026263048) (lf 8389369947) (lf 8389369947))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 8043618172535514284062) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226456770) (lf 9396297740) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 7526983229984559317008) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482917) (lf 9371729710346070769708) (lf 1482917) (lf 1482917)) (node (lf 5436465229) (lf 10066599958) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735727) (lf 8781695092272004923406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738740763) (lf 6420223625954293252120) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9371846809433940754486) (lf 12685058205) (lf 12685058205)) (node (lf 122609976631495) (lf 17248632906) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693423836756508728) (lf 1071941381092376602) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 39585103151113) (lf 3473693) (lf 14093746258) (lf 39585103151113)) (node (lf 125906229502117) (lf 9297996768450533867548) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 88520619204628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980353181) (lf 8559982879317617229832) (lf 16980353181) (lf 16980353181))) (node (node (lf 42884040622095) (lf 3359103) (lf 42884040622095) (lf 42884040622095)) (node (lf 97318524477583) (lf 9298140884738121613342) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1125988426924900364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892551) (lf 945832894810177548) (lf 1892551) (lf 1892551))) (node (node (lf 954848893111279748) (lf 7379481334988652527632) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1564855) (lf 9298086849239174463532) (lf 1564855) (lf 1564855)) (node (lf 14027432081) (lf 10805788698) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 111060607123476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 7822320290746845429784) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8043708259921224646714) (lf 12819325087) (lf 12819325087)) (node (lf 8120901705) (lf 1157536168062566468) (lf 8120901705) (lf 8120901705)) (node (lf 8523833435) (lf 7305793448880598712356) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 8781695121958818873412) (lf 110512261177481)) (node (lf 1035927981531660455) (lf 9372026939125384740892) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147973) (lf 1157516372826439688) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587351) (lf 137448081276936) (lf 17114587351) (lf 17114587351))) (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 9371756729744811786280) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139599) (lf 1157536164438687758) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905372803241) (lf 738668411462385678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 100615582834823) (lf 7896125277042280857616) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622761) (lf 8855274920576303972398) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 882795697723179044) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582613) (lf 8781388851895389683734) (lf 16980582613) (lf 16980582613))) (node (node (lf 121506572181645) (lf 6346391615862070296604) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105535) (lf 9150503904843137646664) (lf 2105535) (lf 2105535)) (node (lf 52232909905995) (lf 1071965573770756166) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144052309766652090) (lf 8781695104366632828964) (lf 1144052309766652090) (lf 1144052309766652090))))) (node (node (node (node (lf 11074084997) (lf 1056895) (lf 8781541983078813581350) (lf 11074084997)) (node (lf 87421577519247) (lf 7527046286976412385308) (lf 87421577519247) (lf 87421577519247)) (node (lf 5637734469) (lf 9298239989218691383372) (lf 5637734469) (lf 5637734469)) (node (lf 122610245001371) (lf 1157555961688080488) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 24191134990349) (lf 3539287) (lf 24191134990349) (lf 24191134990349)) (node (lf 101716168319113) (lf 6862999530218191224862) (lf 101716168319113) (lf 101716168319113)) (node (lf 49483258363979) (lf 1157503178955145228) (lf 49483258363979) (lf 49483258363979)) (node (lf 2105565) (lf 82472767504396) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559503) (lf 6715317483540607893520) (lf 114910844559503) (lf 114910844559503)) (node (lf 1523894) (lf 8855401018067335692328) (lf 1523894) (lf 1523894)) (node (lf 122609439694991) (lf 909815645347594260) (lf 122609439694991) (lf 122609439694991)) (node (lf 68177036410924) (lf 8560172033800502018062) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 119307280507017) (lf 8043483061248158040088) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 9372026949020989390894) (lf 8389107771) (lf 8389107771)) (node (lf 8117540287063797563540) (lf 141298385125414) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16711868599) (lf 7453232287984164061210) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 11208417415) (lf 3440913) (lf 111063962566726) (lf 11208417415)) (node (lf 1319065) (lf 6863008536317934354460) (lf 1319065) (lf 1319065)) (node (lf 47284235075655) (lf 9372026971011221946454) (lf 47284235075655) (lf 47284235075655)) (node (lf 8389369933) (lf 7748272096877392019464) (lf 8389369933) (lf 8389369933))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 9371783745845017919518) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 891801246301208588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477))) (node (node (lf 46182978224149) (lf 7379454313390888255504) (lf 46182978224149) (lf 46182978224149)) (node (lf 12685058197) (lf 9371783753541599313964) (lf 12685058197) (lf 12685058197)) (node (lf 5436448841) (lf 1157532866440626198) (lf 5436448841) (lf 5436448841)) (node (lf 131407411798191) (lf 82473304375316) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 49481915809819) (lf 6420241640352802766872) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091037) (lf 8043744286519220420662) (lf 16980091037) (lf 16980091037)) (node (lf 118211661586583) (lf 15570108449) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040041) (lf 7453232293481722200100) (lf 2040041) (lf 2040041)))) (node (node (node (lf 110510650499207) (lf 3408159) (lf 130857453863016) (lf 110510650499207)) (node (lf 1026919682362613892) (lf 9371846795140289593372) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166964805) (lf 141302814277665) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376087583) (lf 7748371176069194350600) (lf 6376087583) (lf 6376087583))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 9372026940224896368670) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849541) (lf 1157507577135939598) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642313) (lf 6051198666989325418510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 8043564121643404345360) (lf 1237015) (lf 1237015)) (node (lf 12819292327) (lf 8855419034664868462636) (lf 12819292327) (lf 12819292327)) (node (lf 1728595) (lf 1157536165243994138) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 130851816718356) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 33537051025421) (lf 8855355973274968883224) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 8043744288718243676218) (lf 17114325175) (lf 17114325175)) (node (lf 14564384969) (lf 1157555959272161348) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 8781532974780047196196) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 7379454313395251101828) (lf 3506497) (lf 8781560015069509140550) (lf 7379454313395251101828)) (node (lf 1384489) (lf 6420223629252828135454) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 882794046778015752) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587295) (lf 7453376393276635529224) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187857) (lf 1144052856904466556) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 141296774512654) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063144) (lf 7231871352502177021966) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118209782210711) (lf 9371864802941729341456) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 8855337970971087274030) (lf 16711622825) (lf 16711622825)) (node (lf 12544200349672429617172) (lf 1157552658589745188) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711852213) (lf 7453232285785140805654) (lf 16711852213) (lf 16711852213))) (node (node (lf 8117414157133615890572) (lf 6862900449926877265948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105533) (lf 9371873840927309676616) (lf 2105533) (lf 2105533)) (node (lf 67626072694859) (lf 945866983227408458) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227553884) (lf 108862791794726) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 13221601413) (lf 2105599) (lf 9224281855247157641254) (lf 13221601413)) (node (lf 7010483411371519295630) (lf 8855211860285916020764) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 112713432342661) (lf 8855419053356566134862) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003407855771) (lf 141303216980076) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 95117487743115) (lf 3440993) (lf 95117487743115) (lf 95117487743115)) (node (lf 8560118009301034123428) (lf 7379517371482252951582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 1157507577001721868) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777825) (lf 90169349013516) (lf 1777825) (lf 1777825))) (node (node (lf 7674566190327676371080) (lf 7600761199080276983824) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363464596172608667668) (lf 9298239969427482083368) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 131405532684431) (lf 88520619032596) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 7748524301755060109326) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969714099905612644488) (lf 6420178589958019465240) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094009373) (lf 9371765743541136310324) (lf 4094009373) (lf 4094009373)) (node (lf 47834326425623) (lf 13153894433) (lf 47834326425623) (lf 47834326425623)) (node (lf 15503909047) (lf 108861986488346) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 1122313) (lf 3408153) (lf 130855172161606) (lf 1122313)) (node (lf 28590255439909) (lf 7379535384781250838556) (lf 28590255439909) (lf 28590255439909)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853197) (lf 6051198663690790535176) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103365905588364) (lf 8043699237328807100446) (lf 103365905588364) (lf 103365905588364)) (node (lf 42336231399437) (lf 945844441829752844) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 7453367388276404027404) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 6420241635954756255760) (lf 99516071190661) (lf 99516071190661)) (node (lf 1396149973103861782) (lf 9298059827641410191404) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 5436416017) (lf 88520753250326) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 8560027921910960783380) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102815008776331) (lf 7379481339386699038744) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 9372026953419035902006) (lf 8523341883) (lf 8523341883)) (node (lf 14430036119) (lf 1319020) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 107763145932836) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 84122371432581) (lf 3506473) (lf 137454926381166) (lf 84122371432581)) (node (lf 3087335463) (lf 9371873816738053865500) (lf 3087335463) (lf 3087335463)) (node (lf 57729259986953) (lf 1157502079175065608) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604047) (lf 747672312182259720) (lf 8523604047) (lf 8523604047))) (node (node (lf 113810124972175) (lf 878304192388087836) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731410574) (lf 8855211866882985787432) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793800333) (lf 9529729038) (lf 121509793800333) (lf 121509793800333)) (node (lf 65978214719528) (lf 84671925010446) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 47832447049751) (lf 9371765723749927010320) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 49483795300435) (lf 1157552657918656538) (lf 49483795300435) (lf 49483795300435)) (node (lf 132507192074417) (lf 7748524305053594992660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127537679366701088780) (lf 8855419023669752184856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516157) (lf 9371927876426256826426) (lf 516157) (lf 516157)) (node (lf 16711885013) (lf 1157536168196784198) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 8781541981979301953572) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 9597722763) (lf 3457353) (lf 1071965570348187718) (lf 9597722763)) (node (lf 57727112241161) (lf 8855193846986918133790) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 909815644542287880) (lf 128107668906181) (lf 128107668906181)) (node (lf 761937) (lf 9224281838754483224584) (lf 761937) (lf 761937))) (node (node (lf 26939175854089) (lf 6346364587667236257808) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686313) (lf 9150422822457658785832) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 1157562552718147598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 747675610717143054) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 963870386419859607) (lf 9372026932528314974224) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450011) (lf 7896134300734210031662) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330785989) (lf 11141390374) (lf 121510330785989) (lf 121510330785989)) (node (lf 15369674933) (lf 107762206408726) (lf 15369674933) (lf 15369674933))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 9150666034429723279432) (lf 1450145) (lf 1450145)) (node (lf 104575551798932480008470554) (lf 111061479817290) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598973) (lf 11140956198) (lf 16980598973) (lf 16980598973)))))) (node (node (node (node (node (lf 1597573) (lf 14093889002893577273406) (lf 7748515307749944885286) (lf 1597573)) (node (lf 52228882882575) (lf 9297870667660967264284) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 9372081006510169096264) (lf 1630403) (lf 1630403)) (node (lf 138003542139083) (lf 1044950573076250706) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 13624369291) (lf 3490125) (lf 8781695125257353756746) (lf 13624369291)) (node (lf 92919941079177) (lf 9371720695450234617886) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1157552656710696968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827037) (lf 78074720927756) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849072140) (lf 8855121781696298680336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 9298059825442386935848) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967751) (lf 747686058761961492) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 115458251046926) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31337759301653) (lf 6198808653873847435288) (lf 31337759301653) (lf 31337759301653)) (node (lf 16845889723) (lf 9371873826633658515502) (lf 16845889723) (lf 16845889723)) (node (lf 14295916693) (lf 1157533967026012198) (lf 14295916693) (lf 14295916693)) (node (lf 138553767657652) (lf 10067214358) (lf 138553767657652) (lf 138553767657652)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 108864805060676) (lf 9597689991)) (node (lf 1318945) (lf 7527055294175667142684) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 9372062995410194464846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224371956933029609626) (lf 6124949611188743929864) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 129206375243915) (lf 747686058225090572) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925349) (lf 8560036924712169029644) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 6346391609265000529936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058197) (lf 7527055302971760164908) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092566125297806) (lf 1157509776696098838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090799) (lf 8560235084195285319694) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673631771) (lf 8855148807692109463576) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 8043618185729653817398) (lf 12685107357) (lf 12685107357)) (node (lf 14564384967) (lf 17248600134) (lf 14564384967) (lf 14564384967)) (node (lf 139653413519542) (lf 130852219371546) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 21991843299337) (lf 3375389) (lf 130855440597066) (lf 21991843299337)) (node (lf 125905692598437) (lf 8043618171436002656284) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 9372081028500401651824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14832803997) (lf 82472499068936) (lf 14832803997) (lf 14832803997))) (node (node (lf 43433863553039) (lf 3473789) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585063) (lf 8043744273325080887326) (lf 61027123585063) (lf 61027123585063)) (node (lf 59929625468997) (lf 141296640294924) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958119) (lf 891789699281633292) (lf 1958119) (lf 1958119))) (node (node (lf 117110136348821) (lf 9150359758868735950864) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639143) (lf 9150503889449974857772) (lf 12416639143) (lf 12416639143)) (node (lf 14027448465) (lf 747686059164614682) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762097385646) (lf 8560036929110215540756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952629915) (lf 9371765728147973521432) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 8043699252721969889338) (lf 8523341855) (lf 8523341855)) (node (lf 5973385289) (lf 17249026170) (lf 5973385289) (lf 5973385289)) (node (lf 8389615707) (lf 11006738468) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 110512261111941) (lf 3473717) (lf 9224281871739832057924) (lf 110512261111941)) (node (lf 127004935774343) (lf 9150566931048665137180) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485861384) (lf 725164211529007112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587355) (lf 127552476479496) (lf 17114587355) (lf 17114587355))) (node (node (lf 113811198828687) (lf 1144021519950659638) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703087) (lf 8855220874082240544808) (lf 7583703087) (lf 7583703087)) (node (lf 990904631520952460) (lf 891801246435426318) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835899593) (lf 7305649321597894688782) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87421443301511) (lf 7896107262643771342864) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7600878309163263246382) (lf 12416639157) (lf 12416639157)) (node (lf 119861130453186) (lf 11006148641) (lf 119861130453186) (lf 119861130453186)) (node (lf 1153054011328954544) (lf 90170020102166) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 103914386186381) (lf 9372062965723380514840) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 9372080998813587701818) (lf 1564857) (lf 1564857)) (node (lf 51133398278171) (lf 1044943976006484038) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663447738) (lf 9224281854147646013476) (lf 1144052860663447738) (lf 1144052860663447738))))) (node (node (node (node (lf 106661890015364) (lf 17114718399) (lf 7453376409769309945894) (lf 106661890015364)) (node (lf 86441664369572614550798358) (lf 8043537106642709839900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 9150566957436944203852) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003676356819) (lf 1157562557281550418) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402121) (lf 7600842271570151194654) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 1125988426656464904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1826977) (lf 639588120148426764) (lf 1826977) (lf 1826977))) (node (node (lf 97316511015053) (lf 6198808649475800924176) (lf 97316511015053) (lf 97316511015053)) (node (lf 12483739828) (lf 8855364989270316662824) (lf 12483739828) (lf 12483739828)) (node (lf 131405532717255) (lf 882794047583322132) (lf 131405532717255) (lf 131405532717255)) (node (lf 68177238007884) (lf 137448483930126) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 84628054252200188107210760) (lf 7379400274593406222360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9298140893534214635566) (lf 4094124085) (lf 4094124085)) (node (lf 14832804037) (lf 1157540564095877158) (lf 14832804037) (lf 14832804037)) (node (lf 17114800311) (lf 90170288537626) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 13154222148) (lf 10134610055)) (node (lf 270353) (lf 9371729701549977747484) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 9298276022413756923988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241869853) (lf 78074452492296) (lf 6241869853) (lf 6241869853))) (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (node (lf 59927477723149) (lf 8855274911780210950174) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043708269824413548682) (lf 17248124940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315))) (node (node (lf 28589181566997) (lf 8043492064049366286352) (lf 28589181566997) (lf 28589181566997)) (node (lf 1482901) (lf 9371765739143089799212) (lf 1482901) (lf 1482901)) (node (lf 5436465225) (lf 10805755926) (lf 5436465225) (lf 5436465225)) (node (lf 132507191861423) (lf 1071934784022609934) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 31887850700827) (lf 7379454317788934766616) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091061) (lf 9371864823832450269238) (lf 16980091061) (lf 16980091061)) (node (lf 14967038163) (lf 14093533217) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756377656) (lf 91270471270436) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 324281165013975049) (lf 3490077) (lf 130855977467986) (lf 324281165013975049)) (node (lf 810742502202318980) (lf 9371783744745506291740) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466157489704943750) (lf 2105377) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376087639) (lf 90169080578056) (lf 6376087639) (lf 6376087639))) (node (node (lf 42884040736783) (lf 3383707) (lf 42884040736783) (lf 42884040736783)) (node (lf 131403519221927) (lf 9371927861033094037534) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 1157562552583929868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892519) (lf 8781596011980690964492) (lf 1892519) (lf 1892519))) (node (node (lf 954862087519273109) (lf 7527055287578597376016) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12282290327) (lf 9371873825534146887724) (lf 12282290327) (lf 12282290327)) (node (lf 16174948553) (lf 17248239642) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 115458653700116) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944730714125) (lf 7896107267041817853976) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 5973286937) (lf 1044942876494856260) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 7453367401470543560740) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 7748542346939895201862) (lf 110512261243017)) (node (lf 1035923583082487942) (lf 9372062967922403770396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 110514274869385) (lf 9127075848) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038111) (lf 7453367386077380771848) (lf 14967038111) (lf 14967038111))) (node (node (lf 7600842271574581174410) (lf 1135039060579942512) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556295) (lf 945844441963970574) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789159081) (lf 8781388847497343172622) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118207768879239) (lf 8855355968876922372112) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 9371783754641110941742) (lf 12416622745) (lf 12416622745)) (node (lf 48933972254741) (lf 891802896977936420) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980582581) (lf 9224110709665224228886) (lf 16980582581) (lf 16980582581))) (node (node (lf 6936696433977169445004) (lf 6420178592157042720796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548473) (lf 9298077857433082495048) (lf 1548473) (lf 1548473)) (node (lf 52232909905947) (lf 1157555959406379078) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 1071946878650515492) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 13221568645) (lf 1056893) (lf 7748542329347709157414) (lf 13221568645)) (node (lf 122606218076311) (lf 7600833263271384809500) (lf 122606218076311) (lf 122606218076311)) (node (lf 5637767237) (lf 9372026965513663807564) (lf 5637767237) (lf 5637767237)) (node (lf 138003676356763) (lf 1126027460996972648) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 41783321034765) (lf 3359067) (lf 41783321034765) (lf 41783321034765)) (node (lf 128104447385737) (lf 7379508364282998194206) (lf 128104447385737) (lf 128104447385737)) (node (lf 5235114059) (lf 725160913262510092) (lf 5235114059) (lf 5235114059)) (node (lf 1810593) (lf 7748308127873434304524) (lf 1810593) (lf 1810593))) (node (node (lf 97316510998665) (lf 6862891436130552741904) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 8855419032465845207080) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 945844442366623764) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 882783599538503694) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 9371648634557661675544) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 9298276001523035996206) (lf 4094074925) (lf 4094074925)) (node (lf 1761367) (lf 1157555957258895398) (lf 1761367) (lf 1761367)) (node (lf 17114652887) (lf 7748380193164053757978) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 13355901063) (lf 3457297) (lf 115462009143366) (lf 13355901063)) (node (lf 1319057) (lf 7379517370382741323804) (lf 1319057) (lf 1319057)) (node (lf 5235081287) (lf 9372081014206750490710) (lf 5235081287) (lf 5235081287)) (node (lf 6241755165) (lf 8559928836122088685576) (lf 6241755165) (lf 6241755165))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580074636) (lf 7600959365160463040542) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 909815644810723340) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 9396125708) (lf 15638241445) (lf 15638241445))) (node (node (lf 46182978256917) (lf 7527028265980833103888) (lf 46182978256917) (lf 46182978256917)) (node (lf 12148056213) (lf 7527172396562072010796) (lf 12148056213) (lf 12148056213)) (node (lf 7583965261) (lf 1157536164975558678) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452495) (lf 84672327663636) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 102815008792731) (lf 7527046284777389129752) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 9371909859828724056118) (lf 4228341815) (lf 4228341815)) (node (lf 14430134423) (lf 15570575464) (lf 14430134423) (lf 14430134423)) (node (lf 2040025) (lf 7748380198661611896868) (lf 2040025) (lf 2040025)))) (node (node (node (lf 92919001325703) (lf 3490079) (lf 137454523727976) (lf 92919001325703)) (node (lf 1026919682631049348) (lf 7600977378459460927516) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259987013) (lf 17247862817) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054863) (lf 8781388844198808289288) (lf 6376054863) (lf 6376054863))) (node (node (lf 96216999387271) (lf 3506559) (lf 96216999387271) (lf 96216999387271)) (node (lf 855780697969049742) (lf 9298275992726942973982) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713566560397) (lf 1157509776159227918) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 81373390077966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 30238650343447) (lf 7379508356586416799760) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290327) (lf 9298140892434703007788) (lf 12282290327) (lf 12282290327)) (node (lf 5839167571) (lf 945844442769276954) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991730552880) (lf 137448886583316) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069837) (lf 9298077831044803428376) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 8855419042361449857082) (lf 12819226783) (lf 12819226783)) (node (lf 16711885015) (lf 1126007669787672644) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 7453376408669798318116) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 7379454317793297612932) (lf 3522881) (lf 8560235114981610897478) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 6862945487022662680606) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 1157532865501102088) (lf 128106595147913) (lf 128106595147913)) (node (lf 778329) (lf 8560181037701221892104) (lf 778329) (lf 778329))) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702697) (lf 7379535391378320605224) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330887) (lf 1071945231530573838) (lf 61029271330887) (lf 61029271330887)) (node (lf 8855486620552901755048) (lf 7305658328797149446158) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782145159) (lf 8043708236831480463376) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622809) (lf 9150485876150976970798) (lf 16711622809) (lf 16711622809)) (node (lf 119311307530437) (lf 141298250907684) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980418773) (lf 7748380190965030502422) (lf 16980418773) (lf 16980418773))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 8855401035659521736776) (lf 1515697) (lf 1515697)) (node (lf 50033349713947) (lf 1157540566511796298) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227422780) (lf 111061815083046) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 11074183301) (lf 2105597) (lf 945847188461338662) (lf 11074183301)) (node (lf 8191075032088930599054) (lf 9371720694350722990108) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111478853765) (lf 9150666037728258162766) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003407790235) (lf 137449758998636) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 8560081976655523119240) (lf 8043600158137004769310) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129206509478091) (lf 725164211797442572) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105553) (lf 738667311950757900) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850316) (lf 7895909104260166680592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622757) (lf 9372026945722454507560) (lf 12416622757) (lf 12416622757)) (node (lf 131406606491791) (lf 141297177165844) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826438094895) (lf 8560181040999756775438) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7969822190145161576596) (lf 6862900447727854010392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107757) (lf 8043618184630142189620) (lf 8389107757) (lf 8389107757)) (node (lf 12617996333166656897046) (lf 13154656324) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 139654621610198) (lf 111061009776666) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 22541666230281) (lf 3424537) (lf 137452242026566) (lf 22541666230281)) (node (lf 2953117733) (lf 7527109337371195686940) (lf 2953117733) (lf 2953117733)) (node (lf 127007486189767) (lf 9298276025712291807322) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980353243) (lf 6124985639985762959368) (lf 16980353243) (lf 16980353243))) (node (node (lf 7527046286980976582788) (lf 3375485) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103365704188044) (lf 8043708244528061857822) (lf 103365704188044) (lf 103365704188044)) (node (lf 59929625469003) (lf 945832896219463692) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040927463) (lf 7748515293456293724172) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235077) (lf 6715389541134645952528) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149973036613654) (lf 9371846803936382615596) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 7583965201) (lf 141297311383574) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017742) (lf 8781388850795878055956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120407194820747) (lf 7600842268271616311320) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228309023) (lf 9372062982216054931510) (lf 4228309023) (lf 4228309023)) (node (lf 8191327264458147414166) (lf 2105452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 108862657576996) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92918464454789) (lf 3506477) (lf 7748524331441874059332) (lf 92918464454789)) (node (lf 3624206375) (lf 8043735265026314502172) (lf 3624206375) (lf 3624206375)) (node (lf 57729259970569) (lf 725157614459142152) (lf 57729259970569) (lf 57729259970569)) (node (lf 6375989279) (lf 107761266884616) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198713999) (lf 981891931620196380) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 9371720700947792756776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989769924) (lf 10805690382) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 61579698176040) (lf 7231817309306648477710) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 29688827412503) (lf 7379535378184181071888) (lf 29688827412503) (lf 29688827412503)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 120410953392339) (lf 141297579819034) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507191877809) (lf 891794097328144404) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85837127663781805736280084) (lf 9371927857734559154200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 9150666026733141884986) (lf 516153) (lf 516153)) (node (lf 14564368537) (lf 945864778902454305) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791611) (lf 9224263839749136498724) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 10403029131) (lf 3490121) (lf 8560235117180634153034) (lf 10403029131)) (node (lf 57727112224777) (lf 9371702681051725103134) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1157536164036034568) (lf 119310502109321) (lf 119310502109321)) (node (lf 729169) (lf 8560235080896750436360) (lf 729169) (lf 729169))) (node (node (lf 44531361898505) (lf 6420151563962208682000) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 7527172394363048755240) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 725164212334313492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 8781397854696597929998) (lf 16846282987) (lf 16846282987))) (node (node (lf 963870386017198214) (lf 9298275985030361579536) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107355) (lf 8043708253324154880046) (lf 12685107355) (lf 12685107355)) (node (lf 14832804051) (lf 17248337958) (lf 14832804051) (lf 14832804051)) (node (lf 138555109966036) (lf 108861718052886) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 9298239987019668127816) (lf 2105521) (lf 2105521)) (node (lf 104576584825608357357895706) (lf 141300801044554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 130853024677926) (lf 1153060609606779068) (lf 1153060609606779068)))))) (node (node (node (node (node (lf 1138823) (lf 115457138711704186097745982) (lf 8560172046994641551398) (lf 1138823)) (node (lf 52231030431767) (lf 9371657643955939688476) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663171) (lf 8855365009061525962828) (lf 1663171) (lf 1663171)) (node (lf 121510733373595) (lf 1157552661676752978) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 909811796654784651) (lf 3359055) (lf 1071967769371443274) (lf 909811796654784651)) (node (lf 128104447402149) (lf 6715398556030482104350) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 141296371859464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827033) (lf 7305550241306580729868) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072136) (lf 9297843639466133225488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8855234388183685070992) (lf 9371846801737359360040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858267791) (lf 9932382228) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 48929945346057) (lf 6346382606463792283672) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001528610971) (lf 8855401021365870575662) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368581) (lf 909818394999078950) (lf 14564368581) (lf 14564368581)) (node (lf 1135043460841767092) (lf 130851950936086) (lf 1135043460841767092) (lf 1135043460841767092)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 111063828348996) (lf 10134560903)) (node (lf 270367) (lf 7600842270470639566876) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 9372081009808703979598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241869909) (lf 76974940848136) (lf 6241869909) (lf 6241869909))) (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 7822257243650597011486) (lf 59926672416805) (lf 59926672416805)) (node (lf 129207314800843) (lf 9395511308) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876163) (lf 747674511205515276) (lf 1876163) (lf 1876163))) (node (node (lf 46731190542357) (lf 6862900443329807499280) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548469) (lf 7600842279266732589100) (lf 1548469) (lf 1548469)) (node (lf 8781650092566125265038) (lf 738678859641421846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 945833994321805326) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50029859676187) (lf 9371657641756916432920) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 8855337975369133785142) (lf 16980091067) (lf 16980091067)) (node (lf 119311441649815) (lf 13556596769) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 137449289236506) (lf 2039929) (lf 2039929)))) (node (node (node (lf 39584029343753) (lf 3391773) (lf 137452510462026) (lf 39584029343753)) (node (lf 99517145063557) (lf 8855274910680699322396) (lf 99517145063557) (lf 99517145063557)) (node (lf 7896134315035445444742) (lf 9372081032898448162936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980353229) (lf 8559964864919107715080) (lf 16980353229) (lf 16980353229))) (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 8855419026968287068190) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1071945231396356108) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 8781541968785162420236) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283269) (lf 9371720687753653223440) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292327) (lf 9371864818334892130348) (lf 12819292327) (lf 12819292327)) (node (lf 14027432137) (lf 1157516374034399258) (lf 14027432137) (lf 14027432137)) (node (lf 9372022478413690945710) (lf 107762072190996) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983818403978) (lf 7379535382582227583000) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325111) (lf 8855355991966666555450) (lf 12819325111) (lf 12819325111)) (node (lf 8120901717) (lf 891820489163980868) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 130852890460196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 8560235113882099269700) (lf 92919001391241)) (node (lf 100617059360903) (lf 9298140883638609985564) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614661) (lf 738678858701897736) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070879) (lf 9127690248) (lf 14967070879) (lf 14967070879))) (node (node (lf 6420178585566483398790) (lf 981891933633462330) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288703017) (lf 9150368779262130241576) (lf 3288703017) (lf 3288703017)) (node (lf 990906280989720716) (lf 1157533965415399438) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 128108474212521) (lf 7453223274187839537166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985504407) (lf 8043681215233716191248) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 7600896323561772761134) (lf 12416639145) (lf 12416639145)) (node (lf 1744981) (lf 11007172644) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 7453223278585886048278) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230797) (lf 9372080980121890029592) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 8043699260418551283784) (lf 1564849) (lf 1564849)) (node (lf 51133398212635) (lf 1157552660871446598) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052860663316666) (lf 8560235096289913225252) (lf 1144052860663316666) (lf 1144052860663316666))))) (node (node (node (node (lf 9463472261) (lf 9445881521099197104318) (lf 7748524314949199642662) (lf 9463472261)) (node (lf 86441664369572614550798350) (lf 9371702679952213475356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46184589230149) (lf 9298140910026889052236) (lf 46184589230149) (lf 46184589230149)) (node (lf 122610245066907) (lf 141302814310504) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121808009) (lf 7895990176750040891422) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 1157562552315494408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1810649) (lf 81373255860236) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015049) (lf 6346382602065745772560) (lf 97316511015049) (lf 97316511015049)) (node (lf 1491124) (lf 9150512894450206359592) (lf 1491124) (lf 1491124)) (node (lf 113813078204559) (lf 1157532866306408468) (lf 113813078204559) (lf 113813078204559)) (node (lf 68177238007852) (lf 7305793436785970806798) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 84628054252200188107194376) (lf 7526974227183351070744) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 9150666020136072118318) (lf 4094124077) (lf 4094124077)) (node (lf 121510330671253) (lf 1044926383820439590) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711999703) (lf 7748371185964799000602) (lf 16711999703) (lf 16711999703)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 130855037943876) (lf 11208351879)) (node (lf 1319071) (lf 6862999529118679597084) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 8389369941) (lf 7305550239107557474312) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 9150422816960100646942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634004080183119200394) (lf 882794047046451212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128658297356482) (lf 111060070252556) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 46181367611413) (lf 6346436645261274316816) (lf 46181367611413) (lf 46181367611413)) (node (lf 103915996881045) (lf 8043618180232095678508) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965263) (lf 17248206870) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 1125977980356362254) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 49480036745243) (lf 8043537104443686584344) (lf 49480036745243) (lf 49480036745243)) (node (lf 12684992669) (lf 9371873831031705026614) (lf 12684992669) (lf 12684992669)) (node (lf 122609976631447) (lf 14094180434) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070709319761976) (lf 7231871364596804927524) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 84122371432583) (lf 3522845) (lf 137453047332946) (lf 84122371432583)) (node (lf 1026919682631073957) (lf 8043681221830785957916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 1319041) (lf 1646665) (lf 1646665)) (node (lf 6376087631) (lf 7231862342004387381256) (lf 6376087631) (lf 6376087631))) (node (node (lf 96216999387275) (lf 3408255) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 9150666011339979096094) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 725160913396727822) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 9224416948942327840780) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087250813060) (lf 7600842263873569800208) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499303) (lf 9371900847131911159852) (lf 1499303) (lf 1499303)) (node (lf 14027399313) (lf 882794047985975322) (lf 14027399313) (lf 14027399313)) (node (lf 62129722499121) (lf 127553281785876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537051025429) (lf 8043681219631762702360) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 9371873833230728282170) (lf 12819292335) (lf 12819292335)) (node (lf 8120901657) (lf 1157552660737228868) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 7748515306650433257508) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 6198790635083801870468) (lf 3440961) (lf 8560199086184591867974) (lf 6198790635083801870468)) (node (lf 1035927981128999046) (lf 9372080982320913285148) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035271) (lf 10805641224) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587343) (lf 7748515291257270468616) (lf 17114587343) (lf 17114587343))) (node (node (lf 7600842271574581174406) (lf 1144046259834699888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 8855256902879259574312) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 1044923633766301710) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 9224110705267177717774) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118209782161559) (lf 9150503874056812068880) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 7600959373956556062766) (lf 16711622837) (lf 16711622837)) (node (lf 51132995510293) (lf 1157536165915082788) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711983317) (lf 91269531746326) (lf 16711983317) (lf 16711983317))) (node (node (lf 8117414157133615939732) (lf 6641539521041959993372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548465) (lf 8855365006862502707272) (lf 1548465) (lf 1548465)) (node (lf 52232909840411) (lf 1126008769299300422) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732019293) (lf 9224443983734231646244) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 10000375941) (lf 1056889) (lf 8560199068592405823526) (lf 10000375941)) (node (lf 105014032031887) (lf 7895981168451274506268) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 9298276018015710412876) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003407855819) (lf 1157562558757945448) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 41784394776589) (lf 3375457) (lf 41784394776589) (lf 41784394776589)) (node (lf 128104984289417) (lf 8043591150937750011934) (lf 128104984289417) (lf 128104984289417)) (node (lf 6040420427) (lf 1157506477490077708) (lf 6040420427) (lf 6040420427)) (node (lf 1777873) (lf 8559964867118130970636) (lf 1777873) (lf 1777873))) (node (node (lf 114908697043081) (lf 7379400270195359711248) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 9150566937645734903848) (lf 31339638464533) (lf 31339638464533)) (node (lf 131406606491847) (lf 1044923634168954900) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574799) (lf 8781532962685419290638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007049) (lf 6198817661073102192664) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 9372062977818008420398) (lf 4094074909) (lf 4094074909)) (node (lf 48934106587159) (lf 1125991177113255974) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114652855) (lf 9224119719063502241818) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 13356032135) (lf 3490065) (lf 127556637229126) (lf 13356032135)) (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 5771952199) (lf 9150666044325327929434) (lf 5771952199) (lf 5771952199)) (node (lf 8389369885) (lf 8781289765007005958152) (lf 8389369885) (lf 8389369885))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103365905588388) (lf 8043681222930297585694) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928820162635) (lf 1157536164304470028) (lf 59928820162635) (lf 59928820162635)) (node (lf 1876165) (lf 130851279847436) (lf 1876165) (lf 1876165))) (node (node (lf 99516339658901) (lf 8043537100045640073232) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8855337969871575646252) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 1044923634303172630) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452463) (lf 6125057704176870785044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102814874558603) (lf 8043555118842196099096) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341807) (lf 9371927874227233570870) (lf 4228341807) (lf 4228341807)) (node (lf 14967038151) (lf 17248878696) (lf 14967038151) (lf 14967038151)) (node (lf 2039993) (lf 8781397866791225835556) (lf 2039993) (lf 2039993)))) (node (node (node (lf 110511187370119) (lf 3408169) (lf 15972810860) (lf 110511187370119)) (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 137449759055994) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055))) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731410598) (lf 9372080983420424912926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121509793849485) (lf 738678859104550926) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129453998121) (lf 6051207674188580175886) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47830836387863) (lf 7379517363785671557136) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 9371927868729675431980) (lf 3825655833) (lf 3825655833)) (node (lf 6107603027) (lf 1157540563290570778) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279994892218925104) (lf 7748515297854340235284) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 51129237020685) (lf 8043708241229526974488) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 14564384921) (lf 1157562556342026308) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163835) (lf 7748524313849688014884) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 7379454317793767399558) (lf 3547567) (lf 945864780647383110) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 891801246032773128) (lf 128107132035269) (lf 128107132035269)) (node (lf 778321) (lf 7748542312855034740744) (lf 778321) (lf 778321))) (node (node (lf 26939175854093) (lf 5829855753602429288464) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 61028197523471) (lf 1157555955648282638) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150634525732254580904) (lf 7453232281387094294542) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 819742003801809030) (lf 8855364976076177129488) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1531963) (lf 8855355985369596788782) (lf 1531963) (lf 1531963)) (node (lf 14564368595) (lf 1157555957124677668) (lf 14564368595) (lf 14564368595)) (node (lf 16980418741) (lf 747680008763654166) (lf 16980418741) (lf 16980418741))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 9371909869724328706120) (lf 1515681) (lf 1515681)) (node (lf 67626072694811) (lf 1044946175029739594) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025498287898684) (lf 115459861659686) (lf 14020102025498287898684) (lf 14020102025498287898684))))) (node (node (node (node (lf 13221666949) (lf 2105593) (lf 9224317884044176670758) (lf 13221666949)) (node (lf 8191210140627843104918) (lf 6715398554930970476572) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 9298239990318203011150) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224371956933029675210) (lf 141304022384748) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 8560118005452542083208) (lf 9371765731446508404766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813212455051) (lf 1157509776025010188) (lf 113813212455051) (lf 113813212455051)) (node (lf 1712289) (lf 91268860657676) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850312) (lf 8043483056850111528976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622741) (lf 9298275998224501112872) (lf 12416622741) (lf 12416622741)) (node (lf 8781650092566125297862) (lf 1071945231933227028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 61580100878382) (lf 891790798793261070) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7969822190145161576584) (lf 7379409281792660979736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 8043744285419708792884) (lf 8389107741) (lf 8389107741)) (node (lf 12617996333166656798742) (lf 17248583748) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139654621610166) (lf 115459056353306) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 40133852274697) (lf 3473689) (lf 115462277578826) (lf 40133852274697)) (node (lf 3489988645) (lf 7600896313666168111132) (lf 3489988645) (lf 3489988645)) (node (lf 113812943986823) (lf 9372081016405773746266) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832853149) (lf 81372987424776) (lf 14832853149) (lf 14832853149))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 846773498580074636) (lf 8855364983772758523934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710733) (lf 1157540562351046668) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908967) (lf 882782500026875916) (lf 1908967) (lf 1908967))) (node (node (lf 117110136316053) (lf 7527046280379342618640) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639143) (lf 7600977387255553949740) (lf 12416639143) (lf 12416639143)) (node (lf 14027448525) (lf 1071945232067444758) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017710) (lf 91269397528596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120409073901723) (lf 8043564126041450856472) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 9372080996614564446262) (lf 8523341879) (lf 8523341879)) (node (lf 5973401673) (lf 15973228654) (lf 5973401673) (lf 5973401673)) (node (lf 8523849851) (lf 111061680865316) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110510650499205) (lf 3506479) (lf 8781541999571487998020) (lf 110510650499205)) (node (lf 3624255527) (lf 9371900838335818137628) (lf 3624255527) (lf 3624255527)) (node (lf 57729796874249) (lf 1157503178686709768) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523603999) (lf 108860778528776) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911367) (lf 878304192522305566) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 7379481348182792060968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 17248141326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 65977744687144) (lf 6125057700878335901710) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 47281013456919) (lf 8043618164838932889616) (lf 47281013456919) (lf 47281013456919)) (node (lf 3825541145) (lf 9372080991117006307372) (lf 3825541145) (lf 3825541145)) (node (lf 981902380739748034) (lf 1157555956453589018) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153054011731804368) (lf 7748542319452104507412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663781805736280076) (lf 9150666008041444212760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 9298239979323086733370) (lf 516145) (lf 516145)) (node (lf 14564270233) (lf 945864784204152902) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 7748542328248197529636) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13624254603) (lf 3539273) (lf 945866979670638666) (lf 13624254603)) (node (lf 89462576903014139050622984) (lf 6862963501421172195358) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595131529) (lf 945844441561317384) (lf 128106595131529) (lf 128106595131529)) (node (lf 1056857) (lf 8781695088973470040072) (lf 1056857) (lf 1056857))) (node (node (lf 44531361882121) (lf 7379382255796850196496) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 1157509776561881108) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 107761669537806) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419851398) (lf 9372062961325334003728) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16845873339) (lf 8855364992568851546158) (lf 16845873339) (lf 16845873339)) (node (lf 121510330785941) (lf 882796797234806822) (lf 121510330785941) (lf 121510330785941)) (node (lf 138555109966004) (lf 111060741341206) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 9372026963314640552008) (lf 2105505) (lf 2105505)) (node (lf 121510733439179) (lf 1071967772794011722) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 137450094542886) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p36315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c1ff83f90342446c2438c87027a00d43838705001a2cb45d680a109cd473640d8821177620745df8417175a1c14643847f1c1d472e0d1881b103e2ef44108bbb103a2efc408869d0d260ffc1f9812303de28e43d891c3039a22cc3838705104a2cb45d6883309ce02ac4ad91c985e2471e29e8108a38b28e405881f2a3870e7c31b87b10fee22c48e0c8c1117d46fe34e83ff07fa02ac09051bd8b8e18bc3d891bb8ae2227c45851b9862a1dfa11dc23b1ae546de3a980bf0e2a0b6a8dac863116a230a421c82b108546ce40f86a92363206c3cf51af8d4a207c40e91ad866a1dfa8d5c5910ef946a65d7865d153d1d1620b877c8e871d143548742a34f1a641ff83f9033a009c0d051a587120c4a8d1c6b921953036410881f181a1c1461b51a1810207228cfc6c50e7946761c481c0a3371b1c22651998d3a1a6400d800f091d465e0c1804aa32b207440d87e30c36425a8c9c3fd07d600dc01882d4a17f102485f51918b6611328c7c0810019463617d82430531462e40b85c10c9a1a0a226c405089945ee2a3917a9947328c150515d8d16206c8ae518987d61a2c1105187836e00328c2c683100a232c44b5177846218fc8bb5183a2962022651c2fb19460a7a8c0c231074a0f1c200517f8d76094a8bec0c50186266a8bdc417090d45e61e49152a2ef198c3505161880615043318d0322c21a8424d85d908591d96410854d0ec945d61318298996332bc6588400a2e71a2c3468400a2e320843b24d038c7218ec2164d019a06340420049a1934203044de516f90da0f8a8b6c74b0e3d45ae1598254a2c315048b086a0956b126c2714a8b956a03140618a8a956b2ad40608b6ea2d30a6415186c304e1459e201842aa297452c1f1516584860a8a8b1c32b054545862348520a2bf101421f800ca2bb148429386ff0e7d456e03e80b2a2b320ac45151578f5e455641288b2a2a7098c16a51518d6210b28a7c6ff0d5d45361188649016207c244fc8c111112216414889f0d0521763438520855f18cc38582af099a21744508884a29721ac465c8cd1195452615080370919451e41188b10f594516359842aa2871b3413751418d9e1aba89fc591029544f636686ae868f0e141a3831299471ae412a4ca199463284200513b85f60ea489cc243056944de1d18310a26b08cc88d8699080144ce45a8862a2630ea417d8400833308cc0cc512f89de10d24cbc22f0466265a896cd7b1afa100288ac6fd222944ae20485810ac544a6195830ca24f0cb418851258bba446a891c4b50929448619481489a1734246858400a23f0cac187511d8466177c0cf511b8466067a88cc22f0796086a88bc6fd0b31445636386aea2270e7c88445998d8a1aba2cbc5990b2e1a0a888c5850ac5443e40586c50f49440e2049102a21b1bf43574445880a1112404c8130cb62022885c8131011442640a863707c6078443691079182211a882c8190eaa0f8c45488ab10e11c3e40a88190e1d440e2c18562a203100c2358444a1ff1ae4357488f919a223a87ec8cd110d43ee1bb8312a1f30cd412a50f7858e337a87ac3fd07d61bfc16b50f38d3a1a4c013800d002a43c600784e695f70ff41f9802100360afa57cc821103e2bec57a86d315f1425e12b8821103a206c1fe83eb212e1bf43f185e321e21cf439f84e905aa145424c8daaa1e31b1484b50d980f64362618c821103e30c20d9c1f7036543be34e868b0c2e1484876c5b3006a05fa875c821103e1bc4874c44f0869431600a800ca15300740064bb99042207c36b86d9177130c636b86d91861425e40e881b21521f8c86290971b821a4c34586210d621ae41f983fd056e095c1f582d71b7a36dc1fc83fd04ae0a6c3a5909b1042207440d8ae516362c7456d871d0e162c3424d8b08a12f425c349868b218a188420390a90d5d439e35b86aea12f431484b8db0a1cb101c00d84d50859425e854881d10361f9435185e3103e1df42b39096a1c70a9412050e1839a06c286fc02700194376163825ea18b42a430b90c4a1b7115421a50d98036003286bc1cd0269435600e8150a1a71a8c410881f0d3a1a6436084870df543462c0877ca19f207c40e85850ef9431e085802500f603aa862d0c70bc64312864c07b2191432e40f881d06561dfa862c6a31b5643146de50c788121abc86386b121961ae484d50cd9ade09e46fc50cb88121ae41fc83fd04ae0a6c1f982b707d60b5c410881d10361a74349868b1b7a35a46db874b163a2c6c56d8ae50e160aac163871d161232b466f8b0d09ba006c03d851f219300c400650c788121abc70085e31c36125c25c86b71ba542a640e881b0e0242a43f38dab0d261a2c31085e30d52431c70d849909da43046f450c79b561a4c34586210bc61a94862c81f103a1df42c08d9f218712e424b50c1903e206c2d8879ca17f160421650bd882e137285dc79f066e097a854c6a9103e206c854879ea17300b400650b7855612fc85ac1cd013142ce00786ad216301ec857c025001942b625c8414a157207c40e877ea1531a94853c81d103e4296184877ea1470d442de50a18b66159284fc7090e1630e284ec4ed0871426e6db82791ad142662768498a12f425c2ca855aa12f207c40e881b0f421e7418486a30efd42561a790938d9a1e7a848c53905de1b5c3aa508f8d3a1a64846c43b0909) (ReplayFast.packedGroup 6 0x2efc40f8bbd01b22eac3698e0f0e0a2eb43838b2d040e172c472869907fe0fe42c88883011202ac05880a112b628e427883630ea1220e40d88211776207c5de80d917561b4c40e8bbf1c1e1c1c596875387fa0fcc15d4751938a47740d04207903620845dd881f177a03645d586d3103a2efc47282070ea22bec59687870e0e383a3a8c6b70855081e40d8bb10f0e1a4c34e881b103a2efc4108bbb01b22eac1038bad09ce022426e807f103e2ef436988e507fa0fe47078707165a02ac05780b112b628e43a8836106c60d7457989c51736090c15180550019081e382840d1ba1036640f881d0d3a1a64103803b01b213348eb848e899b207c40e84cb8d6e1df206cc69d040e00ec34c80d9091a1b445d7840b103620845dd84cb175a14d440e8bbf0e0a18cc40890d30112133444088831046209c45288c50eae0f843fb40d9975e1074205881b10422eec40e8bbf09962eb43828c550a6a18cc103803b103e2ef440883fd07f20fac2358bb51c1e1b5457982a10d9e09c48698089153e13343a98881104620c444c88a50d0603644ad82f1236e041206cc81b0d3a0ffc1fe811f01ba03648d450d39036132c5d6820700761a741ff83fd21a52ebe40d84cb175a081c01d869d07fe0ff45d790d38242472c4ad4baf975e081c01d86990d3a121c54f90d2975f081c01d86990d3a121c5da881b10422eec40e8bbf09962eb4382869307fe0fe468e81a10b2627140c18d3d0b6605f254fcbb5103620845dd881d177e132c5d68705040e00ec34e83ff07fa01f403d91891aba047c6798a9f12b607dc0618d3d175e10ec0bf50d3840e00ec34c869d090e47145dac81b10422eec40e8bbf09962eb4382820700761a2c1ff83fd07f20fcc1f58031006a110411191351a7a2ed454f81571389132e103803b1042207c34e8699099646fc20b848f21a6473635886f2a37f206c4108bbb103e2ef42658af30daa0d84103803b103a2efc47288110d3a1a6434983ff07f22ec42e3862f0f6222c44118889239a1c1c59691bf12b600f44e281a12236048c2b9840b09ba139c243807f015e00d400651cd9036207c5de88211776132c57986d51c1e1e1e35891ce8997081c01d881b11ca207c40e869d0d321a4c1ff83fd07f20fcc26591cd0da2123c24682a30542105c20c841b006e2ec43c383351a3a06844e281271472471c0f951cd8996383c37391cd239f207c40e877ca39b132c25a844f0ace105c2078dd0a38b206c472908f802e0032265c2070076206c4108bbb103a2efc34e86990d261c1c8ed8b2d237e256c26584dd09ce123c243807f011202bc05886d1147213c43a9c81b103e2ef447285c1176a110400644f1903a206c5df839f0c6e20845dd853d05e208b440f8bbd10220ffc2784751903a206c5df839f0c6e20845dd853d05e208b440f8bbd10220ffc2e384f18f6222c44598823104a211c419889b03be041434181a303fe02fc8c48a9e8997206c4108bbb103a2efc3838b2d23b6081c01d881f177a204434c869307fe0fe41f9840b082e2ec42e3862f09961b443d888b1104622242b981230342271409391c48997207440d8bbf082e207c20c88211776081c01d8707165a0ff41fc91cd0545081e40d881f177a20845dd881d177e1a7434c83fd07f21d4436886d515e6081c643848f05461c1c38286bb165a2eb412184170f0d081e40d88211776207c5de87510daa2bcc368881d177e20448e8806d00d627144ad822b0b9e14f41038bad0c661c148e58089021220c441a88371046209c4148881113a22b426684cb0d061d4c20584f1175e423c3d051cb903620845dd881d177e1c141fe83f3198a023c15d8b2c840f206c4108bbb103e2ef43a886d515e601ac4ad806d138a019402c91d323a2239434e869307fe0fcc10384e709c6105c20c91cb239e2cb40458a3923bf07c48eac0850019473e40d88211776207c5de86d515e620741fe83f3057e47361218786a397207440d8bbf103e20845dd83fd07e63314383878722722cb2103c81b10422eec29e881f177a173c11588e5011204244188833106a208c4128827108e20f4438889d031a081c51c91c7813e0032103c153103a206c5df88110d160ffc1f58637073e1a0c0ef83e3040e068c10f8a9e8ea3206c40f8bbd10422eec40e8bbf11ca1a7434c869307fe0fe43a887070e0a2cb45d691db23aa473426e84e700fe022405580b112b628e411682f10c6e0e7c8e388311046211c0ef81e10246472c2e789c5239e4776879819ca3b7206c4108bbb103a2efc3828bad0e0e2cb440f8bbd11ca1a641ff83fd07f20fcc1b0836306ba474c57989c51736090c8c681a1223604ec15f803323b3028400651d5903e20748ea8c8523af1ac43be51d59036207c5de8bb10b8e20745df88110f6222dc413885911662094419882117761d443828bad0e0e2cb434e869307fa0fcc8e891c709ce0afc20c823705061e1c1218af2a38f0224055895b045a471a3a8c81b103e2ef464391d31c1e11d46f4844f0ea2170421b51d386c20d8c579806d13891d466438e0f08ea11fc40d8821177647443a888a7104a22cc40f8bbd10221ec23a8c81b10422eec408869d0d261a2c3ab87510a6a14bc29e8715175a2ebc4ad84e70216149a8e8c2ef05e22bcc035895aa39f206c4108bbb103a2efc472869d0d32)) (q (ReplayFast.packedGroup 6 0xb8c1768b93163a0b5414282b68413208440d881d188a18dc29d88110b9608a444c86830cb230cc4368831073e1a641fc8109020a00ec01f820913c20f8c88d835902de036290ec69d0d26335403f84dc99ab208440d869d0d260ffc1fe83f309be128c0418085093e30ec08e81f1231230844bd8a6b15a6030c0d38cd4a4371a743498847235a022427352198b3630ca90bc3630f5a063c90ac8b92427228442052119b3e369422a8db6a417020c90551f98dae47e2907c82110361b24169873ea41b379c6fc84ed1c25482e017800ca3fb0d543cf51ad873e0782462d1ad118a372422d8dce93cb208440d91fd0da627928fec821103647f45ff516587fa0fe48b251b78daa46da904d201112d481e34e83ff07fa035c08e51df8d260ffc1f991df02954816413883482cb1a6434583ff07f20fac0b2911b004a088a901c851041d48064668850a3ef007c2165151803e45428dac32d0f0135d640f881b23ed0e561ca8aeb865a2b761a7830e872b048c879881f103a206c40883fd07f2468c19691e90df61ac45fb829b1c1e364c6ba827916422c8c5758add0c660e541ae87f7236a0c628ffc07d231147de2dd879ca3e71ac48f451e7832205f28d6c8c508ba479a664c6990d3a121c410881f103a1ac437c91ad23b52fde410881d10362fdc6648c44a3d3207c40e832d0efd478e2b38412a35f04844bd4b078df62d7a4f2c6d91639271659186d323c525fe879881b0d3a1a641fe83f923ae25fc4e291f323ee123c8fd89e5006e0a848f287051c1e37446438d9304f6117458349e58012475c4e291f712fe47ec8f990f307fa0fe44f282a3054209948d790fe93cb1a7434c848f103647944f2870523d2383c8fec6d5160d47ee40f881d027204dc3c051f9808232128fbc78712fd47ce40e881b0d3a1a641ff83fd07f247cc0188035023e446c4c089e70f0e47d640e881b103e311c4108c450d3a1a642478c050da600fc64251f3903a206c40f8c471042311434e8699090e1e1c8f48c04938b00ac01389c523bb1a8c40f881d10361a64345832d0f021614651c5bd0f3927164bf881f103a1dfc0a2877c92ff475c8798821103e207440d897f188a311c5378535045218d4651802b004e00944e28b2306c21b548ee8453903a206c34583eb07fe088c56b881f188e204434e8699090a33c46e78de71a723014102845323e31a0c3d89155113547764e28ca31042000440f86f900ae0cb40a44cc98e122d7a4e2cca323da00940158029103a206c4bf8a6f10423114003800121e6207c34e868b07fa0fe41f5829b138a016435886f123ba260435e808d05ba149c66491ef97321c6c61351ed80020cd435c814900aa094a651c97f23ae207c40e8ca3066a478635c877e9947001c00090f3238602d465151c3903a206c40f8c471042311434e869907fe0ff44e2811f164600c406a80d70daa121c5cc8743184e1be438d8e129947207440d8821188a1a741ff83fd07e6048415f898116be023c3848cc492ff00044bf832d02a125fe8eb800121e6207c40d86990d161614196814912fe00ac01385bd21561a8c3ce4bf79042206c8f0497fa3d6000440f881d0d3a0ffc1fe83f907e60fac89a8035005a05b40b5811f01b2472c34c869d090e207c40d83f919462fdc6018b2112fe01044624bf78d321a74243882110360d645fb88c523d22c74020897a97ef208440d881117fe2c1c5298bf70e0a1b542e091c2a3d70ff41fc83f307d600a40199134a3d31b4c4628dcf23cf115c6f349e59042207c34c869d090e1be440d8c0313ca2c8402188c4a3cb208440f86f91036310c4f08b1d17fe1b648f1c04319094786382870b16b547764e280b50f0f1ac440f881d0f0e05143bf51db9042207c34e869907fa0fe414c84870d861bc28ebc5910999271634e83ff07fa0fe402889c50531474e1cc831923a31ec443088c11161472e358877ea38b11fc21451bf9042207c361828d0de530562ae81c8905720ac41c4b4787fa468c40d881d1832208460a83f3057e2d1a8dbc03d190943ce8d186fb21e546a6007800ca29307dc6784bb1976220ca879c81b103a30644108c15168f2d1c869c7071b79315635f86f2977b1ae41294bbb805a047a5dbc69d07fe0ff405e80bb00f6047a5dac3e310de2ec64128baf91661eb25d6c69d0d320ff41fc805922912eae01b82a097371a741ff83fd00d60482596c6b51042207c36182870de52bce2e087b0953f468c15a4a39908e230441d48a9904e22a24e2c02f023d23961fe83f311ca09244adc00f057d23961fe83f3001a1bec121807301360aea37dc3fd07e60ada37cc6fb0d461be2462cc7918ea115464248838f62119445b887b915621ea11dc021040f005415141b987fa0fe414d82a1002642ba06cc207103620845dd881f177a03645d586d30b9614e440e8bbf11ca204434c869307fe0fe41f9823b0d621dfc4418b2d05d61c1c1ce8757114a229c4118825117e22cc3fb87b10c6e18ac319836314722edc5d689c5028a07bc0d0819d037243ca441c23b0d62207c40e882101b21dfc37d83fd07e61d4612182b689e3469c006423b903620845dd881f177a03645d586d30b9620745df869d0d26383c3838705165a2eb43a884e7011202ac058895b147213c41b0835d15e62e6c121823a8ea3206c4108bbb103a) (q (ReplayFast.packedGroup 6 0x209e8ab88328673206c410820913c225ec1f088570d321a742438bad0dc60ff41f5833909ea454c8ae44f587c2206c410897b103e310c10489e10b9e08ac044881d188a2044610915117261d0c06282e319ee339c08284f509da20d4675882709aa227487986330d0545461fe83eb22a5215e00380011042206c40f868b07fe0ff41fc83eb006a00c401b822305420a6456986c10d6a215c3788c3322be055c61080c319a50f8640d882112f6001c000820913c208ac0448b1d007a0bb41f091e5176220944198109020614c405f8c2122be0ce25d8c03d1036207c4108c4306c6173c11588110d3a1a6441e88b3031a054c4bf867b091925fe00380011042206c34583ff07d6457c0188c2118be088c0618ad287c3206c410897b163a0bb410489e1007a000440f8c4306c6173c115808910220094015807907c21e1e5d8810887c3206c410881f0d3a1a6434585370a6243cc61085210a4e135424286bd239905d640d882112f6029c0038001103e310c10489e106c6173c11588110d3a1a64345817507c214dc298853b21e630845ff915f0f0e2c7401e818f18c6210401288290a4222e426a867b09091e1e000800722be207440f869900b22eb48bd86e70ef905d6053881b104208244f083fd07d60b8c17682e917262c745ad826302ea318c01282d48cf71b443d743e1903620844bd80a7103e310c10489e106c6173c04483fd07f2474c01d803d163a0f848d1829882eb00ec1fc83fd1036208401e8b1d07c20a6411b803f17fe2eb4368881f18860d8c2e7881102ea46345d091d106350f86410881b0d160ffc1f5802f0066098c6688223172603045694175903a206c4108c450d260ffc1fc83f3073e0e641c98a6b17422f840f7918d036a00bc1318ad319a203045c940a79036207c4108c43041227841b185cf0112207462288ef07f20fcc091817507c20e7c1cc839d14d62e845ad81e3028a453405390f312f614dc8e9803b007e00f45ff8b1d175a463412191510dce00dc8ed41758246206c40f8821188608244f083630b9e022440e8c4510220ffc0ba867b0c6e18cc53590f303c602c40548b5b12f60ba43c3918915a625fc3d886d123a600fc01e8bff175a2c728e9c22b031e04248dec83d116a20ca4bfc22b116622e44128829106621bc420810507c6080c0c547878062009401787871a4905d640d881f1042310c10489e106c6173c408817512fe00c4012802f1a4a1b443d881231036207c4108c43041227841b185cf0456022440e8c4510221a6434583ff07d622c445c88231052211c42091ad031629ac0f1821f15a6055c61985bd0aa646f48e98c2b028a2e82692c69d0d320ff41fc82a1091a47924bfc1751036208410489e10d321a2c1ff83eb04462b4c4bf8d2502ae30cc42b85bd219f1a743498395219e444e35b84dc9a4b048c40d881f1042310c10489e106c6173c1158089103a311440886930d1634d40c5883b1046211c45f91ad0fea29ac3de81e30c4a34942fc8c3a92ff206c410868b02ea0fac1ff822315a6048c40f8c43041227841b185cf04562074622881112fe13548898c3302ae334c0c5883b107a208c412921b10de29ac0f180b1015234945ad897b03fa0ba41f151139036208434583eb07fe088c5698123103e310c10489e106c6173c408869910ae16f42a985850f5a46ec61548579042206c34e83ff07fa110c01584411842047c5ff897b007e030c62f41758246206c40f8821188608244f083630b9e08ac044881d188a204434e86990d160ffc1fe83f902a600cc013802d006a062c08f883b107a25ec4118825108e2204437889b235a29ac0f1918915a60ce434186530cba196461d8c2118661484293849b02ea124487980d909920ef420583e3090e0b8c5ff91e51726231414c87390d6a1bc219cc81b10421a741fe83ff023e25ec34c868b0a6214ec29b8c2117fe43cc29084d5090d082640d881f04120ce40b5816d0f410ce6629820902a60224410881b11de1a4c34583ff07fa0fe41f983eb001a01ec03e807f10ae46245358ad3067203640b78c330cb2444c0d38c3b0c4a425c1a6912ca227207440d8821188a0e7c31b822910220fcc1f581df108a2134416882910a2231c10687f507721ef41c58be08673207440d8821188a0e7c31b822910221a4c34583bd0672077c422884d105a20a442888c7041a1fd432987bd0c4a30ea19cc3bd1036207c4108c4306b22074622839f0c6e2044349868b034e30ec31287bd212e1fd419c88bd10cf23344334c538d320ffc1fc8017001e0682104c3fd07f20fcc1f582092269215e34983ff07e601f404f839503dd082600780891042206c40e8c4511de207c621869907fe0fe40ce81230412003402a805702ca013c0128b1d0df22794569897b06c2314c69c8cf105da080c0fb91131ab6078c535427f8c461ef43fa420987fe0fe434c819d0246206c410868b07d601ec1118ad3041247ec5354209844e01ec01d8089103a206c4108c45103e310c40883fd07d618dc1cf91ad108e208c42b886d243e2d6c1048b1d06c20b9c1f183c1077a0ee45c980d917c20b5412b830904fe08e45d042099036207c4108c4300da019c5ff897b05d2082290fc81d103620846228637044e02248d68847104620c403d803b07fa0fcc1f5809b014225ec87985370212) (ReplayFast.packedGroup 6 0x940178121226a0a644bd89e1163a2ec48f244f9903a206c4108c450c6e08a4053881f1886204434e83ff07fa04744bd85310d0613e42e085cb086d132e40d8821014e2074622869d0d2609fe273839f0c6e2044349868b0d6e339c13f40f7814e32b407b881b1042029c1f983fd23460afc5ad82ab1ad103de40d882101ee208c45f881d188a0e7c31b88110fed0d7635d842a86b31a7434983fd07e6021415d82af89c62fdc879420b8b6a0d443d041bd86ba0c6a0b7c03d163905a640d88210d3a0ff41ff80a7024225ec34c83f90342318c01f89e081f7206c410869d07fa0ffc053812112f62224423881d188a18dc114881f18861a4c2e380f9235a15cc046840b09ce2d1a07cc82110361a641ff83f90246049c0d089e081ef207440d8821188a0e7c11480a7103e310c408869d0d320ffc1fe883b116203dc5d080f913c2173c1b1818d031600ec0938121185625ec01e803f163a2ffc07d823704862d6c04581690cf6123a0b4c2e90816105c8798537055d03ee40883fd07f219ec15140f99036208407b8ba1116223bc40f8c43103a1a641ff83fd07f20fcc1f580f9033a44d4008813f18560e542e380fb06c22c7402a800d0996487207dc81b103e20848af8c4281f322c4053881b103e208462188110d3a0ffc1fe80fb1866170407c897b0242455c0338b1d01fb0d843d740f99036207c4108c4301f630cc2e080f717422264429881d188a18dc11480a7102233540b783dd06c20d6458e80d902d2059c0c88ad30cb21a0c10880fd01f2316a0b7c81b104203ec61988b11036207c4108c430b82457a0b4c3ff07f21a640d0803b234e206c40f88211886170444c8831103a311431b822911de2044036806117fe14ec341918b020e196461d80bf15a646240de800c81f7206c41080f7174222c4436881d188a0e7c11480a7103e310c408869d07fe0ff40b4816f15a603641ac83bd07c603ec0c8813f024230ac4bd85c705da0ba43d88b1d16b61b448b240fb9036208407b8ba110a608a4053881f18861a7434c83ff07fa0fe40d080fb19aa25ec033811d22ae1be405f8d19198607341054cd5814e208440d82ed05d22c7489d8b5a81f7208440d806900da25ec1768b1c81ef21b4429883b103a206c4108c45073e08a4053881f1886204434e83ff07fa0d748a989e122ea19d42e085c70b9630cc6158bff19aa05a40b78ad301b20ef41f18211017e04744bd80f701f533560538821103623bc34c83ff07fa0fe41f983eb033a44d409e83950b22015c66a800ca3631a641ff83f90342446c09e816d001903de410881b0d320fe41ef82ed01ee2c74108806d15a605a488d40fb9036208440f8c4322ea172c5ff85c1186619d441d915313c20d744368853103a31141cf8229014e204464d816902de2b4c06c83bd07c6084417680fb163a01b462d51759036208440f8c4306ba22c48afc8110f59455e033806913c9454e1ae82290b9e04940c540a7814e434640f881b2129216645588589a6b207440d8821188a18dc3178a6b028a30aa699c81f2361339e40f881d21a121be03e800c907b22d441e48278d3a0ffc1fe80dd023d0f8643783e284130ffc03d91fe814f029c410881b11de0824006882110360ffc1fe83eb00f601f41f082d523122e4c56980c112f6027404d84f5a1e62fdc6de42099042082440f869d0d320ff41fc8019001e006c14c91e52332121c36091cc87c3207440d8821188a1a4c34583f307d601ec03e807f19b2425c1c5862519f62f843e48c3a86731acc37842658d6a1aba06fcd351a7a1a743498d3309ba12e487940d384e6096a053c0df04ca00b4697881b1042037c10489e104ca034c56980d71842197406a8b93078200c4012802f1a4a1b4405f80a7103e310c1b185cf0456022440e8c4510221a4c1ff83f302aa03643d788af116220b44118851108e083c0d181ef14d618dc0d291ad17c204941848ba084cb206c40f882118861a741ff83fd023e014c02889e50df236da06fc81b1042207c1fe83eb12f60f8406f803b004a00a402c8bff0a760994368833917260b7435e86b10de10ce640d8821103e310c10489e106c6173c115808910220b8c413810884cb206c410897b01be1a2c01283eb07fe009c1118ad300520ff416a8b930182099466c90f70d8a33da132c8211036037c01483fd07d600944bd83e100b22ffc29d82d500561a748ae84f5242105d6410881b0d3a45743a140df87c2206c410897b0412278434e83fd07f2215c06f8bff007e14ec0ba833919ce0a84462826304ca457427a4ce79042207c40d83fd07f21af437886a50d6a45d439f433998be31e4410881b0d3a1a2c2938c8b09ee30820bac0071042206c477881f07fa0fe401781b905321ad4081c6bf0de1037e1f08175103620844bd80a7103e310c10489e106c6173c11588110d260ffc1fc83f3175a1b4419c80bf005e040c610853122a62e4c06f8ad30cba339c1ef82e916b646345d081250f6229ac45781ef105a068c9014ce79036208410489e10456022467351539036208410489e1045602241718ce799ce0412081c339017e0f845d686d11036208410489e112f605d440f8c4306c6173c1158089102203840718ad317260f041718ce7020a040c33b81830422214441688af0f61339e40d881f1042310c1b185cf1022)))) (q (q (ReplayFast.packedGroup 6 0x310c2e7836322bd03f66a984bf193d03ee07c805501ee054c40e881b104231141cf86370452029c40f8c4310221a7434c869307fe0ff41fc83f3033a04fc0918ba103ba212442688251052218c46381bd0fee08dc15f82ae81f3015407b81531042206c34c86930d160ffc1fc83eb0346087c56981a7187618842e089e1219e067206cc05501ee054c40e881b104231141cf8637103e310c40886990d261a2c1ff83f907d6171c06c81a3043e2b4c0d38c3b0c4a18843de85530fea230c412888b0ae2048c093813c81b3206c40f88211886171c40e8c4500aa03dc0a9839f0c6e08a4053869d0d321a4c1ff83f901fa27840ce812303ba2124412888b0ae6102c26f839480ab03dc0a9881d10362084622839f0c6e207c621869907fe0fe406c81a301f600ec07c8c2b01fa278402a819c81fb171c1148363024e063c51c81dc80ab206c40f8821188603e461585c7103a311407d80d9010a068c1cf86370452072c4778811024600440ee800d0296211c02a805710462c744f288b101f903e607d80d91042206c07c8c3b0c32021407b80a70d3a1a6434980ff0836164a07fc1531042206c47786990d160ffc1fc83eb002a0034012802b044616f45698c3302ae27842c8819c81f7208440d80d9034603ec07f8c2a81f7206c40f882118860ff41f583f307f203dc0a9913513c20d8c2e7869d07fe029c090897b103a31141cf86370452204434c812701f607744118849107622c4412818f0f62222c01f86d10ae62ffc205848e81ff206c41083fd07d60fcc1fc80f702a644d44f0869d07fe029c090897b01b203e461d8619010a23bc34c868b01fe00340b784c3007a2c745d688570dc616f413f8c3302ae2b4a261c81b10421a741fe83ff014e04844bd80f702a61a6462d897f011a45ec5a3416f903620841fe83eb07e60fe40a9913513c21a741ff80a7024225ec34c868b17fe479401f8857190216f490c8c7881ff206c41083fd07d60fcc1fc80f702a644d44f0869d07fe029c090897b01b203e461d86190c3a03fc5ff803f191e1d9c64040ff903e207434e86990d2610742478593028e472a07cc0d9010a03dc0a9881d10362084622839f039623bc40f8c4310221a2c1ff83fd07f20fcc1f585e301f219d433b864f0ca630845698223017e036c07280e10a1e25ec5c982e3038e003486880ff226a278469283630da21afc3d7879f11620c244118ba110c2049418c40ff81ee054c114881b103e208462188110d320ffc1fc803b0022041c0ce883313c220941b18bae81f3207440d8821188a03e45f087c902dd03e62f180d9034603dc0a9882110361a641ff83f90986067407f89e1024a2e8418491b301f1130e2f180d9010a072c0e181a3092203dc40e881b104231141cf86370452029c477869d0d26048c0ee8845105a22542fd855301f21aa413f800d003a007c27384f484ff1a2c0a983eb07fe088c40f881b0d3200c465140f98d1603dc0a983eb07fe036404281cb0386088c0538821103623bc34e8693096212cc27380e101f2003207fc0f702a6029c410881b0d320ffc1fc819d192e03fc4f0416f81b2068c248881d10362084622839f0c6e20442fe8895105a22f43fa413d833a278206cc0f702a6029c410881d10361a2c1ff83eb043e2b4c09e8c3b034e194c64f816f13c2055406c80ff024a2e8413f8d610e021f8a13fc81d1036208462287c906122f8207fc81b103e208462183630b9e2074622839f0c6e08a405388110d3a0ffc1fe81dd108e208c41d8899031e1a0c01d80ff235d05be07b815307fe029c34e86990d260fe40ce839523ae139a09ec0f702a6207440d8821188a0e7c31b8229014e1a7434c869307fe0fe409e816f13c2067409181dd109a0e5441488c704fd05be40d8821103e04f440e85c11856049c8da8cfe827b206c41083eb0d1603dc0a983ff043e2b4c1f981fb034a2f8409e8c2b09862784093816e8987208440d813d18560fac34580f702a60ffc10f8ad3034a2f840fd869907f20fcc0ce812302df130c3de838a827b206c41080f702a60ffc34c83f90b8227840ce881b104217044f0813d02de128c1ca416f903620841f5868b01ee054c1ff821f15a606945f084cb11de05bc00645c1903620841f5868b01ee054c1ff821f15a62074622881f1886204434985cf06c6055c619855d0c461ef429bc39f0c6e1fd48a388be8987207440d8821188a0e7c31b8229014e207c62188110d3a0ffc1fe85c70fea22fc46188c710462094414883b1132222c42686830ae646b42618b4709363084298852d12f62ffc0908b9b00d200ec58e89e106c2063a20dc4e7072905a62ae859281f3208440d801f002a106c2108bff185603e40b444f587e60ff415a84f489970fcc1f58701071505be40d882107d61a2c07b815307fe087c56981f7014e23bc1fe83f907e614dc26590f3095e481c4bd808d19260094017913518b60a640b789e089971244410881b0936132c610453781ee07dc0a981cb014e1a641fc85371926073466885c123da446a2e0c0f7014e07dc64981cd19a200040e591208a6f054c410881b11de0ff41fc83f307d60094018802f226a349435a84f98d7e1aba265c81b10420fac34580f702a60ffc10f8ad303f607dc053869d07fa0fe41f984cb117a22fc461882d10462094443889909f2) (ReplayFast.packedGroup 6 0x67c8ee91e8833f059440e881b000204f440f83ff0d3a0ff40168027006a047c4c086330d6246ac664416582ca10ac8f44165872a207440d88f3002e02840b2800c82db1ac427c4165872a067c40d881d015626040588a6f002e022409183fd07e6076424880550a7a08b440e881b103e311c34c868b23d6059456b821b184e126c61f862d0ca6069c0ed8845109e233443b8895114617ec8c58553186a110c0b685bc8437015429e82f1045a207440d83fd07d6030c32e8105105e233444384fb0e2a1c6c16b8b9883b3052419a82b6833f015440d881d072a02ac4c0853d05e202c453780a1002e0224091881f188e23cc40883ff0d160fac3a9821b0346423c3fb86d10d62067c1ed8c2703b22b5c0b2822313ce054c26543db9042207c34e868b0a4a148435e843f0de1067e1ff869907f20094018802d033e44fc66441d9845a030c32e8105105e20d446688ab10a2212c10783db03b11fde40e881b103e311c02a83ff0d3a1a2c1fe83f907d605bc3198029004e009414d852104462c8c6138ad70daa030c678421ba3e6086a3a9c81f103a1a74349833509ba16443c0421b903a206c479800d103a206c40f8c4700aa0ffc34e868b07fa0fe41f5816f0c6600a40138025053614845918c270daa33c410d80c315ad18ce02a881d10361a7434c83fd07f20a8c2468b2323f230120b7c81d1036207c623805507fe1a641fe83f9006e00d4015829b033e2c8c8db89e6827b1ae487c40f780fa423a053c81f103a029c1ca85fd0d6e46aa053c753027a029c202881b0d3a1a4c1ff83fd07e607cc07b87f721e603ec07f811d0242084c006881b01fe005402d86330b6605e207dc0fb21e503de1f9869307fe07cc3a980a7080a05bc07b87f78bfa1fce35b881f103a1df4210800c81ef0ffc1fc8699033a0fcc34981f310361a741fe90f317ee347469e8cc501ee18cc35b867b0242321c0c189088cf7101400a846d085118ce5fb8e091a3a206c34c86930b2637442b58a5f01222d3a0b7c753027a029c34583ff07d617042fe90f317ee33146e884bb1bfa18640e1816f044517f634e869309cd170635b8ce6899708ac1b185cf031648543d844c391422132252c821103e1b0437942af88da01d209ec3f307d604f4157838a85d7108427342af880a015434e8693212e0abc175841b0e02138a20dc69d0d26106c35742eb8d9e1b043638d951b221d2c6c942af8f7a0e543a9805521e614d434983f307fe07c440f881d103620445fb82af198a29b45378a1d01ee18cc3f982eb124222fc41188a50eae1b543698a0f1736294a0dec1bd14d229340d58a06837b06f455981a717b5128e6af874b1ab510ae1fe83f30d720afa20dc6b709cd0d666618d5b039a346209ec3590d260fcc1ff81f1014e101440f881d10361a7434583fd23460ad420d87e50d4a1aa4380877d0c42138c2ae813d0896003402f81208837468c349868b0c46003427a869d0d26139c2118ce686b30fcc02a881d10360ff41ac91a3056a353420d8be521a62cca20dc3f307fa468c15a869307fe07c402a881d1036106c61f90d316ad106e40e881b035229bc3e48dc486b3207440d87e682df101440f881d0d3a1a4c28784ad09661a9435484490efa036620b84e6819f101485040a787fa0fcc54f83590d260fcc1ff80d903e2029c3548083080a1a7434983ff07fa138c879813d17ee04840688dfd198a112425d846d1ba1029e04180a70d260fcc1ff81f110361a7427190f3027a2fdc15780d1019e28b402a881b02de386c38d8a5a86b31a4c1f983ff01b207c434e83fd07d604743a98359027a128c24f84a502de0b6c6de869307e60ffc0f88055103a206c20d8a6f0e0e287220dc3ff23121a741fe811d00aa207440d841b0e0e26045cc8c2701160314649441b80aa206c5a68b2b150a2d5c38d81a71abd04f68798bf702790d6634e83fd07fe047434983f303e2206c27190f3072a2fdc1578cc501ee2482157cd5d198a073468e427f88da01ca0dec1a9034a2b320b7c8211036050e363873c81b31a7434983ff07fa0fcc1ac80850102047405381f301b243cc09ec81b07fa0fcc66282bb01ff03dc4908091128d03de046808f1439036634980850d3a138a053c69d0d26138c1ca40559036207c4108c4307e6029c34983ff00aa29ac0f9812323f6278411580d9007620442e7921681b30364053881b1042015453583f30d260ffc0f9881d103e1a7407b87810b22139a07bc81b1042015453583f3014e1a4c1ff81f301ee47ec06c88ef0d3a051407f813d23be138a09ec81b1042278434e83fd07fe029c090897b10ae00d458e91e5007a25fa07fc82110360fcc053869307fe015453581f3028a30ac69a80f7103e310c8fd89e106c6173c06c812311de204434e869909ce102c35b85730856222424688230da222c43d840f7903e20740a081430f01036640d882107fe029c34983f300aa29ac1ca81f280ab029c40d88210d3a0ffc1fe83f907e60fac07b815301b2048489a897b13c20154879808d18b6060c1ca8c9681f72fdc66240f987fa0fcc89c40558d3a029c02a869309c5036602a80a70d3a1a4c06c84e3168d0366114881d103620846228637073e00ec06c8c2b01f203ec0ef80a707fa0fcc0488a9f16b503ee42388231162206c410803b01b230ac07d89e1103e)) (q (ReplayFast.packedGroup 6 0x207440d83ff02ca01641f98693008607cc0f7807d11e6067e8cc800c81bf01641f981650d260ffc02181f303de01f440e881b11e646a202cc3f302ca1a4c1ff804303e607bc03e8065103a206c40f8c4700aa204434583eb234e279c115836301be00ec0158027004a088c56b8059180a14e4369816f1a3234e4205815702aa42ac229821b186a2efc2b78c2f0612305202cc0df004e00ac40e881b103e311c02a869d0d321a2c24280590b822c8c2de86d5033d037e40d881d02ca469c4f3881f188e01541ff869d0d320ff41778c05175a12345918031236e047c4c0404382ca207440d881f188e01541ff869d07fa010c8d389e706b20bbc06f8c0502422eb44c091b716450d6640e881b103e311c0b28043234e279c1b1800714de015440883ff0d160fac01d802b004e00941118ad706b23014369816f1a3234e4678840b024e055c0fb821b185e30d46ad855d03850d6634e8699072a121206fc81b103a059402191a713ce000400383ff0d3a1a641fe80df05de3014246842b0062047c05a42ef903620740b291a713ce037c205881f188e0d8c02a881107fe1a741fe86d302de346401f818313022eec69c40df903a206c1ff869d0d320ff424791f5180a26044628031023d010e40d881d01be2e8c0b2881f188e23cc02a83ff0d3a1a641fe83f909f60bbc0d0848f13ce30148fa86d3118a260464280a7023e010c03d8b230546091c00642ef89f6206c40e8a6f0452207c623805510221a7434c803b0b2e0d8c2e782ef0da61b546028b23090a01ac053898101120bc429e878685df207440d881f188e165c2e78363007629bc11488f310221ec445c88a110820634177800f001a207440d820900fa01ec56b91491ab50bbe177881d1036207c62385970b9e0d8c01d8a6f045220443d888b9114221040c6815302ca13ec6e78d1911e61a7434c80a706b2330c2428de703ae30142288453010242540dc42ef903a206c40f8c470b2e0d8c2e788110f6222cc45a88a709f6373c0c080550d3a1a643498b2305de106c0538cc3090a379c60284510eae131c2738c188837207440d88f3001e01bc006809b013a106c5af4597807613ec40e881b14de08a40b2881f188e015440883ff0d3a1a641fc89e7033a165c242806900da029c4c08b2301120bc429e86d506c2042410d88370b66228461a88b915e5165e0b2881b103a037c032881f188e015460286d30efa159c0998d188437207440d86990d26164c10d8c2e89f7206c40e8165103e311c02a8811081613ec60285390da6172c2cb803b08ca21f445088b90f51165e02a881d1036207c62386d311e60ffc34e869907fa0fe40d08c8513ce00fc4c0812121b2047a27dc81b103a037c5d18a6f02ca207c62388f300aa0ffc34e869907f20e540d0848d13ce029c00d842b176e459459191b71302026c006442b80ca207c40e8744872b207440d881f188e0e541b08363164601b44f343958076207440d881f188e0154408839513ce173c21586d5164601ac4c087ad00aa14f4178881d1036207c62385cf045222cc45c88b5114220cc4208109031e02340938c19082e30ba215c81d1036207c623839513ce173c236803b0b8208a40b2805510221a643458d191c0e1ec409388b3117230bc45a88a1082e226c4208c19031a14d431a81530b2e16f461a4395807608a4032881d1036207c6238055102201a4036898116460bc429e86d50f5622cc3be88b5082e20cc60c808d021105be29c86d30b96220a06fc065103e20748dc4065903a206c35c8b0710362074032877b17461ae4358839502de1adc0b2881f188e23cc1ff869d0d321a4c1fe83f907e613ec06f81ef00fa00340158029090a0a6c21544fb903a206c40f8c470d3a1a641fe83f90546123c215cb2313ca10aa06fc3950d721ac40b782a50d6e1a74349841b09ba01fc059881d103629bc032877b1746059440f8c4700aa13ec60286d31ae6346411c81251646019c4f340658d721ac41ca816f103a206c61780df00c913ee35c86b1072a05bc40e881b103e311c02a805300d60194591877b0daa2e8c215c2391ae5106e152881d1036207c623805518322edc05e87091c1e1b4c36a8c0500d62c8a1cac6b702ca207440d83ff0d260fcc21585fd03e62d7c60c80fb012229ba0b7c81d1036207c623805507fa0fe48cc8c53001e30144f382a31389037e35886b90d6e207440d80df005605bc8e1898081bf207440d881f188e05948d389e706c608ac35886b700aa1a7434c8485180a231429c86d3004e009468c8dcf0ade114a032c81d103e1ac435b881b188e23cc02a869d0d3200340328485180a1b4c6db406580ca207440d88f302ca0fe440f87810ac2158c35b86a507fe1a64349868b014e16cc03f820900fa067406f8ad70c4a279c0aa87e506122efa032c6b10d6e059440e881b103e311c02a869d0d321a4c2c98c2f04361b4c36a8c0516461214247806d00d600ec4f3898100b2019417880550a7a207440d881f188e0d8c2e3816511e60ffc34983f3014e02248e9812714de21bc0f7421b9a32373c2b58e0682cb207440d88f30d3a1a4c1ca816523d21a8c35286b70836137400b81d980fe00320cfcde71c0e34e42cd8c3482cb059440e881b07fe1a741fe83f9000204f40cf8037006200ac14c811f130205bc35884a4833f) (q (ReplayFast.packedGroup 6 0x18ec35042ef90321d520f9c23103e50a0e00a86b323890a06342868909c5086e2e986690a821a820ebc02d01cd06ee3419209042105be00886950d0a0f2c10f8223037642ba0b2c3f10d2a0ffc3ec87fc820708b4046863503c103ee204911081f3138c21340d59042207c360846b0671029e1b0828281471b2c860406989aa01fc05a40658b9e14f4178822d0da600fc0848465107221dc43f4061818a33da02ec8ad00b3228441b4043903a206c40f8c4700aa20440b280430da201648d389e704560d8c2e787b1116622d441988a700ba0224030806313020bc429e875502121c5401f803d180a2c8c0348c2722a20192034c69d0d1610fc29340639042207c1ff869d07fa047c02980510df1018602e8089103a206c40f8c4702ca01648d389e706c6010c36888110b9e1ec445988b5114e20cc1158055017e017c4c080d501ae2e6461382e50a5e1c6c3aa405f85e214f4082405d903a206c40f8c4702ca01648d389e706c6010c36888110b9e1ec445988b5106608ac02a83ff0d321a4c1fc83f303e629bc02e898105e214f402f8061017e00c40178105020e022c046803f007a2d7c60c8c05164646348bd878080c3015440d881d00b201744c082f11022207c6238165234e279c1b180430da2173c3d888b3116a229c29e87550e2a1a7434583fd07d6018403180350066149c16e91ee80cb1c6c5cc406380c603d4668818319a5018e64b81831935018640d881d00b201744c0805f00aa14f41f981650d260ffc0f98a6f103e311c8d389e706c6010c36888110b9e1ec445c88a1108222cc45a889b04561a2c1f58c5f18b6318c0c681d702a61a0c111820515ad017e02a82f11022207440d881f188e059402c91a713ce0d8c02186d10b9e1ec445988b5114e14f43aa8715106608ac1ff869d0d160ff41f5803b005600a40138025020e088c29382dd15ae309c0638b9880bb0ffc34e83fd0242009408e405980861b440328165103a206c40f8c47104220441ff869307e6016402e805f00c207cc537806313ce0d8c2e787b1116622d4419806917363152034c2290076015440e881b07fa0fcc4c0806f05e214f414a80a280c7207440d83f302ca1a4c1ff806103e629bc114804300b2017c23f803b0da2019440f8c4707fa01a4036898116460d84031808b16be432c15a406380aa14f4178869d0d260ff41f98109106e228442d8283046e0afc27380fa80c3010c02c805f00ba01948df803b0da2207440d881f188e23cc02a881107fa0fac044806113ce01a40368981164608b4178853d06c2042441b800d114201ec42d88ad05aa0a043aa90f71731018604480590076010c368881d1036207c6238055102208ac1b185cf0f6222cc45a883300c247244c04061903e0164021805f00ca20840358c5480bf0174032804300b246fc3688165103a206c40f8c4700aa2084408869d0d160ff41f58c050df21bc429c85cb0d821af402f806113ce01c41b1810b0f62149c16e88b3184e2e6445a871b05ca229c3aa4061903a206c47980550d3a1a2c1fe83eb09e2019c03f820900f6260428f82d515ae309c5cc80c10e3633da02fc3f302ca010c02c8821103e1be4032881d0efe206c47983ff0d2607cc537805f13ce019c4c088e5103a206c5af808b1959017e02180591042207c37c8295103a206c602805d0076311c479805510220ffc34e869307fa06041b1807102de0474205800d0106137c27a405d80b200ec02186d100ca059440e881b103e311c4798055104220441ff869307e6003c85581f314de08a402f8c050df214e42e5806100ba279c4c0836305e21ec445988b51066042404588e516bd017e40e881b07e6059434983ff001e07cc5378229002600ec02186d1103e311c02a881107fa018c02f89e713020d8c2e782f10a7a1ec445988b51066028e084808b057e2d7a02cc0430da201940b2881d1036207c623881107fe1a7434c869307fa0fe40d089e700b2028c0a984cb01f2121c05384a50206006414c834d0efa05f42d985928207206c40e89e711e60ffc34c869307e621bc0f78a6f024e30bc2c985b3001a08240bc40f9903a206c40f8c4707fe0fe40b286990342279c2e7836300861b4440887b111722284420822b0146054c0c68059116622d444d88b11182220434e869307fa0fcc20585c10436040c20b8c1905de07cc0908a6f1302454c01e808d17462c8c07c80fa85df015429a881d103623cc40883ff0d261a2c1f9808910de07bc53786350d0613242488621187e17ac2f78d568207207440d88f300b2086c40880430da20ffc1fc81650d3206844f3881f188e028c0a984cb00ca1a4c1f98c2f085a049c53781f3013e1fca051c0590d3a1a640518103090e086e20e84cc8207028c1fc804300ca0ff405384a50032434414c40a380b2207440d881f188e0ffc1fc81650d3206844f3836300861b4440885cf0f6222cc45a889b0456019447980550d260fcc05180a708d6040c21d8c270a5e1df42c9855d187e0034327807d0d0607bc3168a6e8207010c05186c101bf206c40f879c8147016434c80430d3a1a2c24385c10b7a207c40d86bf0f39016640f804300ca2084081404382ca207440d881f188e23cc02a83ff0d321a4c1fc83f3008607bc0f9807d00b2037c0d089e7043630143698c85007e2604051800c8437) (ReplayFast.packedGroup 6 0x20a6410881f183a1b5c5f844a980b621043f986a9232a385c4148df884171afc345869d00b602fc29383ff23121fcc40f881b10c21e1c709884d1ab612a40fb820b1a71218e13d825c90c31fcc34e86990b82121242dc6190965215e40e881b0c2e1f8a3f9c6cb0fe52146410881f15c22e0436a8b7e909f187484b47f38d9a1fca426cde709ee384a3c3c81f0f0d2096410881f104920ee30e87e2905f207c42b47f380b61a6434586c50d7e20bc2ca879b0b7a0c4c3f9883b10a2213c1c4884c90a3361427b8d94909b213402d84f71c16211e3b38e229077016c42980bf07d60ff416e868b0d3a149c410881f16fe2e0457086d5107520be02d86c510a602fc1f583fd05ba1a2c34e85270d7e207c40d83ff0f420cdc1a88223105e097c423484f87e60fac84b838a908f211c6c2482f817e208440f881b07fe1a741fe8b7b170e2e2c5c48a8f0e2e030c7098951105e1b4c08f806b16e12106428884f1bd91e1e3c3884115ce1b4c56f48578fee2c5c3698b0090a735f41638dc08fe701e435583fd07f20a6c3f982a090a313cc27b8dda909f13bc700484d909e37c241bc2c104bd0bae34e869305d520c638290f28fef208440f8bf9186e1b6458a47879042207c41b433d805a20c20dccc2517021c6460e405b90361aa440e805b0fca0ff41f586c50d9a0b5c1c4909719b21b1435f86cd0d96214440d86a9103a1f941c490971b2a36146c881b9066e0d443cd8847109906e635f86cb0f0e1b346c886ab00f206e44118d8510361ef440f88110d321a2c3d087f70b2a16f41df8153067a21a443b88d7100a196c21c485190361aa440e87e50712425c6ca8d850fc6178c30b90991b1120d66fc920d093104ee2cd843880b704ec3628cdf0d9637146e0881f10360ff41fc83f307d6369435f86cd1b6e0b5c896805b0f420cdc1a88d2f106a36c42cd884d80f21aac410878703722134411871910a120d603c86ab07e60fac41a878703720e2c41188530e32097a429c8231042207c3d487c315f22f7436c8bc28f53208440f881d0f51016e03c86ab0d521a6434583f307d616543cd83130716016c2de8619107212ca428cb1318622fd2411c81f103601544f288230dae300a427c7671bc52136417825f108f34a42cd8d8c905f208440f882e90831b5436b8b74907710e46f3483989d210e241bcb8f15ca1b645b948358d5618642b2405b80f2084c016805b03ad20c6109817e905f2e2457186d5170d20b627a882110362f3438c8bce8fef208440f87f717722e9c36a8ba88fef208440f8aef15e21b4c57647f38026437a09dccdf0d8a1b346e08dab00f21aac410881f0d3a1a2c1fe83eb05ae1afc3658db71b4a147c27681b90f0e1fcc3fb405b8d5601e400683ff0d320fe418781770276016c0d048298f8212623f9c7f30e322c3460e86d917dd20965868b0f0da62bfa411c81f1036279459047f79042207c5c08b7f0da62dba3f9c81f1036279461247cd89d212623d8c59508711eae410881f103a1c2c38487a998822c6c36c8bfc8f0f01e4355869d0d3212142468757804a43123aac7cf0f92010a3a9c7cd0f8e010a38ecc0d18791c6e35586a3003610a2319c7bf17b117f640e90f317921f045e245fb866e43722f5cb290e2e2c9a2cbc5c11be914be248852f0bf213ea29cc455082114d614282508a5f03f46ae44fb999a12fc70f44f58e3a1c6c02a44f1929a25a4063892a899b1b3416e44cb899224b406389528993030c0628a908953208440d8ac1157e1c64546407980f236f2252c7671b61122e2fc849688cb303c6058707168101e636283fd00f20fcc245800307fe1a4c1fc83eb1b821294041808519be0b6c6a681f109521b34365912d1b4a13dc23244a98106000c35586a30d3a1a2c24f8527087a10a2252cdc107fa0fcc15d8cad0d561a8c34e86930d1636ac27184bf0852129404e843d0a3d02768798821103a027460344a59b8212942768db701aa369204ec717167e1c1c60440798d3a1a2c1fe83eb00fe01ec6d58cdf00f2370429282db09e636f404e874b0d7e36da04ec209104220745bf8abf183e03044bb809d0136301c3858b4880f31aa434e868b00f1122e354869d0d16122c03f807b095201e603c86c70a4112a6245807b19be01fc6d586bf1b6e367c410881b0d3a1a6434583fd07d6370429282db09e61b2c6d2848508aa2dbc5f9871917dd122e35f8d9f0d3a1a4c1fe83f3195a122c6d584df097636f415d86cb1b6e367c410881d0d3a1a646d2848508aa2fb459a870717d112964108dbd21e60ff41f58dc10e9613b438e8da516ee1b3c16b448b8d7e1aa41ff869d0d260ff41f98083010a047466f81f1094a01e42458dc109ee1b2c6d244a587e6021434e8083195a1afc6db8d9f0d52207440d869907d6127c25487e31b7a37141c584c7094a14346d2848508aa2f9c5f687c91781129634e868b0d96149a245cd4d19be0ffc8c48db71b3e1aa434e869907fa0fac03c8dc105b611946be86cf1b4a121422a848995162582232c3ff23120fcc1f590f7212e2a34513838b034a2d9a229c1f7019901e6410881b07fa0fac3a1873d0d920b5203bc079000201da228c229024e0d7c0c7443f8eea1aba215c2fd0239106e20481c90aca19b411143b386920c4c1e58176872b122434b848a86b30ecc3fe43398a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x325b6c0a30c412146279885096cf10ec3ce41b9971e208440f881b037121b64368e02840f1c5c5c840f98d3a1a4c1fe83f906ba081c07c48b596ce208440d88b516d9315602d8c211042207c1fe83f9053645a423a86f096d70ff41fc83f307d643dc89648b58e2e2daa420c841116917ae410881b0bd531161aa8270972f0a146224b8f89ea208440f881b171e1c5c5cb4c479bf2376c22a8dca969b37c46eb84551c2d2cae38b8b768f8b1f143e580428bd72d342f58b2a969b13d4410881b16921c645a64c45805209b2621c78709ea209261fc27b18e130ee6458e1304f6365261ac05b04da35a461a8c37986e321413c8c6a986f09dc13e8d90986b003c0394c338c721892618c083001930be1948310985700842144c27875e0aea612c2f90ec1308601b827080db01b41b881a0983b17642e884449833006c8b34c1599c2338c3504c078c36158a602c44f0de9300e17b812097ff13b424a4bf98cde147a5fbcd391a6e10025fac7f5238245ba5f9c4b9082a125c5f8c5670bc6158a5f3c5670ac12f9635e86ae97c3186c2b24bdd881221ba5edc409231d2f3e10f80f0979b0ea4179840097931b1c2244bc3997e32ec2004bc1897e12e47504bbf8bba06725ddc2ff0ec12ec63618bb097730cdc12e4bb78a8611225d8c28704d92ebe8a58806975b1f5c3c24ba98d4611225c3c6c108912c9e23f8b2695e716cc4bd844b0a82112c2b28471170d02f65798410817302f400180b8974f158c2b085a1170d2e865d080b49747113c21b4ba1875e0ada5cdc4eb112d16ae2378471170e15942b185ab0afa1a825ccc6b308d610a25c9c56708292e2e35b90be95e7113c5794b898bc616542b24b878c0218343504b85803610a25c0c6b708512dfe2c0856096f704340594b7583ca070252fc38914bd2dce2a1876096e31bf45694b6f8e961b725afc1c30462079c3504b5b802a01ca5abc03716452d3e00a846d22cd2d1e233844896671b042358448965309dc11e4b27802a254a591c6c11645215642a83e2964711ac2254b2188061acc3574b1d88b610da58bc4ef09292c560c18160870f0dfc188438187020e1a587c6bb14d90e1e1c38400916322c4586d1c10fe9136e26d842c960f0f441114b01862a1e0a57fc457086d2be61968a6e95e72a3c2244af189722bbe2b5841495db09f411e4a2d86ee28b2573c0f5012d2b8e03e801b15af100c0064ad38806439a566c3a305752b060c8814a957f221446a470d8fda1d243864ab3865629ba54fc6bb004210b2547c4e9092929be1c4831094db008412a4a6b810242e252fc07d03c6071a507c405141d296e236802b00e1294e25f8494949b178c3e64a39862a0902516c3150621283e01a886e93cf13bc21c40f9880603e229bc8150a6d27961149108934345f44d049e180b6457245ac05b21d5216e042885a88a3172422842af802a0aba13fc01504fd228e11491ac91430dac898489d85f645e23d7c8170f5d077e11481de83bb08a40ee41db8452076a0f0c22903c120164098804900f204c403480190262002401c81310051eb640b87ac821308b40844105845a04120c7c22b031d062e115818a831b08ac0c647f5902a1fd243ec8a110f921564508854912322d4448488b916a222a341c8a30d05226e44e86829133226c341489791321a0a439c8970d050f8e43983e290e321c41f149c59042016c40d873c9303100c86c420d844e0832107c227041d041e11681068423089c1084359903a0d62215c235085501a600d806886bb00841ae413d803a04f202fc22d00bd25fe20191f692f700d48c8417580b605d24bbc05b1ae925862018d0292a7100c8a24121846a048208dc2350235047e11a811e83df08c40f74429880610a208ec235023907b611881ec83e308c40f844af880e12ba111c22f0445087e117821e8ec720843b1476190421d823afc8210ebd109e2018426885b100c2164561881215822afc4090abd254640c9090884b100c212444b880a112a223c405088d112620284488ac710242b1456588121592255c407095512ce20384b2834308cc0d0419b8466066a0cec233033912b620384ac8963101c258421d845e0872110c22f0441203e40d880e8ffb20743fe428388060a0a4a6c05b1a6523ce1d7914c91df009c8f3487587c61a0c8ac887490d721ac1f1487787c621dc43a48cd842603a2461c6c70a3600c422648c180f6042c05b452984264682291c2c71fe50b7e29486890a450b6616c83e705bd22fe139825c91672cb402d8821103e1bcc8df91da915747f4345805b103e206c34c8ca2914f101c0b648a5803e003206fc05b01bd22562428889802a1232443c81f1036016c3ce879f0d321a2c8514883858212a2440c25d066e0c3a436c7671be921a640f881b00b621863d8879c90a7016c357484d801e21ba41dc81d103620ea3f9c6b10d5d12a602d881f103642ea105c01121bd01e68d1829a80b71b341fe805b0d460fe435f90cb0535016e36686cb109a1fcc02d80bf00f21aac354869d0d162184293820b10b61a2c34e805b017e149c40d83fd07d60b544298841170a20745c186bf09523642105c05b10c2214c05f83fd07d60b541054861909a1af46db484d8d960ff41f5805b017e0b5436288530f0e1b44430482984f208f2412c821104a20a436c86d517dd) (ReplayFast.packedGroup 6 0x87c57e8821160a29445564b058e961ac46db42678d4a099c1ff4afd8d4a016c410881b15fa1cfc6e04afd8d4a2bf24f0c6a70019106e014800c87ff021430c84b084cf1a74349885b0936158c20f84e70aca127c49c86a70d4a016c410881f10360ffc34583eb0446106c0e180ad230e110c4f0879f04ce321257ed0d119092b965548a9902b2267245ac6b9056d216e35288570d4e0fcc1f5885b071622d256dc00d0892108c27386b1233122d635b86a510ae22d4528c7531b8922d649c868b07d61a94353885b043e271434e869307fa22d441682d705b600bc04180e9095e139c052800c916b1a944e28dc0905b20b445a494d80fe135425749398b6a037a478c2b7016523a620b8419239d22f634e869307fa0fcc15d84e3195a12fc04e8dc0904713cc6e048018146382a07ccbab01f2018440f881d1ba2478c3be45c189721d5207cc0610da2208440e869d0d321a4c07c88870b82137424287550e121c2c5fe4755904220745f4870717d903e6368869d0d3203e45d5848481f30184410881f103a1d5407c8c0111e22ff207cc81f00c203e440088f10e0a22f45f5480190421a743498bab09ba372425c8be88eab018440f881d0efe208c07c88210d3a1a2c1fe83f3100223c45fe8b370f7e0adc3aa871509da147c5f74755904223a402d86af117a2fa4615875509721bf46e948f180c2207c40e877f07fa0fcc36a88f116761d4458248f1903e20743bf83fd07e61c1445e8b350ea22bf245ec69d0d262eac26e48019042207c40e83fd07e62fec59c8c010e960aec3df870517d602c45288637073e1fd445e88cb1002195c21b482390360ff41f988230ea22cf244ec595086d03e636880f921a2362207cc94d23460cdc866825c80f34654417406181f201e4030805b103e207440d869d0d160ff41f5889d08121abc37e851f21a21e745f182d70fce06e41c490971b29227603c8886905f207440d86930d16326a07cc82f00f3113c07c80790eaa23c4274889c91e3016c410881b089223c48c987431c45227624a8e028f570cdc4a647559c06387c25a88ed170a13ea2cbc037089501e636b8dc1089e01846de90d10d3a1a2c2cb85250e961b44410881f07fa0fe43d5875500f22c623d5c3fd07f20fcc1f5912c8eab09cc01884050da21a641fc9097213630fc04090a9002601d44bb819c8daf016c202910c88bf1b4444e882480c3468c030439d806a16ec225427f896a19ec4764061a1a21b441fe83f905362f7436c86d3089e016c410881b0d3a09fc22488f1104a00c40159193023e1d0c5728061127109fe07c86d321a21b441fe83f905361b6441083f3056e2b6c6e286d7073a30345ee8055089e016c34e86930d160fac61c852505ae00c403d8ae5089636f41e182e10f562c2422f84dd021609fa22fcc4d0eaa1b5c3158bdd080a1b4c02a86510db2172c2278821102231c4666845f11ca21d48d88363136130e602d882110360ff41f5851b0dfa0b5439f4c19961a225a606cdbd1ad20aac6564bdd8eaa178c02d881f103a206c41787e7214a1e7a5a6c01f085120be36880f917562d323aac7550da21b6407c844f00b6207c40d869d0d261e745ee8c19169a37c4472845b1976323c4178c0d096a138c58b8cfb185b00944c04c1980b6206c40f879d0f3e1d5440e888721a22f8c85287e697c703e4227855d0c36239484b8cd508aa361229ac0130a692f766238bab8b82221a3aacdab080a016c36886d90d5e113c349868b07fa0fe405187550dfa37043e688f18da2016c44e84492326310a3aac61f23461d54417489d80b60ff41fc889c91db380c25c8dd6913b11240158baa81f303e402a87bf1139239634e869322ce109400d84e2913b03e43de8821103a1a4c345889d0c3e239244ec0f90da2113c3d4881d104223b43de805b0d5e1c0c44e875317bd227640f805b10361e7c05183fd07f20fcc1f5838b21a20c2414d82a10026095415d8bdd216622740ba48e58f8a30e207cc44f0da20ff41fc80f90f7e208c8d18755a1a20a6a2cbc05b199206e207cc6d3089e1b4440f881d0d3a1a4c36b88e5054a165c3848c1709ba03e434e8693103a207c60b84dd04761ef402d881f103a206c1fe83f90f3a1e7c65d8c3d0eaa2f8c18490d104aa0a6a2cbc6d7103e207436988f10b2e113c368805b183230b40518de90d5e115422d8dd1190e08ec21490b3096a2c5c6794c2d903e207434e869309c6331460b84bb181a374260cc7bd103e2074349868b1c12187c2f98c3c981b08ec21448e5903a207c5ae83fd07e61d443bf45978da61ef422786d100b6207c40e869d0d26165c6238dcb09ba101422e8c7d0056112c4728c17081a30b465d87c5187923966fe87bd103e20743838705168a43cc3e08c0d197623943c0423b87fa0fe411d40f98806306407c45978ece165a66acd81212e375a669c02b04fd334613c825a999b367c22e8c708daf113c40f881d0f521b5c3698b1e999331e422448958d3a1a6444a4cbfa1a20b5a65dc6930d16157430f4ca39a5e0d348774c9f866e0c541874c9b8fca1f8c1c48620992f00ac8d44c939c2611546f64c8580b6208440d83fd07d60b5c16a85150e79320602d88211036143439e4c7987fa0fac018803705b931ae8688d8c98c709e412e4c5f858e096a62dc02b08952e460158b8f8022)) (q (ReplayFast.packedGroup 6 0x17f2262cdbd09721adc6cf449f9036207435287e506ee1f8c2f1882100b6027439e80e50d261a2c1fe83f907e60fac84b86211a9a44b4907822119be06cc6514465834e2a02230c821103a1192211c4230d6e1062211c6a51042206c02d809d151e1cf220cc3fd07f20fcc1f58419097e32c425c84199ba212ec6624361869a05da04ec0e5013a36aa103c00f11810276358809c81bb0a3416b409d9b7a1ae435b809d1aee03746e9409d840e1d2c04e42078d721adc6b980dd1b9d027635c869d01ca1a4c35b84dd0df6027425c8d9e81bb207c40e82070f020c5406e826784e608fa103c5672159027606e83fd07f20a8c07288210d3a1a2c1f58b43181a003c460852505b6027427a8b76833f207c40e8c170e0e2d1206ecdbd093e0374133874b098a12e435886b71b9d0376103819f104a016c40f881d103603741b08b6718110d86072869d0d26106426e40dd840e010c133849f0e32067c41280e51042207c40e869d0d261a2c37c83611846305c58f8b951802149426e842318f2037403991f912f90d8610380e5103a1a74349836122262fb21b0c2671b7a127c3a5820700861c643a6819f104a10bc07285cb08c221f445c86b701ca207434e869309ba2c2c1b087ae88c3207434e86930d161184231840b09ba30245bc8b0b0a4a03740208970893f081c0cf8825085e36f4072805b1042207c40e881b0d3a1a4c6208c1f16360d843ce843b0df22ff43d485cb1bf21ebc45b887b093e444c609449f8a6612e423042079b7a081c0cf88470989081e412849f098a1adc0cf88251b7a0154358869d01ca1a4c26e88210d16028c30f82071b9e385c25c87c11815081e34980e50d16028c30f805b1036207c3ce80550d3a137441082070f82375c4768c1116121b6420842079042081c60d44c5904a0394051849f10d9081e21d87f6833f1adc13380e51042207434e869309ba067c87984c50e2e304a0cfc6b10d3a1a4c133820709e613a44128dbd0d4e1a6434583fd07f20fcc1f584b9097e30546e78cb1006220c403d819e898b099c6de869d01ca1a4c26e87bf09ea13a4412805b10422ddc63c8449089e10446cf44c1a2aa2262103c26709ea13a44128dbd0d72039402d8821103a31446b785eb0086081c38b865b18f22c6c224844f106a372c410881d0d3a039434984dd18261304262881f18820d848f1881d103e208462088111852171c41dc88511721eb241ac0e50d6611b46fc827d18f917ae35b85ea9063016c2248c79188517ae6de826701ca1a7434984dd0bd61efe38b88308bd7099c02a80e50d7235bc34e869309ba13d427488251b7a20843588df90bd61c2c1558b0916ee32dc13e8c7918fa003c3df45eb8d720ff41f982b701ca1ac402a8dcb0d3a1a4c26e88251b7a099c02d8821168617ac2638c79196e11248cc87bf81ca1a9c352881d10361a4c34587bf1c061f8c051886f0c4120960728267104a213c6d548258d720fcc1fe82b701ca1a74345851f1b7a099c410881d0d2620945a58c1f0e961c2460484dd0d6636da412c6b907e60ff415b80e50d3a1a2c28f8dbd04ce1a4c41a870b013a137420c86b3104a36da41ac81b103a1a9441d87e30bc61ae41f983fd056e039434e868b0a3e36f413388210d262d243a58705013a13743598834907703946d582671076213e2768da4907720ec6e248478e0a125241dc7c509311dee2278412894700dc137449f8d4a0394051882e85d701f40f180ba84cf1ac470d80e51c021a7434986b70d72374c26e84b904ce0394352880101461d9c4178e2284cf374c70d869d0d320ff41f9848519260adc3aa8b3481cb0394352805b1042206c1338c8109461cfa133c49f05d6211c352881d1036099c3f144a3990a016c40f881b1155127e0728db085d703941758db0840f010c410881d040e2e0a20fc01703c60542175c76705d50ffe02a870500850bae40d881d0d4a0bac3f18dc485d70394349868b04ce188c04280e5103e016c40d879f066e43444438d9905d6437467d42eb8d4e1a9402d869d0d26143c0188adb095d099e40f805b10361e742f180e50d4a207434c868b07d61f94427826706ee0bac2de821f21a232146a38d29036633642878083006203c2175c05b103e206c1a8879e84cf1a9441d40e58146039442d84e910d237a2072cafd160a03940fa885b0d4a215c1f983eb04ce0e2c175849b07fe1d4c42d86a510ae028c274805b103e206c4308df087ff208440e83fd07e62f7c5e3870b116a2cc2175c1f504ce158c352885707d60fcc1c5877b0621099e42d86a510421a7434c869307fa0fe4042861907fe070c13385630a1e107c86884e7190a02a407380250d621ae42438299118a35a461b8b0281cb216c49c86a510421a7434c868b07fa0fe41f58a51093e128c5428223043e036c072850f01c218641ff8bdb0ac6108c175800f0032121c35882a3118a30d45814a858d4a215c410881d15a22a1430c8ac70f823712542c821103a2b441f983eb071635843e18aac89472c1457e449f94a22bf438a885b1272206c34e86990d160fac02a80430e0a1c1c879849b093e128c111821f0a1e03845ed856308460bac057800f090e1ac44628b3c89470154021870521e61c1c40d83fd07e62a1415b82bb01621ad40e184a294a31a9442b83eb07e6068c1c589390d16) (q (ReplayFast.packedGroup 6 0x35400f8afb003600540108139033a138c0908147181a20844da893f168646dc56c41478086028c00d8dab05ca12fc65640a380860174051809d103e207434c86930efa1dfc0a385928273035411d40438086015207eca57157606945e2404380ba010c131813901fa020404e86d70d3a1a2c2928cdf05ca36ac41188bc81fb1a4c02e881d10361a2c07e8b6d0fcd03f6230909707fa0174202809d00b60fac35787e1197e0ff41f982bb05ca1a7434984e301f201746d580fd0bea028c63541df88ca284a07ec69d0d26138c1728dab1abe03f40ef849484c7037c13184611b8912964f58a83035229fa230c4c500b9098e03d807d00ba04e423082631001118609c90970d1636ac40e881b0d26154c31087e706ee43446a38cd908bf17d40d9426380ba018402d869d00f61a2c292844d07fa0fac16d807d013a207c40e881b212e1df43bf826308be1f9c8d1830918a9117e349868b0aba1882131c3fd07d60b6c34e868b0a4a01846d5809d00b6208440f86f304da364466c8b6b10a1077e41084f5165504e606f8dc480cb042c038405580ba1014030800c8087054c34583eb00860194111869d0d260b9413184e309ba01844c040438d3a1a4c172826309ba138c00d808900aa010c38380df00ba1014030809d10361a641fe83f907e60fac89a819d08da048c472813903be0e7c31b846103c1077e8ec8a1c80cb1a7434982e504c6138c044804301be206c22f806503be12944ca41df80ca117c34e869305ca098c271808900aa010c38380df1036204411583630b9e14bc2e08203040a172c2f5839f0c6e077c261910707c61d3c44b45eb943a02ac49045cb9b560b941ff80c30929170604484a5140d14be032845f0b9e0d8c34e869305ca098c271808900aa14bc05585cb00be170441945cb8b9e0d8c34e869305ca098c27180890086206c490839f0c6e077c42485c1a2aa1eb2297c69d0d260b9413184e301120154021870701be206c50e84a5873e18dc0ef84618986231c3fa40658d3a1a4c172826309ba102c271808900aa010c383809d103e207440d80b1015226e44a380650e8a2cf222fc69d0d260b9413184dd09c6006c02e840500c2471c0d186930086037c02e8dab10361a2c051862108be17d453489dd06c6173c29b445f80ba1a7434982e504c6137406a805501be02747068e070dae1d2c7054185830a21d2172c05d0146382406f8e1f00b6027440d881f0f3a165440e82e50fce178c3be84198ace156a172c05b103e206c3cf809d214d098e1ff90f281f3208440e80f916822d543828b5281f30a94410881d213e118206fc05d01461292031c02104a1017604e80f91b6e018c04e805b1042207c379827300ba01e6160825a80bb01e406f805d0d3a0274410805b103e1bc434c86f3052a121c40d826309d21d0c3818b2084c736ac03c80df00ba172c04e882100b6207c378869d0d321bcc14a848700c2125424c89810a5d037e0318257013a208440d869d0d160ff41f5852105aa1d0c06f405d87e60ff415b806304ae027407c8dab00b6208440f869d0d260fe405f826308be1bcc37885eb053200ec23f84dd040e10646068b25127e43cc5a182e50e3214f4177805d020d117e131809d01f2208440d845f09d21d0c906445f813a03e46d585c10929098e441806280f3018c13186fd00f1098e22f826300c6425c0408257013a03e4030869d0d160ff41f5851f05ae03ac6db85eb813a016c410881f07fa0fe437986f100d60a6222fc09d0d3a1a2c290845f01bf037c6d2884119bd098e03190970b96020404e80f900c21704131800d17b61ab441742638d3a1a4c1fe83f3112a0064009802109c60aec46282631669172e0408061013a016c410881f0d3a1a6437986f1052a121c20185c7804200322e0ce0f00c236ac25c84bf1b9e2604661406380c6037a22fc6fd13890f6e25c849481bf027406f42638d3a1a64246809d01f2383c6d5869309ba373c46285c080c70ff41fc83f307d6018c896417589da10d2031c09d175622ca030cdab013a016c410881f07fa0fe41f983eb000e0004030845f01f236946de912d1b6e00bc3798b2d07b6018c66f8263056e13bc0ba85c71179117e03083fd07f20fcc1f580372259018604e882100b6207c03086f304e6172a030c09d00c2037e07c8db680c3018422080de80c336dc12b80df08860ff4018809d1042206c1f5806108be0b543a1445f88be0ff41fc802b054200c434583eb006a088c63c88310f0e30ec67b80c714ed172e3d5825c8b8f448c05b44c5813a1b5a254c08111990396274843481c72f640d28a66813b039407186a51042206c02d809d0e7e0b042628ceb241e12a46c444c5817e1a94410881b00b6027439f83fd07d6434416a449f91da387a211c19f1821038e35c84230d6e367c34e80e50d2613742628dbd0d4a208440d805b013a1cfc39e869901c6003c629882718e2127c2e5870713a625b401f803d0eaa171c58445cb90361a9402d8821013a1cf439f88270d3a039434984dd103a1a644ea8971007e00f43aa8b0b0b8f1b9c247449f98e20fcc1fe82b7127e26d401f841081c7108c24f807d13c21a94410881b00b6027439f873d01ca1a74345919301c6148224fc4c501ca1a74349868b07e60fac24f8d4d1b8a18941c585f9222620748798c0f0f86) (ReplayFast.packedGroup 6 0x8c4a3c23f126708cc118831523c60532476c22f046629dc0aa89ac91cb00041fb8235045e0fc41fd83e904663294472807718b223b464a801d194209dc4998a77135a230412c833702aa05dc64c48c18002000c11a822f118123b611a823311ca01dc62c8ca50d42048c01188ed135a09ec66086b50d7e24e63d986f682d31a6c34a8168924308cc117899f000608c40e189cf034e3272476c8e5046a08cc03b8c59194a1a84091802311d200041178127030632640bc88ed007a0972476c69b046a1a544b185b50b2523a619b911e91cb3294002868d07ee0fec1f488bf066e0c3c189824705361afc358816d0f661e7c3788723118b1f7440748c1858203040738c90917b08d41188233122e263401e8a0b11420b04459833704c2096465248b3846608c44c6822f13ea00040bb8a3502aa3262450c231045e27d411a89170002000c07388b514451a8600a801b18b20fa41fd83f707e2008465086a104e609dc4508ca48d43005400d8c59003e325445981830d4122d60608c908d430004119822f003632640bb833704ba1a82459c0150036012c62c48a180360fa41fd83f707e20084650801f04ae0004450827d198222ae361834f04dd225600088949143325411989ad112b060c350488788ba115463b488386fe1f92077c36b06ca09ba076c0ed000e03ba43ec081042614a40e081f38c7e07ca437c4750056112215ec3a106250ae615c83ef057921b6004800b06020bd4075486985e214f4177486186c6173c0c691bd020d216e20184050d1e1a44242485781820f041084853880610143448687090921461b382f504c20a82427c3630f5919ce33982228ccf009c0bf45af909e0c4c88c83cb044216bc333484f87a205cc11086678cce159238dc4d50e35211e354884184e209bc187831307920bd41b5832700b50ace2ec85d108950ac615882b300b520d6041850f095d20c622687990e8520be25f8496905b1bfc28a84ae904f060c09648258a861d7a411c26f079e0d9402148218c7a1ff240fc73d103b1d1c40dc2f922e11c2e330870a902312ec20a48018c9207ca322c64503e51fde009829304a51f1622e84108bd700dc2f547bf80260a143d447ab8c8202723d4c2510752094a3c3c5bb02f91d5614386c304a2000413744e5806e1132270c4e50d2213823a9c66f101d1d3e22b84108e9b1b3c61047458dde0a8a392c6630cd2159238ec45508251c5e30b85648e17174c10446fb89a611a404e46e186ce1b5a0b9c3d102e619b411146d989e6126236bc2fb0746016a34cc235046600a434c46a1994a0d8464c469d9a8a0734682469980261a621b0c22f04660d8234cc28500dd1a4e00e868b846208cc89040558d960152340c01f029517f61188233029517ae36784488b9715343af45c18ba216ae334809c8a5f1b14405879c89f7185c25844f580f6042c0078207016a13161d781ee897b1bf425bc6bd0fe5127e33c867f0d021f0c1dd8bf4893b16d42b0446582ce0672230c5e106ea0682211c7250ec110068b887610ffa1b8437e87f287ff004400781f287fb07a41fcc0170291015601a805487e70eb435786fd0ff90fae30b8562870318ec3208562867302ec05a82fd023d0a2e145834504dd010e0218bcc85cb010c2d5427f80862bca131c04316bd08ee0218ba68437010c1c0420980860ce20dcc0430435067e0219160830f010c8bb41478086228209cc0432301027602186a080b71004021c04300b61c04203809d10a503e625a84e9095d037e0718aca81ab069c52540a389421aba02dcdc5103e016c40d879f0ea61f140218407013a434435790f51b7a468c021809d080e016c35783f307fa0adc40f881d01460354852882c81ab010c37f8dc08147010c24e84a701f1026e26a828280c3143c259405d86aa09ba021c04312ee017202ac5bb0899010e69782e51042207c40e83fd07e6010c051806118821c245ae82bb056e006402a804300c2207c40e80d515aa01740cf83fd07e60b94051882118821c245ae82bb013a1b5c1f5807b013604e416d897d19ee03045ca40d5903a207c021806107fa0fcc17280a3104231043848b5d05760adc00c820900a901860cf8dab05ca028c25c84b500860174202809d00b6208440f83fd07e61c143858b5905761b5c35780610cf6374c859813880c301740a9819f103e010c41080a305ca1c141fe83f30e162d6415d809d0dae36ac25c80610d320fe488d814701aa31d4645898102710356115881f0086208405182e50e0a36ac25e84b707fe037c4088183030e03540dc8ace81ab01742028153103e010c41080a305ca1c141fe83f30e162d6415d8dab0972018434583eb043e035407b8d0e8373197c1e29184833f028c25a804302a60b9406f805d080a01846d5809d103e207434c86930d160fe424f84fb04fe006c88d8c8f085a051c0c18d2301ee160c6b086251c1a17d438e41479042207c40e89df0e0a278a09cc71500861a7434583fd07d6149416d81b881ab1a2c1f589810445028e8d180df1b8a010c051869d0d26035426e805d00c2016c0a3844900c21a743458138828f1a7434980d511d2137209cc98108c2149206ac04305ca208440f83fd07e6304415b819e81470b94410881f0d3a1a4c1fe83f309c60afc211404382a6017434e86990d260ff41fc80430146)))) (q (q (ReplayFast.packedGroup 6 0x1ff411782310da21f041bc837b0fde270453281a5159127064388235044a08c440b83630b9e1ebc45788b71176219c454887713821f3c4e181a50cba19640fd891f14b2298419d82e30e761e6450f49c38e2a08d4117892d10d20b8c563872b1521270638a8235045e27040d2892d10d214c456387291579270638a82350462247c434853114c61ca452c47ef8d2a0fc43de87fd045e08c44788a670fde36ea478c1a50c6e2b2a438c22f046208cc4d181a513251f3e40b87c386c6173c8f847c18e2a08d41178225046208cc555895f17b229144e48bd7102a18dc1b185cf0f5e22dc45c88a910d22f543948bcb0cba14c444246eb8d3e0fec375917081bf08bc11880df037918ce083920510e1037e34a83f10f7a1ff406f87c10c65037e11782310f9e1f0c06f47c1845e08c43e080d581aa2ac2441c34f061e0d3c37e880b11061b243cf91a5221e0dbc4e088f10fc60e1433087710d5e101c00484090c4209c434a82cd00b52706364880b069e1db43cf48f1869e1e7c186876d0fc9220e1bf8883075a0c3231fc3fb07e208c411a88f0899b0f5c39b84cc898b18fc26249bb86fa0c424dcc229044e06ba09fc36d027e17740d049ad816220024cfc2fd024116362c3858d013926568cd870b179125f62258541089925de258853f096525b61f783e7037e0e2a4b3c46d18b525962b3815092c718642b244db8036136a370c4d5095917061e382550dc22ef21c0c53f070215942e0856292bb1bfc259435d88060d724aac38506960c4a4a3c00f216124ce35f8b2091ff0d0c190830c91db00c407448e58d8211ac35986f4918308d411883f10d3e1a541fd84dd017222cc15b48bd855608f2459c2350462006405a48ab8ece37ba451c80b233d22861958bbc91171d9c665484b846a08bc1fd83e901da03a401782d69093113c13986f6908b1a7c34a8b2109cd1f1e34d82350d3e08cc0378077002a1212350c235045e00c428780e88cfb16c422246758f8e1c4a107c457004507763d9877e83b70cac3c241699b46115c637412b83ba08349008844820b1a6c346869f0d2a30542b58cec804708d411782310466000c00086a10046005c082891711fe24a4095812712c6076c0b481c312ce069c4b68d4e83b708d41178929046623fc118891702f225940ab896d1a61058641e83e08257008c00b8d08820b008c00b800f02563184082803d07e20fdc00c83fb07d234043508d0d046a08c420884b5115608f2082c023002e1a840958231046626340b0863102560414119822f133e08c44c681a7034a271c4e781db046608c44c6822f133e04140d181a5138e0fc41f4838a83b71f644e888a30986231c4504105846608c44c68023002e04ac35081610c6204120b0c4131a1904160958233046226340ed884b240a21244458845240205842a98023002e33f4117899f000615c433a867d1166083c1ef8104916708bc11881c30c32344c2f18233133e030c24c4161800608c41178023002e04ac67e81c1038608cc4c686a10d361a3434a8593139618c40ed84c3118e22840b0861e91431ef43ec89d1112b0e7c3fa4161825608c401180171a2a000c1178cfd038618743b38d208257008c3508161046608bc4cf8231131a003c00c80010006225445081c1138e069409548a18002006400788a08257350c09588b2914322541198231131a2284095c12b0825228611989c10612228413988b318ce450c6b1827b04d235c2459c2350462104412084b511570a9405c48a1809608fc633489598e635ac025827304ee09f46bf88ab1b990586011800f0d420004117823302c231cc0c1803d1a6205dc19b836104ba35fa134c6bf12ed0586001800100460064007826902c120ce3d79155106509a611a8231082212d420980b90252438a0b0c3f7046a08bc11883fb0466319c0c1803d1a4e05dc0b089f514160a6413080e704d2288a0b0c233045e319c0c18d2702ee00f41fb823507f604940b08ae9152a0a6413080e716c209a60608cd682c308cc117817707ee08c41fd836106120a640e08af514ee06946a140238d4208bc1188caf02c2008c4fa896d046a08bc011892902c209a43508caf07ee0fc41fd83e9128e3252011c1610d4232bc1fb823504620fc41fd83e91266008c4768917117a09a462c80131141008e4998161046a08c444a891712ba008c092895512ad22560b088c104d2225465288e511660cdc12c48a192e2328244ac16112661a8465782350466225462c807712da228413088b2912b095c499889502c124ce0b086a1195e32540088c59117a23b4499826907d20fec1fb83f1128f00744a38ca0926732540088c59117a008c11a895712ba24cc4aac30912a924ce3508933195d25de358893892e3104c094823e84d308d41198273007a01dc62c4161800208d41178231046623fc4c6899f11ca008c46089c3137609a41aa8c9902c216542258cb3086a00040018235045e13a406180e91921248627480e891db000c117823106ee06940e08c9c804723940008337004609cc8a14023800208cc117833702ee326447688e500460a1400e8c59232e3252011c001046608bc19b817719321a8465783f707e20fec1f48ca1004631640088c9512da267c490815b139a05a44e5812b047d25b6093841280471a8465783e907f60fdc1f88ca10076) (q (ReplayFast.packedGroup 6 0x58611989c9046229141178aab044a0f8c8b79213238204045e886310b92049c43a81fb0315042690980590b9a0ee2080c76b01c618dc3fa40fd846a257c17682f115ee1bac5ea40a781be08d4117822510e204040d28391125a029c33f86790b9217342e78ac3156e2b2407e810902c221dc17682f114f217c45634161845e0d6c3b98a96821308bc464876b0cb103f61178231076a0eec54e878d0379029e1178101034a08d4496839110e2037c112823101fa29e401e82ed06be07840de83dd158e206429e8161076a2a743c68ac90daa029c4198108814f0d7c176803d045e08c41f883fb0112022c0e684a5031e0afc41f823710b2029a0b0c35f05da00f41f1816100b20e3a1eec235045e24b4112869f07f61d8439483e1157a03b4548853109920edc624863283c321c41af8235045e069449682ed007a0e44112869f07f6204c1dd816110ee0f8c0e688d700b2042433b853d100e2b1c38a876081fb08bc08081a5046a24b443880df044a08c40f080fd07ba0d5c1b1835b153a2b2454b86eb158e14f43c681bd0f262b1432b880511aa22143b688f081fb04040d2822f11c2037c11880fd076e0ed41dd8a91153a06f42118acb045e1e3429b8ac889870fec1f482d6884709841fb83f10d2a0fec3fe87d10bd20a6c3cb90fe87c31a7c1fd872b0ec103f608081a503c208d4117892d01be089411883f10d3e1a541fd80fd05c60bc45488ac708461d842f887150e5a1cac55b8abd037a1fac29d865b0ffa201c4788abe81fb04040d2822f01fa2a5c4388235125a08940f0839107c220f41f180590772130c43b888d11921b8c3bc8ac30c62040a07ec225020206940f0839107c220f4438812501fa063a081c127020610442b946e382020e440d280df045e23c432cc7f5159517c634f83fb0dda45c21dcc03f0a76063c1c7c1cd021107861178819102e2b1c3758ac881fb08bc08081a5046a24b4470887107e21a7c34a83fb007e2adc07e8819102a2b1c2008aca81fb040411781a510e208d4496803f156e00ec09288e10722037c34d822504621a7c34a887707c62234261810301fa0784561840f082e375424784dd0dce1b8c18dc7010d5d078634f86950c62078404484e7081615ca080c87107ee08d4117822504620fec11989ff123e0ee40808a67071e1db43b58a31029a29741c6835b025217246258161141a1bac53182f107c220f4899818f063600ec01f82370e8a293a0b0c03d05da05840c7438f87e208c40808a67045e27fc1dc8235123e21c434f83fb14ca0d8c2e785f122e2298c178853d0cb20e3c1c68a1914621f24506803d0daa1ebc45b832b240a0afc04481088f930fc41fd87508cb308c411a891f05e2173c1b18817044a21dc45d884e8c5f36fc6da874b1b7517c61188a65102e1a541f887fd045e27fc1dc8235123e2374112869f07f61b4425e86b10f5e1d8445d8a6305e221dc1c7838d143228c42f487eb0d521d4437945e98fa205b2080c22f046227fc1dc88710726040453283630b9e20541188235123e037c11782250d3e17a436887af115e22ec465887705d20b8c1788a191452298c5dd872b0e2a200c0de45e9902a08c411a891f044a1a7c1fd91710fde298a1bcc3130f321592080c393102a1fb4117823113fe0ee411a891f10e2037c112869f07f604043f381bd1c3a0de48b88e1514c61d2c1788803119e235c8e088770fea0d6c3178a310ee629721bcc0df1c3a08c411a891f045e27fc1bc8a630e0a1c1c07e8a190b3a323401f803d149e1bbc506459d846a1a7c34a82330b3a17a4377847f21e201ba2f4c23507e20fec119807700e20a544ad459d804a009c67c81f71a810de61188235123e08cc37586e9141a0cee03b803d191904061c98815045e08c44ff83b9046a247c43880df044a1a7c1fd82330f1a1e2c51b817b02aa0d5c6a0880b0ec2298c178886b10ce0cea06fc22f046208cc06f83790f1a1e2c0bd81010b3a21c42f481a514c228dc0ad8d2c8bd308bc119817b153a2b140ac8d2c8b3b08bc119869507e21ef43fe8235044a08c434f83fb1556257c5ec8a4513922f4c5d288150c6e0e7c2e1865906ae0ef43d9917117aa0bc429e887482031ef434683e9101e1a541f887fd045e089411985e90bee17c43e487c101aa205408081a713162b9455485c3113222442ce4101902a08bc119817b046a089411889f3122a28cc521815506ae0ef42e1859d1a76224c44787f1108621ac439810103191f2611782310f910de606f869507e21ef43fe822f04620de44e287c9835606a43e48a04938b1ef434683e9101e08d4118899d138a262c0d389150a7a14c45238729147d27163e085cf06c61a541f887bd0ffa035440a85f10bd2270e112883a938308d4117892705e22ab24cec22f04622abc0d38a4881ab08bc11880d4931708d411789270a7a14c4556872915491f0611782310466262c0d3899c86f31ef434a83f10ffa08d411782250d3e0fec11987c122e2270c1bc8aab12be2f644e48bd717aa20543d6c39f06c6173c17887ad1056210c43b81fd03f20dee02f81cd03150de611a822f044a0de41bd8871034a2b24565892d13822b1a4e1c235044a08c41198a4514ce299448f899314c60de41bd89c1902a0d8c2e787ef85e22ed23d6c8bb0f591f063de868d07d2037c407869507e2) (ReplayFast.packedGroup 6 0xada0c5c5cf045e08c44f988df0d1a0fa4407879502121c043f486af0eee1dd4549884f154e04948dd41098d1a1a7c28f85b11be5041e071822f014e193c55280fd1382193455487c101b226742e78363046a249c11889f311be1a3434f83e90da2041c40787af11720424550843b17f2056e380816c820f1b44071822f014e1f0406c899d0b9e0d8c11889f30c5a237c06f818f01aa0e7c0d240fd8d3e0fec394876081b3040411780e3014e08c408380d901fa19343288aa90f1606f2080c22f01c6237c06f82310d3e0fec40c8813102a315c55681bd02022ac206cc22f01c608c44f980a70f8217242e185cd154e2aa4550878b037a040c4e080d90ee61e4c3b58a93153203541cc812506b60efc4f240d9845e08d4493823113e61a7c34a8089011a036455141038d3e0fec0814107845e08d4493869f07f614f429d8aad1542040e374917081fb029c117823101c627cc3168235124e1f04112869f07f6221444b8683118e441c44f882b108603f455691710dd61ba453a8aa105da0d7c1dc40fd814e08bc11880e313e618b411a89270f82037c178822f046a249c11889f3112a2ac43b5876d154e2a4c1ad83970772040a071c0a70f8208d4117822504620fc434a8233034e194c48a80fd037a204c0838a470a7a038c3fe87eb0e02056c4ce876b0eda2904517814d0c4e172409488971a26227c2fa857082b71a541f880e30ffa03f43f587010d4a1aa411a8231014e069c48a8107148e14f411781bd1026194c3e0869f06c6173c0dd81cf0da628ec0ad8231014e069c083818b148d073e1128df70f5e179c26041bb8f4e08d41188915148e14f4112869f0d2a1b4437887af117222140adc6290c4e28f485e8a4081c7038c11a8231014e069c48a8107148e14f411780fd037a204c32987c101be089406a87e70c56387471087070e0a1d2c5088a3d1c2a056c3e1899c82b708d411889150b3a323401f803d14761bbc50440e3846a08c405381a7122a041c523853d045e03f40de881301c6194c3e080df044a0fc434a8715100e23540b087fd01aa18ac44285cf02b626720b0c6fd0fd5056e46791c111aa0894118862b0fea22141cc85c9145e1dcc5204107845e08c407e81bd01c608d405381a7122a236c32987c101be1a7c1fd82330ec245c438a86d1031e201c3f388d122aa041c4ce86eb0dd20cec504410786c6173c3d740fd846a08c405381a7122a236c06f822f0d3e0fec07e8a470ec245c41f08729144203b406084bd19f103f60718231014e069c3e080df045e08cc07e815b020e26743c6878b146605ec0aa880b1a81041e38a82350462069c48a8a21018214f417888190ca61f0411285cf020e2214439885f115a480416482ef10ae1b540aa825c820f08c446d869b046a08bc1f8869f0d2a18ac31385e5149629043fe818f0fa2041c363873501da33bc67686d30b02121451d415b814e069c11880fd144208d448a86530f821a341f4880f02c226742e7818b0c56292c3e88107109e1e543cb88af148628cc900815b10ad03f607180a70ca6069c3e0868d04620fec1f480fd101e05844ce85cf031618ac52587d1020e213c3ca84cd0f2e22bc52180bf146648040ad82108317029c3e085cf06c608d411881a7122a14f440c8653138505861f48231034e1f041fb822f07e20fec119878d0f1628cc0bd81551a7634fc3a587b317ed03f611a8231034e245429e88190ca61f0411287150e621cdc39d8a3f0186041c07e899d0f1a1e2c5198a4302aa170c0dd40fd8b9e03f2083c23111b618ac3138a4b087e290207ec2350462245429e82f110321a6c112869f110a21cc34188ad21fa20ac17784fd020e1b44369842f0076123451d40e3846a08c405381a7122a1f0406f822f07be0f140fe81f907820ef40de8a2114660f843c68a47133a14f4430803d1412098412c84c31016365a053c22f0462029c555818b17aa038c1e283c1037a0f845b440e38462029c522822f1556239c34f83fb03162f543b09171031e038c1cf86370e2a08cc4e480fd17ae173c1b18161046a257c06f8225039e06f432f880711aa235c44288770a620b8c5e5872d16d1073e34f83fb0ec208d44af822f155608941f0872916d22f2c171865d0a6221d20d2c8b10f5d063e1f88695097a1ff20c5c233014e272407e8bd70b9e0d8c0b08231148a08d44af822f155608941f8869507f60bc429e87ad01c61ff40c7818b072e0e6c0e781d3173a2cbc8e9803d0ea22bda0c7c8e70466272411a895f045e2aac11883c503fa07e41e083bd037a21845b48ba50bd200ec01e885115ed062e0c7853d05e221d41f181d103aa0164909805f03ee062a0c7c2f1040207fc0fd83e300b2484c1bd40fd82c2029c11989c9046208d44af822f1556037c0c780fd06be0d5c1ad8af7174a2e74375878d17aa06f429e865f046627241188a45045e2aac11287730eda2f4407186310b9230620b0c0a711ce08bc55580df04621a7c1fd88191026205462b8bd5037a038c080c7d10ec245c439387f281fb029c0d2818f01fa08cc4e48231148a08d44af822f1556037c11283e322de484c8e0816115ee00f4228810117a1058605381a5031e03f411a895f01be1bac0b0853d17a906961178aab04620f141de81bd0f1a2e920c7c231014e29141178aab072e0e7c5ce876d01c5))) (q (ReplayFast.packedGroup 6 0x197e22a865d8ad6104a1eac3d5043d196e2fa855a85db0bb4208465988aa2dba32bc455047a14e438486dc8ca3115429c84b501ca12ba319c56b0b3618cc21c464f8b3610da326c59b08a118ce27484b30bc6156a0ccc199033a177c03946318ba2164a317c6850d1e16f2315c0b3016e19240f7462980b645cc34d85bc8c4f198c61945f180fe0ef404e84ff095d17b625c80bc8bd314fc26e45e587160c4a2e6c4b3095e198431d86228b93142c1de45c387520ada2e0c231046a02ca2d5c34f04d5132635184c88b3b0d448d241eb83d602ea2cbc4b90e9d15ce25c83c487af0f5c3cf43bd89a20ef229ec6a30b420acc2b04537896625dc2d544fd90161f8a27dc02904dd0ebe05a83af016d05261198231029113961eb880e899b1d642a386f88993202c3cf44c38a1a12cc4ca84ae89830d3418744a58dca1e8a24fc03508e2169c22544658c721904258445188aa10da211c017029d100603f850107e7134425743e3801e437a1f0c61706f60e061c084b287bf18e404e43dd8bc615921ecc02b08ea112a1e2c5f5092d0f0e218849887831ee437c43bf88ae104a1dec4d701390eee38584b2877305248928150876f12d41dac44f082109fe360827e84c701f413140e38026038a1cfc6c710610e5e35c85c08727119c37d41fd8a7e07f2032c00f00c9035635f80d4814f1afc05341db8d72076a14fc6b7003e16448b3429d853e0fd414e43918dfa228a175c01705d50e3e03f86e0871b0da4232428b8d7e0a2a1bdc70109f50d8e35a8754855f00ac15741e1806607820ddc3cd03750d6e1d789ac86b3020c35043578d8221ba19dc3d90ce50cc6367859680db177c03642f18d7630aa177c64b06b10bb625a84ae85c7117420942c986e2067215fc4b90a7109661d882118c861ff2100c405228107fe35c8331049d07f62a08b8083c31b3462241d586a20c3a0e8c2f305a9073e17a83cf04c20b520dec6a90d46133c2148541095d06ee3ef81ab8cca203a0d4c69b07ee1a7c1fd82a109ca12320d2c6cb09c9063e36687a2831701fc25841618d7a2c820acc4ef093104a611a822f157a25d40608b7c821316c42b241078a2a2572081c34f062501661178231038a01646a541018d3e1a54203840309b903f6405816081c708c411a80690d361a7c11986a1004a019403782950909008e243802281bf0a5412840d98d72166206ac6b10f661bc2053c6b10f661bca02fc4f309290166117823107e21a5406f80a701aa06ac0d480e300b21c5402f81bd02c20eec3fe8807140a233c31583931619017e05380d5035606a402f805901c608c411a822f12160364500853d1032037c11283f10d2a202c3fe8a050c560e4c60c4059845e08c405380d5035606a406c8a0111b208cc4c180590d5203f43ca816d0f2e05ec4fe89f102b234fc69d874b1a6d03f602c86a90462029c06a81ab046a08bc0d4890b01b2280417888190466260c06f822507e21a540de87eb07761ff470e8e21140a1d2c31583930fea385446486c310ee365c1af835704b9017e118822f0466260c2e185cf13fa1e2c501405981c608c405380d5035608d411781a912160364500853d05e22064119898301be089402c8a050c560e4c3fa88c7110a17242e185cf13f627f450187730f1627bc0de835b093d01660718231014e03540d58235045e06a448580d9140214f440c82331306089402c876d0ef2280c4fd83630b9e189c44c91550f5e1b4431740598d2a0fc43fe80e30462029c06a81ab046a08bc0d4890b01b2280417888190466260c06f82250d3e0fec1f489ef071a0d6c07e81bd0fd60eec38083e310ee016446b88070e3227b416d80bf00be022427182bb13ee023c25240fd846208bc4f7869507e21ff411a890b0a7a23641198983044a1f44357843f0ed227ec0a68a030c4e04a468d87cf0e96347a071c0a701aa06ac118822f0352236434683e90c9a19442f785ed0c9e27f40de89f901c6203c3cc879502121c0435787e90eee0c32071c231014e03540d481ab045e193c4fc8651037a236434a873501c60e4c1c68a0513de1ddc1f940e381aa029c0d581a9045e08c432881bd0c9e27e439d89ed076e1c5411989830c9a27f43c58a0306c608d448580d9140214f417880df044a441436989f50876202c2198dee81b3029c06a81a9035608bc118869f07f61d8406c86510c9e06f439489f881b3029c06a81ab0352038c06c822f0462236434f83fb0ec245c40c78a05072618ac40a80df044a3062071c22f046608c44c185cd0b9e27d40818a0281b3035411780a7035606a411888d90d3e0fec3b09171031e28141c988150e2a08d448582331306037c11286770a6214ec4fc89f501fa1cb408181bd13da280c1dd82e306c62eba06ac0a701be08d4117822504620fc434f869507f61f0407188df13e6249c08080d9133a0d8c08386770a7a14c429d8aad154a2a843b080fd0e5a100438a81bd151203541e182e3073e2eba083c22f01c6029c3e0823113e603644ce85cf020218b41128107037a194444288b9109d041e05387c101b226742e78363020208bc11880e313e618b4112883b014e03644ce822f0462038c4f9862d11be1f0406f83f10d2a0fec32685ef0bda193c5548aa501fa2ab4083818b0e5e1cd440587fd1c3a385406a87070daa12943578a75048a) (q (ReplayFast.packedGroup 6 0xfc434f83e909421c0402c894b84c60e2a494c1012279122654584891296031c4944489846a08bc2444a4b87e20fec15b42d38d1a08d4117869f005e039c07482d30a3d29262f1837700b1291e07380ed0062147a02fca471bd6017c6724a47962e2ffc67a458f8b12163c04e4787806a1e1a522c2fb0541290e0128c3094830f341c54a3f8fae1dfa51ec691091928ee35986f6946f164435b87828baf0cac35c8782833b175c0ce42bd869e0af456e45ab8d9a16aa51ac32b15b928ce27b8720873f09bc17a8270859b00dc166826d06060e7a518c82113f61ff2517c3a7071528a61b6830e8baf175c2ee85609447174c84640df8d6a037a510c5d10c86027250fc07d00fe189210ec3d102fa087250ec02d02f9286601381769423101c8ea49c385ee1d0a128c6bb04a102a62a580a907de0472054c0a9138528362fa81ae935b0cac4d64a0b85f6309a0aec15d14130d44695415d866e0572503c46d053d28162ca8560940701fc1054a01861215942b18145038a071c040817293ff1e5c68349fd875619124fdc57d0ac527d60b5800c937317d44dc41eb80fe170404e83bd03d521063558009108127ce1a1831f061d27c6187831106ce04e24f7c6b10b0a219a4f6c6390cca02724f2c2cd051209aa4f1c02122fd22362d685648bef17dc80f8f950bf240522fbc88d0bee17cc7c9488d911a3e5a4c5c4651315150e2a1872d1849277e18e89d586860c3a4e9c63b0c49093e195824e93a30d443d249cd893a16d41a881d50cce04fc0bd424f8d72093a4e5c34f0d9a1e924e4c035098525864b08622938f0d041b68176938b07041e88312843f039c10f80ea8c97192c0f849c38c9207c24e0c00106560c3c4d6c397062125c613b8971009526762b080010d6e1c2a4cac0b50a8a035c19c43818d520e04258498b8ba214da27ec6fd09f925d631c85d10cc20272385c70b22cd257e25d84968e1710b4385856292b7198c04e493982fa199c2ee867101391eae8b384290ba21eaa496c46f176e1bc2493c4d50851247e81782c71fe1050636087f281c303840e440ad815a0504400486f8d7e21ba428c07d10a1172603e85c891b31ac446c44ad8a8212b213fc03504fd0c6e203831a8d3300a434c43bb81060eea1f0c70107c1038e03f80e283bb1ac40ee48b98d6222e241ec701107911ce36584728f931b043e44065804a019248ac01514b5204e04288128e4f0214393449f8d82127a200c6ff08010f6636083d8873b1b2c1ce436180660d82478c00f0216009403945f1880e00c461845c98be2184c2e4447188e20822438c6b110e117c62e486070be1239e20290c891c301fc26143b185f60ec415d481b87221d1c2a4881a91bf14348cd48238d6a208a46ec4070d8613ee38087f2851b1b0c14684fa91b710145c848d98d7e0d5c23a886e8df7004437d48d78f6614ba439c0830a1e00c44394895880e482a449c893112923562aa84368787104c1e1855a912b10d444a825a90271c0440947278e021c9a32dc59b078a196c206864e91a30c54133480783ee201a467c573202120ee3a5883a919708a4115812e82bb089c115815c9193035437b85491175231e06a86f711770c0c3b048238d86208a45cc7b30ef922de2b9903891630cdc43a45998dfe1662457c4ed0dc122b6276813a914713cc37042938656228412a829305620e141a59128913309cc49c4897a1ba3b6a44ac2731809224e3a4871e912312ec753488d8bea406a442c66b101d21de3d988670efe190c2c9487583ee058a439c44907761132438c6a90f661e743e8877e8d431a843ce486f8f66035437b830316e521ae3d9879e895b1a4434485470c4612b23dfc76720351a6634c87be90cf1ecc3c143bb86b2143c1dd883490c30cac12a40d381a6094a42fc7671fdd21663b38fe490af1ecc12a82598f0609643bf47f98f061dfc3fc859290a30ef404e860709591efe3df8b97050a14d4137825305e60f3c077805a909f1ecc3ce482397620a1c129882304a120fe07780428c8f191c27348038e02200a261c6ff098520f637e90449077131c3884833a3c6157a418c5b1034920ae13c8c5e819b0b1c066481d889e478a40cc68909b9205685b90768a331464283809c9027187425848078302057a402c10b0169200e2e486110c0a17c22e4c4b30b9212c2239c5a508e6112a3fac3cf05a91f3e25987cf095d1fc63588ff88fdf1ac481b46a18d421e8a3e7c49b0bd61c2c0d247c988e21f0e2d2844a8f83116c0c1827b00951ee613d825a8f6312fc1e247af860a0c0c039476589de1b8233cc3910cf21d743b247ad8d6e3bca3d3c4ef08a51e5e114822b02591dde35c8fc48eeb1ac4828476d8d62420a3b5c6b11f851da635b8ebe843f19c410f475589d21ec23a9c1cd0ea3131c15580988e8b131c20a4737898e104239ac6b91d391cc626385388e573fec1558e9e8e5313dc16384528e4f1874259470984ee08fa37dc0f300e51be62cd86f389ee10e236fc7a70dbd03e620a80f908711bb608580b28dd709b4138836705451b9e22b864e8caf09f432b46e588ae1972371c45b08691b862fa849885930b2403946d5833201ba369c45708691a861a587528d0715ac171467f88b6193a33cc6a50d46202c40e83908cef13a409d467388b609f48cb42eda2e21d02072c0e505d9) (ReplayFast.packedGroup 6 0x5ec2dd817703aa0fec1f482d5000e092c0808c77087213a44748860820308cc11784cb066e05ec2dd8da306c22964119822f09960cdc50c817b0b7605dc0ea83fb07d20b54003824b0f0e10e421b84e909ee113c080845b11d20744708478799ca10dc62e844f1276115c0e88ce089970d8452c822f04660d440ea80d30f0e28642658cdc91d31a7c1fd86ff0d8a12bc3a0884522e1132e1fd83e905aa001c125869b07e21a7c4a18487091a1afc499891d0dfe129c15d88e909e2132c663494387f60fa416a894302021adc214895709361b1447484cb1b7d23a611a822f11d1255e20386af094210a20e8c6bf0d6624742144101800e092c203810103a2129c0b64943846a08bc4ab8b6301822a6a080c3f107f604040e889bd0d7e247415d84f0923b1284422424b880e1a6c11a82310d3e01a419c85c10142121c525849b0942092c67081010d5e1afc0e84911923a250c048896a89e308d41178231122213c452e8b250116289252ec0c1018a2ae252cc68d0d2a2964310859d0c3d296e2f18497093213a44884a59845e2732107c69b0d3e10bc10740a1846a08c42e080a10169083e243820e91db08d411988ec94af00f405c49f9846208cc2c18680929310842b1486190c2317249dcc5d08b633ba430c4f71911093e04281c08493007c89f4247807a093c12491170d2a0fc43fe8a3507ee0fec4308013048e22ce0ee82a090c300f443046298d8a1e7c39186f0849324ec01e83f707e20fec1f48005080a0024204825501a618a44a488b304912526346822f04621a548ce910f0c420c2402c493b807a000c43040d3845e08cc0694911846a08bc4a489f91222024449280c71275244611a822f04622444063890a93f308bc118808f018602344f54949928202344a44941846a08c44a08091123526f61fb83f107f60fa462c8cb308ae32c23cec7730f3900f601e8a35149522ce346822f04621a5400584090c3e070a377c08103850a1e6748c7b15ce32d2122cc7b0306344a0e8c9f9110e371a02fc2870d8609aa01ec245137a00f402f800b07e20fec88b824900fa0aea01ec03d0d1a1a7c1fd83e90d461a94377917103a11bbe02f83f107f61bba122c05f14961ad4005803d11661af412286ae83a30744290874093f3221c6e6845b18e526f602f803d1167001c459822f046626f40bc89f90b2a361c4f38d82937b26f44594a5194ae37645288dea94af13bc27b8dfe937b0fec1f482d70d1a1a7c28f822f046636a46df8da31a5a13bc26589bd151a289e0ab843893f308bc1198177066e230686e8dbe916708d4117868d0d3e147c1fd83e905ae1ce60768cdc848b1a341f8869507f61bf415d8a1f1295017e1178233048a017c01680d386a205da02fcd7b1b52292c1f883fb01a6017c2f18497096a22cc15d405f848a0094004800100be292c1fb822f04620fec0e182490dfa230435e82a11141034e01e824500be292c1fb8235045e08c41f883fb07d2039c07482c10e721ccc4fc80590386092446086a7000a102431480d30612443a4fcc68d0d2a289c4fc8620944f08bc11881c1048627e620488c0929308bc1188a27018227e2122c03d149608d41188da91b4633741228019016a12d458b48ed804e01c2122c3f107f60aea02fca4b07e20fec15d8019046a08c405a84b50d1a1a7c01e851f1096017c6d4403d91da092401e8a4b129209146df894f880a44524a4ca4b07e20fec15d80191141092634683f10d2a0fa412448ed94961a6c3468235045e08c41f8869f07f60aec00c807d016a098c25a85e3092e36a2474cb651292030c54341a9846a08bc28d88ec807b0fc41fd81a9007a1bbe03d82ba84930e2c3128058807b00f466e41a9807a06a41fd83e90e2a0b5c11a822f01ce33720d4c03119b900f61fd83e90e2a0b5c525868d0d3e02fc29286ef035200f402c8129071223a4124403d8d1a08bc11886950486188453781c1000e00f20d4c6cb149616c4222844d000e0004015894f03522282377c6cb0d1a1a7c38a80bf0a4a1014525822f04621a541f4880f14ae16c4222844d0f4a1e742b28007000200ac31288c103821a9418482530dde06a252bc3e90d1a1c5434f80bf0a4a0fec16b86950c3e04a46d48daf0be6370a460ca4b07e20fec35782bb0d7623024a7c3f107f611ac46082ba8493132c12f8d871b1617d46a242438d1a1a5431083890c3d00f6525823504660924121806f0079132e1fb83f107f60fa4265403d8d1a1a7c38a80bf0a4a0fec1f482d707ee0fc46d48c6f225a13cc163803c89970b1c896403d846a08cc4de894f007a2b82094c235045e132c0944a5189da13cc6724a4f94720752521c69f0d2a1372494c55708291a2e13e827b1ac519d6346869f0d821af4293448987e20fec05082ba820308d4117848881c71df43c7856081b3101c52140af8a2a0b5a050c40b054a12d405780a1149623040808a4f12520364345840b1182186430b80e3001a178c0138dbb1a96370c66e8d2d0cea06ca345c68b14a1036620588c101c612cc346869f001a00ac06c85269253292c49480a1081623045278101015e0fdc1fd86b9114213e4150494b80b21a6c346822f07e21a7c1f4894a94a30fdc1f883fb07d236bc5778d0a9253292c050840b1182293c35c8928910f221c64184571bc9293e34d868d045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c244868d03d6008c1ac84b50822113c20a85c10002218405c87c5020a345c66786c103ee112402084e9007e0322082c44f10c2060c02081f7020901062278861046a08bc119815f11ee1654020844b0662265c3608652820b159c0fd83590142041467785630d82126c22440b9814212d40fd869b1b3a1224346869f0d2a139c0f5807f0202008c1ac84150ace21846308c5d0ad607dc05c8c7f024e083e502815e804707ec20380a11b3a122425a869b0d1a1a7c34a84e7011201fc0f581010b82008c443856d041e105463085670ad614c463f456d9b3a07ec20380a1096a344420a85670ad6377c298c563094205b206fc01301bd0dee20384f883d7005c0f540bd8d8202f2174c235045e009407341fb948602820efc22f04621a2a0d8c22f0462070a0a6c1f901ba023409ec09111f502860508d9c81bb08d4118823303f2261c04788f48173077c43040a181720fec1f880a10112218406e81f70576061206ec1b1027a204c6a540b9827a02e40418cdc817306c409e8701046a08bc1fd83e904660dec25784e9017233b41ac84cb1bbe10d4227845708aa31fc702802500ee037407340b9827a02e41ac8cdc8173218405c859b1b4502e609e81b10e0212c42f184af09d210e42ad82310466159c2b5814d1a210286654813d046a08c41f883fb017201fc05082b6827b20b409e869d046208cc20a8567029b0cb40a6413d8d3a04f40d881fb1a9608bc11882ac830b061449241f9846208cc0fc898e855b02048ce41fb9a1206c409e8cdd1a9636a46dd803d07f60fa48568af114a610442b384e909de113c60384f11bbe17ac16a41f9846a08cc4da808b1201077e0fb81ad149206ba0c2c235045e08c40c289f7011624aa0c2c235045e08c4048808f121504f6416822f046200f40c2813d1b5236ec6b384bb0556077c24b4185807a21841178225046208cc6278da91a1236ec25d81cd0e8a284c4fb8095131e15b42b7849505d20ab40fd81f90a6206120d8cd9d036217940d1868d046a08c41f8869507d232a41c580b91296287c0508311054a28e46b345e5906e17946a54837836220b611a823114ae32a234ec4bb098e37ea349ccf90ece33b20d8c08903621a4c6d48d9d09761a742f181b11b52257c6ce469d9726158a349cda91b8636bc2f9891c836306c42f2c6ef1b861d9c6d741b19276132c0d883f107d2040e1c58102849f0e2c12744cb810620b20d8c93b0d2613a44748d9d1a960d6448685e30362132c34e8d83086a115c634801101b1132e49d869309d21794265825c8d27020c42544cb9b3a24ec486808911d2179441b8083046a08bc073802506b2178c0d888ed099631dc34982771ad917961f883e9066e179249dcd4b11d221841f883e90716337402c85e30365249611a822f04622a044f5808d124924de11a823112d22cfc0458a54926308c41198987011a26d2497cddf0dde3542486c3f107d20164095838a91d30ddc02c85e3049e23a43468695143e2434377891d9b3a32a44af8da8921b0ddc127805911d21a3434a8a1f06260cdc18883150bc621841fb83f107f60fa43128d9d0106352c6548cdd10ea06bc2ca81cd0ac2342c2b386931ace0904048841491d30ddc188832d1b3a0ddc18988e9069e35ea474c37711d20c4411a823107f602e405085c291d30ddc02c822f0462070434686950c4a0c4c19b8257046a08bc1fd83e911d20b5c46083591096039c27480251b4623b60b484349183230466e48e986ee01642f1886107ee0fc41fd83e90dfe12bc28a8d4b1a1632a466e8855839a06be0fb81ae849f0164346822f04621a54311824f0c3d106e008841a80f309cc03c4101801e21540804861815e34b2377c22f04621bba42ac4890b81028600c80a0908b18640954787807a456a377c6190d1702140e1465387ee08d41fd823305420a6c015801300e118fe11a8233002a11fc038462d880a050226fc5830ac10d8634d869f091a24cc24342e1807e04ba161c31503a9008e044869b0d3e006c011420d8b0a15820d3c767191906260009166820308d4118800f0169034e25a83c4815f02bc00380d2815f02bc080803d01a600042e08ca8815f02bc01680d2825708bc11886ee815f337426f863f020200f4057815307ee08d4117822504620fc41fd83e904660d8416a8299189e44b46378d6704ee03d449b890d11f2248c498892f0c5a0e6c0d3865305c20b0c095820d0312215226fc4df0c7e0fdc11a83fb0466009c00a88ed00de11fc1b0829a89bf0224080803d0d3e1a541fd83e909be0d8416a8cdd09e213a46ce8da90976125233ac56b0e8918fe19581d4899734440e68cb284cb1af48864101815e01641fb822f04620fc41fd83e9080e04041b080d3000e000401381c307161c0425884b304ca0a8445084ca83a307443458d8e8997034c00380af00b20fa41f8822f0462070c1c58701006a1a7c08084b30d1a149c362869f01a6001c00080af00b20fa41f8822f0462070c1c5870109621a5452585c115a6139a132c67504ca18fc42242658cea0992125c58109cd074613b827b1ae1040611a822f07f60fa4016808303ae03a428a836105ad02be11a822f07f60fa41b08a59020200b404181d7015e03a2080c22f046604042ca835102f50406080800101a504061b08a59046608bc26583371432) (ReplayFast.packedGroup 6 0xa8411a822f04620fc408182b5034d06a61198023046a245405c83f7045e08c41f8869f07f600040108b23038607041518103056a1d8c0dd81a7924629cc53e89e914f60ba45384105804600dc5ab810511be0d6436780370466008c11a891508060fec1f482db0b8e1baa082c1a5066200dc346869f020a069c2924105834a008c5ab86cf048d03062ca868d0d3e06a4060803d020a149436382ed04c6091e1238733049d091e01b86c70466008c11a891507f61bac35d824684c700f41fd83e905aa098a176c0b9004608d4118869f0d2a1acc2358b230002456c271842884c708cc0118235122a02e41fb823107f60a84092915b04a2040c121c98511f226a44d58997011622d2092c023017208bc11880010896070c0e0841d0ac2090a082c03d0466008c11a89150b2a02e4117823107f60fa40d282d50386098c5f08561024a0ab40828001083a111a156c6c12201041601183f7046a08bc11883fb04660a841288103130a23e44d489a10209098e11782310172070412181c2818306a42ca80b9045e08c409580c103810596351843d085104ae011869f07f60fa4363850d0dfe11140d2846b05aa0bb2060c0b90dde08c411a81a9046608bc1fd83e905b6098c30e812b130623d44c480c10d2504ae0dd83fb07d20b6c0118231046a01a411783f10d3e08cc0b282bb0ec20ab409589a51332266c4d382e981161c6466342ad8d3e0fec3b082350466241447d890911fa241c38c87071c3104ae1f88023046208d403483fb05760fa416d82330256022c4d980c119b9098e0118231046a01a411783f107f608cc48189a3132626fc15d80c1020a26da124c6b30d8211ac222849b0851018e35d8062835308d411780310b2a0fec0d480e706b20fa416b81a7066107460458058834f02e401184030d1a08bc1188695233a463c0e1861f083a158202cc499196900fe05c81a3007e01644978231010a08bc8ce88aa80b302e401f80850dde008c11a88610466245409581a700b2060c05c822f046246746d78023046208cc2ad87670ace1a0469041a7817208bc1188c7f233a069a095c0b9010a1bbc0118231046a01a41fb822f07e20fec1f48bc3233a222a02cc0b90dde02141ac812b01ea0162095c0b9045e08c48ce869280b308d411980b91206187402c81298ece370a02cc0b90dde36ba01fc03f017208bc11882ad007e008c118823300b204a40958d111bbe007c20c814a8257008c09581d1039f1adc4a7412b804608cc1188248825302e401189f917c216c4688405990c200fc05c8023046a08bc1188233233a0e248d2800700fa016419b8b15025224546374129807a008c6ec8ce5196631dc31f87c7039e296a092c0230d1a1a5400d8a1f0b8104160458c90807f368c01f80a3004500fe05c868d0d2a187c0958125015e1a3434d81050b7a1a5430f8693046a08cc481822f1346008c48a88610d1a0fdc34f83fb040a080c06180c113ae26fc21d8525139e1c54396873b13b6277488588d3115221a44a886d1135e00fc15141258d1a1a5430f80b9045e08c40e18003024a17f42b3855b1b5d049634686950c3e08cc0118235015e1a6c08285bd122a08bc05c812b0462070c0038861048a1f34599812502521a4a092c3f707f60fa416d82d5007e0d3c1519142820b1a3434a861f04662764430822f158a05545d9823114c208d44bc805901721a6c346869f0612098c0828b9f007a04945a8808b1929036600a80d8849f2b4c01141d19a3e333c36c8d12820707446418c6704f231a2071c6c1164102e608180b90046038c020c6a516fe16042b187e10faa010418940e38172008c895802301722dfc08180b90aba008c35b8ad301c61e6c3ec8312824f0aac57640b99a9636bc0818023024e1c0405c81698d8a2b4a05cc103024e05a405c802303f71c040a4c6cd15a502e60118701126621841fd83e902920c6c3658dbf05ae35ec6d180b90e5233720a4c023046208d403480230d7636d46548d7b1ace052441441698046040c093870112662b4c4308235045e0fec1f486cd0d960b5c0b48d7b1b46166c21c872909d21ce20b4c02310c208d41198e111bd6166c3278439089e116c2748c89096600540038070824f040c3468235045e1a7c34a83fb07d218840fd81690d9a1b2c16b851f01da049c6d441fb804607ae20186b7222d05a66d485f50f9a016401180af0d361a341fb8235045e0fec1f48233024e212c076800705ae0d3c137830f02d216f448a8b3322c505a601189cb0fba2b4a093c86100b20ddc2fa81b319b9040e1f883e9049e008c89583f107d2040c1f4868d0046100c09386950c4a166440783f107f60e2c16b8313066e35ec0b488c1010602e4253884a82d30c4436585b10f3a15820a4c2ab1b75049e35b8022820b008c00f8148820316c446f40b9804608d411780ed01060ba4073849b00020d8421440a38b622dfa050c68d046a08bc34f8a4680831e4c3be403f80461aec20186c50d5e1bfc1234023807e1b2c011403f83f600fc04280a11b3a122425a822f0462070c24d8041020217040008411089e11240b440418d2a1a7c27380a0807f07ec01184070142367424484b50d361a3434f869509ce01fc0f58101082a159c01f8cfd18ca15ac3e28d551ab21ac42b186c1014500fe6ce81fb0d2a1a7c05084e700fe)) (q (ReplayFast.packedGroup 6 0x206a253c5470919090e00f842922ce14fc12140b3809e02ca1cbc1c3072e071a251c27d047d127e2ca849b97ce104a249c0350891122613c823e88e3000423842358c3208d42b240c18b66030211ac6a50c32021411a40c5818a0122238c1e3132903062b28035018110ee21d830e887b0d440ea843b8ee21322210c5610bfe03fa20ec565046b08d42b14125824a16bc4e64419862223fc021422382ce088a1fdc80b0dfa1cfa172c70105c9014e2a78053023d0fde1e3830e87e30e143f583d306250fa6216888908490f862e9809c87bf002400588cc8047008c88f4305860a270a124c2491f190ef6352877c87370dd42f0911a872f0f2c111405780ae44721c9c6410a8e0272045c54b01150e067de903905563ab21b0d03720721d2c81d435f8a7e2ad21a6c271073e03bc189824f87420f2402d41478d8600cc1a686b1028e093c3574251897614e2123c021006e1b3c13684a313c609441e782468463160411843598a820272176c55d0f090ba679b827b1e750b9e13c8e3c8443141404e421d843a0882172c6050961092674c82ab1f45069682184bb205905fe00f8583049105e636781a512fa198c04e403d82f205fc2ee803c824b27342da808f037e1592067c6c1006a25ec06785b3024a127c33182b512fa180c04e42dd832205e216dc53f05a711dc21442b58ac2189c2b242b18b020922156c475005601ca0a5c01d02950a867d190ad1f310a4e3808872849309242b042878a8215341c8427f8802181404e4023804626b2131c0231381093e01188408493008c3854247804620fa122c0230f55090e011858e8477008c51042358046262a119c0230a6d08c6011899c845f008c1c04225804627b210dc023139108260118938840b008c2384203804617220fcc0230525077e011882283a3008c42841b980461f3a0d8c0230a3106a60118802834f008c1f0419f80460ef20c2c02311c1055e01184c282ab008c2c6414d80460ac20a5c023072d051e0118846827b008c36b412b80460e4a021c023008504a601182e4824b008c13f4107804608ea082c0230435040e011820881ff008c0dc40dd8046067a061c023028d0276011809c80b7008c02d40c180461a8c226866312fa158429e83de8173133c05c80a1800612ba048c023012202e459982ad000e028205cc467099e12bc2148007175102be01180310106111c050c975096502460018421095d023e1a88312811b020c083408b8156267a02cc0230d9618e42c985b112fa256c226403f86a2199a01ec3690341008e0118231046a00f4034808b017100f605c803f010a1a5401e869f09c500fe34a803d0d3e138c05c86ef1b5e00fc43080b9025219dc393403f817208bc118803f0bc6070a01ec02300b204ac0488c91007a028462e8015171500f667280b910c202bc34d868d19da16f42cd803d10261a4a01ec231007a33a4081813d092e023c0468a16812332a40958059017202bc34d868d07e20fec04886ef024a16f42f182bb007e21840c2813d0186289c082409190c21a3411a822504621a7c1fd83e9007a14840c280c109e208141018a5101860b5438a80dd02aa04f4048893f121e24f429586350f261e644a280ff102e173c55f8808812304f40c2886101ba055411a82250462024448c8959073609843c98799126a25bc4b9835f05ce205c8c14091846a08c4048834f122504f6430818501ba055c11a8231122104ae217803f0256178c092822f046202e40e28da90be60e246e1412b885e00fc2f1822f046202e40118daf0386000c5c540dd846a08cc0fc813d01b904960ef80b8820708bc11880b90bc6071467485f3071233e2050c0b90046218411a82330dde27e401e8ccf0306053202cc22f046202e404081c30142178c11a822f00b213a407682c1195200f411a8233030a0534430803f0172020421782d302aa097c6bd4059807a08d41198059030a040c0a6410583f2023c4984103807e289c43040c1846224dc4a0808f011a2852050c8610172020405085e3007e132c42584e9108a03042cd8dae818310e401f40a1836202e2045c01b0f0d00fe01f8da30b2a02e40118861046a08c411989150142000c03e8085007a030419881a509d2022c0ab8059030a12d420b814b09260912045c595018206942748331089e02e40508085007a01f41198023046a2454118808b11ea23ec02c80470122124c63d408b8172020404281a509d200f403e80590466008c11a89150d3e1a5404584e301b9022e046808b09260a1a060c0b90142021401e80230b2a001c591808100fa000c1198235122a0fdc11883fb07d20b54150825102061b2c22684e9048602e4042803d00fa218411a822f0462055c49189e903a229c2050c59510c203040ab8105025604941198023046a245405c868d045e08c434f83fb07d200f416b80a10a4a0ab40e181c10376069c00d81a8834f0fdc1fd82a107d20b5c05c8023046a08c48ad8251034d04960828233004608d448a80b907ee08bc11883fb07d21b1c461803d05aa0bb4150812504a2456c081892314e627a4538808b1922031402c412b8b2a0d640958359004608c411a806910c2055c11989150b2a02e411783fb07d20b740d482470492070a123c3fb07ee0a840118231046a01a405c822f038607040dd88a1034f1a7c1fd876307ee) (q (ReplayFast.packedGroup 6 0xf360188bc885db1a2437f82ec877b009403d810b043d098617a83cf04c20b5a1cfc0370d9e09b21adc613071d0d560f1915a81d703a41ea80ea867b000c158c6b70561026604c841503962592181c27704fa3d1206dc405080e036c29042ed8a22207a14dc30305350b9e7278fd104f63eba16dce4105ce38ea161c27704f2399214cc7d9104102b61d580ac83bf00840ef428d8d121a5c2de42858faa0ef2137c0ff0851091e267809c845b10ec88b422b8e02253449390e50a82105a09fc13f185d089e18987a30f421b140dd420f8f661a9435480d50dee0c0c14c4209869a0c3a05cc4ff017105f63d1879f079a2212077c39f04e203bc127417b8d6605fa0b2c325070d05760f183f8828b020c0d3403d8b6600d401e8560827f0ca4098c531061d04b605a84c5016d02c63ec82ec81570d3c8d2408b8a82153c0744079a2ce03542a4815480db1a8c3d18771061d019e22a849f08a1017623584751cb9011e35b8581084a25248b34045808e01142f58cda808b01b46368067194e01146d68409128d011e0368c6d02ba011c6cd808b08aa36cc1468d79089e01746d38067194e13a42778cdb218e01e4478408b808e366c21b8595008a126c6d6406b8bc620ca02ec06b1a5601742ca864a80bb05740228dad0452089c4b1805c80db011c6cd822b045a190a035c0471b3608ac116806b008a36b40338ca700fe10241f1406b8c8631b2033c0471b3608a41168db9098e0252031d0e509aa01fc026c6a5095d011e0228dad0b0201146d68047093a34aa023c0451b5a08ac113820e808b08ac0238d2b008a091a023c6271b36013400a802702ba08a411380471b4e284402ecd4921f606b2023c6271b36100c0268015008e36844dc8d4914d6336c27785ea809b01346bc86271b3608ac1168c6d00ba008428b405d80ba159c11582290c7e04bc683405d98da011c6d080450c4e366c21b844f08b6254c6d9404d809a35941aa911e809b00cc1aa86cd04de09cc2f04045808e36842cd8d2b008a00cc366805d04e601342f08d64809b01140238da10b3634ac366803300ba0d542ca828502c901161158d7900c631b40268d6504ee08b40224063808e36842cd8d2b0b2a08ac114815d11de341c161812c809b01340238da10b3634ac2ca86271b3608ac114822d06ba0bc42b3806302ba23bc683806d06b601ac4f1808b0862245c033898c81170574477835b004e1904114822d0116246c29f820881170574477835b045608a403380ab0a9605ec4c880db085501ae115822900d501b62ca815d008e36842cd8d2b11de341c2b386271b361aec115822914da01ae18a813080c701343138d9b06ba0bc435d80471b42166c695859500d601b40318a6d062a04fc0bd808b028a27fa045c22b045208b447a898d0a960c04218811f01b62642036cc6d0c4e366c1ae82f10c82008435d80471b42166c6958595045608a41168227011601b447a890b122e116c2188db312360b6c33885dd013901b615284b511e602c419e8ca715ce336a035c0471b42166c504404d82ba011c6d08d790b3634ac2ca86271b36013423f88ef02fa189c6cd8d07008e36842cd8d2b0bc2359435d847d08fe11e41158229045a1e5c09783150ace278c53683e900da01ac1ad88f48bc30b0c11f417d9a0e36cc3138d9b045608a413982791aca278c18a812c809b31b42278d79045608b40be804c88c300b44c0417d98da09dc6b28273008e36843138d9b13c60c543cb8d070b36178469541658bc205f423087a2808f189c6cd804708da059463645fd8dbe1e8a28bcd6504ee0112023c6cb008e34ac32585950896111401885fd19b5088628b82208c9708ac123c22702bd0596115822d089e11ac0268db304e609ec13e81651af1011e01a80470b7605740be4165848e3592023c5bb006a189c6cd804702ba0054236819312ce199c22386a30ce205940fe8b4f0c820272023c6530c4e366c63680470042006c3258d64808f35243138d9b080600d40068229044e1a2c653804719b617c43404047845608b4113810d09d2111c22780468d1708a4113807f0d0328346d346538c4e366c3298d650cc700840114653806a189c6cd8ae30c97329c114822d01260aac6dc464388ae011a31fc32d03a918d635f86b11131189e31a86271a0d18d62b588ca8c4f0574310c32d061d18163d482ba8bfb13a42f5c22d044e03222f2c6fd07221d1c17c87f48bc30ca40ea41c1878e0f440e0418f869e063a0d0c07b16f505de19e81770b5206822e7c40904c9075e34b885c821b03d4064406181060182082c07b0426043402d810516e9043603d82cf021a075a2e4c0010b8f1b2c2e0c5b10aca1584226c44d12fa198c31c82b3013916e6365844d0f4a19bc1e6872f118906a603f81a88b1f39247cd845b1f41163633482448adf1acc00a83d9164e19ec1ab85d10c8219a416d809c8adb1ecc43386430efd14de03f81a68a630f1c12a825306ce04f2295c6bf109d14962dc850b088d105e3808155082e18442584519889e465a1fdc6c507f50dd62038a0284872c8c599846b0cd2090a14fc5630ac217fc2d1809c836f07240e183a51001015e35b87830f0a100c00f829f029e0c44187815106ea0e9c32581b7230e27d402b4505898e1d3a278c2f505320f9416a40c5818a096a261c80b0dfa) (ReplayFast.packedGroup 6 0x24420582050d8e1bfc2a985cd000e1124227876708223ae4176c4c720b106263b38f88812304042a986790312143437f84ad09ce253417680910cc21eaa273c1010cf21332256c1010cf2143437f808512ba12bc3098607095a1332173c2e70b6913363b3903085cf0b9c40d827d200d0bb6286895d000e237c36384490dfe19ac25540918a1a1b1c37f88df040a001c04884af05da134c256c50d0d8e1bfc41944178ece0402102c1010aa619e428686c70dfe237c2228007095a2574257863b09cd0406411850d0202257437f84ab0d8e001c1db844884070c4c1d0830e820320dc080882d0cf2021400388df0cc2188c348850d0d8e1bfc40f8799061e0c4c19384c483730aac75841438a1a1bfc257863b02ae00ac0dc810108161b1c20b85a50c26080c10284e7088a15243a0814309e21e2c26645a58a1a1bfc257863b037219e436384170b9a188c22286650e8e050c3ad86e90fea1e82101c50d0d8e1bfc3098203040a1692416c82d106f1bfc453482d820220b482442ed8cca0bb2416c10102ae00ac73188230a1a1bfc25784b50f890b7630582dc9047208c080c50d0dfe20b42578007020120b628686c70b62237c22280070a8e25743058393053d208e28686c7104620b44ae80070892237c814866b8d8e0244095866b05d920b6411850d0d8e1bfc31d882d0c2640a4419c0b90256169404e482d904618ec33c86c70c46199417680912051208e814850d0dfe12ac33c84af000e237c330808503121eae35b89608cf314343d5850d0d8e1bfc2038449097a19e4357481b84ee0b9a409c27b0db91a0674286811dc11eae37f8407000e12bc25e84c28313000c00081568123143423586b30122062459940918dfe1434048477f8806015c2c886ef065a251c1cd84228e4b28e436b463789721c4a17bc00705ed08a61148637183111963fd877e88431a94392851f08ca10842b1446588ca176404e479d82ce039a3b4c875171206ca39ac79d0f5505e601b81788e470c5400881508bfb16542fe46f18ed21bc476287750e46019c76547238eea1154209855508a11bc639a87750de20c541c38ea704f222021a2c32106891bc639a8775070e122475342258ac2159435f84090d6205b429581ab0f6615dc391822509021bc202bc32d00ad02b6001838914de204c30e80ad038d205e04783890ece3b3a192c325137520262b183130622071c50089fc900708d42cc4801a256178c0ac47e984ee1f963ef823e8fc3003c0ec40e588ae03923efcc9f04b91e062b5881081df00bc0774299865a03ec1068585061e0c4414c87930f011f461b5824e8f9f0db4021404f809e0da488d40f1810203c23e6c7df14811e761b3836b061d16f62e985bc8e730f9c3ce447186d228a21d6c47101ed076620381d8818f058c21c80c704bd0e1e3518738868b0e1c1a2830e86830c4c3f48311075a0d9402d431f82ca016c18f8341061d1f1e23285d90f87144c04e47ab852e016a2afc5770b46157a3d4c70115a5057e0fb818302bd1e96288809c8f3b0c0410f479788d21f0a3c4c5cb104a11223c3c4d510251d8e13b9196879b0f3428d867887970f2c073473f84f6317a39ec91f1dfd0b762ff809c843b12e485684110ace113c2d941ab8f6614ac3d183d30355015601585bb00aa0b740c88671043916962d284448e771b2c39cc03715ba0bde1a7834c85670bcc17b862a82f318e41598178826304c4188454d8f661ac435f80a70dee1534243458d8e721634224473983fa2d1a399c4bb0f8918a635286288e5f1ac443b422b80fe08aa261c6c5098511c603e8470815f143c057472d800e26520fcc6b903f11c66358886e80af164402b4179806e05e213fc61104fd1c361c189c4859b1b24166470b8d721daa06dc67101b50d5600b835484470f44111456d8d6215b2292c0350a49090e359824286bf18ec1af42dd804e0b720a5c3350295166620385988e0f150451146ef865a28da375c01b124d1b7e36189e48d33004c34c46d78d62219a1e6c51b07990a661d38298872717641c94473805611ca35dc7b30d621df41d688668d3f1e8c335879e8d3b17642d8846f0a5608942b2469b85720bec5d0469588062292336c4290d7e01e406a87b30d1222ec51d462f8f4a1e7c317828d0cda1a4e2ea809c8d1b1d9c78c44e38ece3ee226ec2ab165102962a584e309ba02948b3468b87920b52340c2ab1e1119f61f781ee8ca719a4335873c8c970aac82b46438ba6153c04e4627879e0f5a181c0e90a3a0c0a2f5c3ef05ad17867918f1509763a322edc5d90f050c0e284809c85d30f2402142db85b60c0c17445b98f121f922dac2e71ce209e472c45b391721c3406a45318d9619f2290c3510b6a142a28bcadd069e1b341a6450b861e089e2b285610ee6089a262c80b1481127e01a840506a2023c36585b90d5d0d4e1a98345868a016a190c321064e016a24dc00f11cd0de630d8c0714de0e243bc83790fcd11f622b8479893e10da21dc7010c2e12aa218c7d1164110ae28584ff013a176c14f4417810600c40ab41f9802607e21fcc5e30db10a3e22b8174849b016c0a6828f04990f8e2018f71080e3dcc1f190ad1eed0fa619089d487c710247ba87671ef2100c7b886a70ace15ac2aa85571e620cb40b28311061e1e143c182990f2623aa1eac33521a9)))) (q (q (ReplayFast.packedGroup 6 0x1e5418787790fc51e9601587e089fb101c38087f309fa1e9481a82930f863c123e2c27718bd1f0e16387ab99a241223d2c617021205143d1cf01105640da3cfc0270fc113f627e81010f16413227ec4fd2069132e2658515098513f681d861707d61c04203843f09f91e2e30b81088eff09e43ef84a28e4b010439286c51f491c967ce87250eaa16f47cf476f8b2a2dfa3aac0411f3a1c94362848f1f491d3600b90b88e4b01043658f9a8be720442b3858c82ff05fc89545bd89da12642ac84388b1b05fc2b141e18d661ecc0f0417f8bc64262035c6b702fd01060358f8d0082145c56e834f00520c542c68e4909463e821c3c6390fcd08061c3820080d701ac7cc458f8be61262252c38b0792123613385aa80d701ac7ce822f1f450cc62f986d880d73e7c035833100820f961a78517057a0c4c014838b07ca0f9c1e482a30b550cc60358041069e0af41898a4110d509c6246843880d73e640208f9d04e216c4418806b0661123e276909d091b2e2424c42719f3a220c247848d04e23e8a166c221059912365f98faa808301047c842a18ac21dbc297425b90161bf412e825b066e0b0488787550e8d0106150848d008216f42c784a48d531adc2c8832d224e0fdc51787848b1f100c5b88fa11f1a3e8c7d282790b1d1a4e35b8591065a2eb4893448d808216f41508f9d0d2612945b8848d1f491a4e7c684a51f422dc43498fa28d431d2c4d8469384f23e9445e8e990036239c4158eda8c531a3c34386250abd0a162af87b5050901062de82a10c5201022c7c8bd1d32251c62f8eda891b3e6c2c781748083100c35b86af1f3e1adc158804122562dfc00a80470b5a168c24686910c4918a615080a31f3d16f67ce82a10b7a12943598403222e16ec2f58f611f3622b47d245bd8542100c35986af0b7a3e7a300c17d062517ae0ea808f06a20e8430045bd8b0244ac5bf86610bd516ee2b785b788d610c22c6c313040618022a1c6b30806010427c44a58ece3e9a24fc2ab10510e761a885bb073a129424f44e588ae25c2247cbf31f511136047835102f901ae274844f00d61262225c5b10aca158415a8c33089a14c460e86890056123a1edc5b103561592150c2a11f310f361e6894e86a7235420942a186a63e74150855721863e8a1ebc5bb06a201b424f439f865a449c3eb81dc86a70d4c7cf439b89722e4c39243539f3a3e8c5f98f98868f1ac420484f90b6214ac3ed8564808f16040238b7f084a19844e9409f8736027c3bf4107802a1632057c581015e041a146c3370c410a2e25c8b16845f12e4117427189da0f6a122c8971f4906c601881b10895063e18a8708828f1ecc366834f028e063c34f828d0b7a18a446341e18d9a1e7c3d1869f09ca0784138828d0b7a0912144c7b30d661b3401b8b57068e24b414585b705120d4c0aa86ba868f00dc599839f0a8623921a2c34706890d4e366835300b60f5c3a6467986420c4204fc6b7002a100c0c8820b0b2210b4560814f0756027a335c0150d961636236802b0b1919a613c8bb90c4116362c6844a88631afc20187b302da083c51d83e506ce0dac34f879f0c520774218880e8c0324cc35f87b30c010e6e00f84030d6e1bbc310832d224e16440a78151074a25fc1cd809f13e919963e4872e84231b5c10881dc86c70d8c2b246478026008a1b1c409044a05b43ed852a80bf017c17483628c5f08c428b4623802a0ac2303c43710920972300c79f0fba29022f5c8b90ac618f43ea86248b9b0cb44f741b1836211222dac60113f5169e19e800c8b43165422845838052145a164c33710c507c625889770c8d01c61648070813f192404f81f08abb157431843f787ee0c421f0c6610d25086633083e081d3086407441b18b4206c2280c5df013913fe2d2904c898315dc14f44ab8ece3d52219c767208d0d36277843280670d3c3668033069a1302233c46709fe02e42d385b4853f0a7c3058562825b006c0964485879217ac1c5438f80fe04b2137c6ff095614043d24211874e0842026c07f0af609bc2c1838f090a04b42a78545009a10a21c7c5750af61594119838f01fe16d6352842884df186411a856504de0e3a210c427085a150421045038a061f0a2d3c001000612bc35484488b4b3fdc1638f048a1b19ec3518966895300b425444f18056111a242c57505b910ae365842b0d41110e015801515ad11062a3848480eb009c03a4245800209121ddc07f003600342218441129a1a94375412185f62b32057c46722ce1094000853f168d00d638080b90062020c030850f10e620d41dd80af0cc218744a686a3006a2d3c09044d38d8211ac35988c686b3091c2bd843b06b210a2115c6b7003608aa090c0eb0242300c1f38bce848f134c12344e78cc219a42554417884a10b42a080a0867720d431d8060806b00d42878525099e111c2d3809c845f125c2ab90ac840b0cec31741798d9e15840bc8564830b1b3408485b102f215820abc0850c3208ba0a1c6ff02d90406080850d0dfe050c03f84af096a024433c86c7080e105c3f987c520a904060a181850056040433c84f0828702442738679020208140428157005613c422e81430a931d9c82a44f18ece39aa0a1c2050a1a02144ae86ff01221b1c20390ff0285139e28686ff040a021425784b508220242256c7671e19081628686790202) (ReplayFast.packedGroup 6 0x1c0420383bb0172018428683ef023e0eba030c07f0352110c0f7404b80723f0402280dd011a018401c8fbb1f860364726827b08b6218c58e804b0c9e0cdc2ca8181143a3d92030c0390e020182046c0dd008a00e40d1815b0152101c4a38fc31c9a115413d87b910c6204c16083370e920c4c101828d1f8e14543a1808c851b19647e240a982b602a406ec04500721c041f98fbc808b011414680390e0203747dd428d82b60a3402280391f8200e43808fc308aa01fc32780e51eca1e7c726428d851a01140ad82a881bb03743d442a980723ef47e181010f4a3f1c39f8e4c808b0114146c0391dc10116146815b008a00e47dd80391f860aa47e3870102d10aa616384f722da3f12146c15b008a02a601c8e9b1f8614e42638fc480c324cc7dd404580c2011414680a90072015c7dd40a980723b8412b810105b200e438081a31d363f0c7e38f391f760b1c62f873f039a02e41398e4d002a1ea42368cd30d4610a47e2875f01521d2c515428d80723ef2030c0391f8200e47de81010072018431083371dc203e686e8fc681af3f1c79c90dd193e435a030c0391d3600e4365831b0eee19d479c404580720a4c7de4039808a03e40fe80390c2e157a01cc04501f200e403081fd0e02068c1469029003613544a680d70b1213a4154428d82b601fc38080e500fe101c4a3831683fb01fc38081fd095e12cc308819e83fb01fc2898503033e0b920dec4bd209903e602280f9007206f429b80170e020a3481441bd8072011429b815b00fe018438082da81f300e4022853700c2056c1ba80f90e0240a4824812d003606f434040f9808a14dc030803902b60dd403f8701034640a47c0801b09aa25340fe879f03160b9407c838e86eb01fc380853705b50c5e3288e7c85b71944824412d9e0a1ca482640d780fe13544a6818b1302035c09640f9867219f408f4039808a03e401c807f080e1e540ad87e90cd23992154d0e9084d00e6022803901f21c0400b828c807303e4022806100720aa2162c43d222d0aa60ad80f9008a01843e3807f0e0219443f48f8306ea399201cc257085e054c03f8407211e00e42cd8701027613a425784b309ae13442f18611013a156c0ca8567065a108a07cc045045603e2146c1bd15a503e6022806101f2056c14687c70ad6101c4a387e9054f1c74732428d82b603e40228257080e251c16d87e481f3011403f80610e02056c07c828d0c660a9c38d8f12854f166c03f82570e021ca421c84e9095e130c39e8cd120d50a367a3859b08a23d3a07cc15b00c2011414687c700fe15ac15386c50e0203e42ca825b221e09e41a88f82854f01fc21787010346105425a8413031612bc22a86110a4e15141c7800f0f850a360ad8407051a445c21e8f32851b3b547a7882b1ea508e6380837a808b08e43ed84470fb608e4146808300c2101c3208eb3008a3a3c00f87952172389c33f8e92808b1f6c146823900c2190475984cb1d6e3ad43a582791956011411e823f05520a9c18b827919a21b7436d82c508b22ed23efd04b037220a23edc28d04721c0449980d9058622f43e4c71b20a108e611c8701080e1c6c0b68eb284730a340418407028a08e43e487950f9b1fa473147c9a0523d3482584c7037242d211cc28d02b613f40ad87c70106101c04987950e363d3a049c1cd0fca15ac139841321ae04bc22782390302024c0798076851b056c1468e851e0e09e445e8f088c97185c88144478da63ac2146c15b088e0a3435b8eb3063620ac3628eb6888f0a340ad80610d6e101c88b864b05861f0c22387c91cd1192e32590530e5213dc1638c5f1f0610d40658273004e113c0798b5a8f9303d422d8048851b056c14687c78e3640aa320c701080e1acc27c424b899e190412546d38c2e44aa062c2770da6115c062409981320902146c15b051a01843cd8f05209209e4415904d0f471b1412d479b8e2e0fac2ca85670872105427484b508751bee2b387448d0309e412d428d8fca09e40ad8f0702b601843f2827904ae101c14686c50b32202c21e822d0bca19dc7c1428d8fca09e43d18f4f051a11a686e905282b7101c0ad4099862a02620f7c6970d1e006c26a8469084e0ce42c481ee8a1f004415643f38d9621ca149c6c10f35018603083f305261e9427ec2c30fc9111e41587c280c301843cd433b9cba40bc3e28efe85270fcc030829306760404380840702821f0c1618446867713f41f9806106760a4c0808279088f192c340433b852604043cd8f071d66414c62f827306761ea4815433b805641443a284c705561cdc2b58097089e1bec7a7412b802201ca030c6cb07e500d638080610c220cec2878835006200d409584468f87399478387c520a5192e13c882b1d6e192c11e46818d0208f23d1c56b1d661d1482841d9802e07621f9c3f30ef11e6e20384fa87e7101c38087f307e60e0435f8829206d0fce1f986c520751de681b871b84f21f921f9c7010ef21c6c81286bf0e021de438d871504ae101c4a3829d072a1c0472f82c3206e117403f8361160620941f9875e8ef31afc3d141bd837a037238dc01b03790376351871b003613544a680dd031506f603f86a30e3643944a681bd0f8d1d0e3e6874289fb13f436587788f2b00945c74779a06a1de427e44e79d0e3c3c3a28f1e86b3139c1ac47798c2e1c042b285630f36)) (q (ReplayFast.packedGroup 6 0x228c38d81cf20a502e6006808711461c6c05c8573205502e684580978eea253a048c00d0122025c05c80d38036034c5cc40b9914602e42b980448173228c20284bd20ad025e0068096815b101464b4097880a050425e883d11b2025a048c0912066228c359840304ca40ea048d033207215cc81240878e36410201cc0390122021c78d8f271d1602b4719856f093e3c92056c4dd1d15021e0488039001a02b48258eb10806068c26e80871cc600ac86240ad9d8641dc15580ad105241d2056c00d20da100c359826520f213cc5294091812200347428f090f623c0a048c039001a0244056804b0172073c75b40b9809602e43d89057129e1c6c3ba40b9a08622f413c9040815b15bc359894f012e3adc82b87b12089025e45187c51cc1024601c800d01223ab420186b70096445c04b404b9146012a048c4030d66024204bd0730f6241ea048d03304ca228c83d87b11d8d012e41590408073003401c804b20ba3af48309069097e137473782ab117a42dc04b827304f23d5c079850f20cd012e75590270f6240b2022c405097a40ba01cc039001a011402580ad1d1632e47648cbd1d9612e420a84110ace113c2e28497092a17bc2f384e909d613cc44d8ecd10f61b1c5e480910926111400083151d2a1654403814e815b00340568e890ae63a32056c4051d5e15cc45186f1222a3b42025c0450072012c006808d0346021c82588db09ba398a046c4bb0789012e0228039001a012c83f82ab09ba131c39b88bd012e39dc227827301e600ac095404b801a01140258f23055613743a28751048238c42b381cb0e45012e006871b008a00e4202804b0e8a420c31084bd066e4374843404b8e36048c2b3856900960aac26e84c70e6e1d4445e8241012e074c13a853b0632118c43d8864809710143b69083224e0cb45d68140808b011475880450096257c25d8415082217143de85ef2096294c15586370ea21c3c2968241073208a2025c00d1d923d7c0e6875120fd011601c808d001a01142b9804b0bc2125a025c71b0ae61dd44a788a312be3b42022c039011a00340258e89008a3a42025c00d009615ac7a5408d8bea00347578557009710543a2800d034900e601c800d00960234761895f20d90246384848908c502360468ec10ae63b12046c95f2065012e006812300963b0c78d906d097617bc2f38415082217146ee8de10ae241dc44f8b9b14a5012e2fa90328073003401c808d009617d42b58ec10e8a41c2046cf590bea3d6a022c56b082a104c2ad8533089e16fc2ca87e504ea09e413b846310fe210c0228eaf15e21b6424c86f109d2253c2788e28808b21540c680b8807300e4025856b008a139c42a8ec115e23b12025cec3102a41b2022c56b082a104c2ad85330b7e1f9413a827904ee118c43c887f111e210c2cf818d0caa02e424c8ec080733d647ad85731eb900360068537001a0514022800d0072069c0428f8c808b003401c80450096023432586170ac63a6c77085670aea15ec125826f01ad02367dd86170aca16847e1404b80723ef43c5800c808b00e400686170e020a4c7de85650ac6069c2e88003008a092c3598358808b003401c879b1f75009e359847b0dd500360068039004e012c0568f8e801b00e40138045001a3e3a024c0f508b609ec0244039811a02b404681450072009c7cf408d811a01fc0d38039004e024206ec16d209102460068f9e811b00340488039011a009c7cf86170aca158c7cc8595049620e421d4091801a00e4013808d0f363e7a046c039004e3e7c3c58f9a80ab02b40064027804e02b4006802781ba3e34013822b01ba009c02a80911f32101c4a3807f0e0202340728e4302b6166c2288e4a811b101c4a3807f0e9a056c0a987e9011a197c71c409181220152046cf630f3e1fa4725405581ba009c02a8edb01c61fa47d28e490f3e3d842cd80c7066e0232071c02701ba13dc3f48e490f3e04ec7b040e184e61d2405340559f36040476d8fa5058e1c0420387a51c921ee402a402781ba009c07080ad1f19038606e8027001a3e32013c027015a038406e8e991f461c04499849f1f41038601380e3015b18743938083080e02b41c480e1231d047e0c78a6e81c7038c01380dd023e056c7cc8f350cbe3e8208fc083080e1e543f48e4881c7009c048c0dd0e020fcc7cd4027801a037474c8027001b1c9c042861d0e020032013c091004e03743808edb01c63d8409d84f71f4a09240b088291f41038e06e8249149d024601380dd080e3e641248fa304821cc418a8fa1097a0c3c19b8244804f1c0401387270c3a0214006c00d025d009e01381710816024406e8edb0e02038c08f417181ba3e6a08fcfa510563e82013c0270e02047c393861d010a04be1c4812f0cde1faa097d1a507122c1c0e4411f81ba3e6c06e81011db6037438084071f4a20ac02ac1411f410036042800c804f009c06e811f010a3b6c7cd8e490202015208fc0dd023e003630e8407015a46941c4800d02e2072208fcedb1f36392410d805584ee317c7d2402781ba009c0428f99010a3e6c02a8085023d009e01380dd080e082c0c5800d01ba04ba0c5c407001a02b47cc412f815a047e79a856b1f461d1474c40dd8aa6012a05cc1cd0ad604ba054c4f70869023603f8701080e445c88784c90baa09fc0c584d70465018626a801b00fe) (q (ReplayFast.packedGroup 6 0x3b420c7c00d0fd239840948409001a1c9401c894705323abc82187531e9505c61da806482530174814800d00ba40fc10e904a819700e40b880cb0d8216d409481b0819705c4065805d205200e402e86c10062063a0b8c0cb02e2068a0d2cbf320f5068e02e9034831f17b482540cf8976257c5f884148197003401c805d207e40cc01886c10b81031e2018756813f17d404f40918ad6024420940af86ae146c46c409f87860f1420688d480bb00343928039015e0174067818f0196031c04f9024831f17d406588b70786159c19686d6831b00c412140cf9efe032c819864f0127025c3f2405d815e024c00687250072033c02e80c7915e1afc0638b7102c21fa473441618d6211fc0b040c7915e3dec817864f012e1e8a02ec00d00721c9406786b1031a00c44a780c7031e113c235805d0ec63dea0c7c719170d063612b8f7d1e9240941e284b50506397c0bdc43104ee1462067c5f5019e0f0c0a0c22f0ad63d42067c5f50ae6125c25d87e9207210140a08eb52166399a049c0af001a3d2c006872500723dfc0499027019e100c359826504ae193c227843102c3005433640cfa04e100c3598265206600c459985070f66134a049c00d012600e2057c63f015d030673480e31cb902be01c800d0e4a033c0b0800d0e4a05ec06080af031903060068725115e1afc1a885eb018240ba0c6c00d0e4a05ec2f5902482f717d42b58573078602bc81c4161801a00e439280cf001a05842f5902682c300e40068725012715ac3f487e51cc209cc2098093089e23c475740cf9e9600b4063c0c71e8e260474787b11ea1031e1e284b91ea103168818f48812f09cc048c44f04d1011625d8241082a0aac2b3856b180e412a01cc045001a00e43928a6f062a02442448f068123003401c872514de0c548d283370912021c1c4825721ba414c362880b01fa29342f240458122003401c8725008a0de4537831507123c14893811f047e3b54716827304d2113c23f865d1dfd011600680390e4a0de41c48045012e1bf40b080c520960a2c81440c589de04ec893808f1f0a3ccc5788f7a812f469419b80c70712469419b84ef0276023c86e8f86808b003401c872506f2011404b86fd0c5a40d204bc039008a1bf40b0800d00721c941c48097224e18b47a48af12049025e3688097207101160068725234a0cdc1bc80c7001a1c941c491a5066e449c12b80c521ba40ec7a985bb15e20112063d0dd2099031686e90568123003401c872506f200340488f0280971afc02540c1901621aa048c091001a40fc00680390e4a469419b83890182166c06340c1811e3dfa048c00d1e061ac40068091208a253c81940af8d820e72048c00d007200f639285fb234900e63f4803d007200340488f030e3638d4062871b17e63ca2048c00d007200f40488f03091e03040488039091e00f405740c58c463c4a060c409097a3c5c3118e36815f2fcc20484bd1e59024601e8039001a034c78080af1e063bfc5f98f0880b30884298403d807a016401c800d0182024404384ef13ce165426f818d018a1b8c81540c1807200f402c800d034a033c0d185af0e361de406081bc819f05ec105818f02e2033c3848315061e0c4419b83770ed23dec5f98f84841705ec0c78409097a082a0f7c1ef1cb9082e19d81ef97e6399a0c7ce612066033c3848315061e0c4419b83770ed23dfa01ec18f007204b401e418d8e36399201ec059031a00e40d281a30b5e1c6c81b803d037b1c2418a830f06220cdc1bb87691f0506960c68059034a06f40c6805900721c6c73a81d3929e16c415041bd8e3639fa0d2c2c318bd063e0068087031b016401c800d031a02460968409097a02443e280c5107a24cc83140919cf21ac4048418d831e0632057c6c10d6602ba0c7c3470071063601c818d0d66173c02c903b0f8a397a0c6c00d007205c41a39032831710240b6412b889e227202cc03900b204b4095800d010d04ae02c8039025604b4204800d097a3dfc3949044825700e402c812b025b13bc138412b834600e42d78059081204ac25e800d208904ae27b843921ba165419b866680b304ac01c8409025a00ac02c80150b4d016601c818b024600ac08485b108e601642b040c1818243b44a7833708d1062e01c871b1e9e16c4106412d8ef204ae01c812b0b022c9a095c00d007204ac0968171a04a04be5f99038825b40cc095c5b107b103d637786930c421e4456940cb880a0e7c0b6404b8f6642ea01cc04b1e0a00e4006804b01961c6c82489e70b2a235c35f89e70b2a13bc096904d1f020b1c39087ff13a1038e37e81608197032c38d907c81971afc35880912102032c31a825a809700e4025800d01a63c0c37085bd09d2038c37e8f0a81c71afc12b893301c6202c1c885e50e8e1d6c345831281c73cb41178f16809700e4006804a8197113c21a843709d216541c886e90a5d024635f80e280971c6c065804b2082414c4f385950b3602447c140cb8eca1ac435f87b30196409c590883d01c713dc163889281971f9413986f7089e0d4a048c351221d00e60488f05001a024401c80b9206a40fc20281bd058e13cc3e28c5f0196398c13980f3001e0ab205cc71b2091024604880b901a5035e35b866a81a71c6c78340b9812200e40068f031e02034c77f83c509723c22048c03901221de400680870172) (ReplayFast.packedGroup 6 0x5e41bc80cd04423c442d885c70ac200ac2b38e31032a0b8c7904221819a41140bc8379030a03341108195055316c42b085670b8e00ac73082e3208105e6066875505523f8c7738f6702f23ecc2d885fb0a1505e63678178855303340c282a900721b2c0ca82ac85530aa436582cd0b620ad2166c0451fe90aa68318221a006171c3e2802b1cd9071623782dc80733bdc01c8ee682e70c4c0b981c4819b0a84066420d80420ac20d8c253148a09520a0c25314160952066c1b102820114770820d036205040668221019a05041bc85af036201147b285fb21d9088602285211ed5033624881b102820de43aa820d008a07dc7e384f3019908360e981418b6205041548b7f1dfd050608485e30282083436c8fc6841b16c40a08b7f0362171c01582a90675050602c85b10ac21b2c0848639036210bc1068b7f0aee088416682b302810b36298844f0b8e00ac12b82a905ce3d1c8cb8e5c80b316c42b081090c7216c40d5869d0aee016215ac2b5056509b617d826c85870d142da82cc8567158440e8444855b028c22542a98b6204242b085e30ace1264274877b0a610a862e4802285370064011428d8976122a0bcc03702f208242ca88b08513040421541ab8d7e06aa119c80b04650a1607a86a8808f1adc023404d8036013213fc3f1068109d617a873884e30fbc159411f8d0a047a030c03500c109be2bb828484cf0a242dd425b899e105a125c0010e59092631c855c848b1b3417b416b8d961e5a027c16b009d090e267846684770bd43e840db8a8a036a022c237008908ce36285e484531ad442b40798d6601e20d8c0a3030a06c42d885650bc6430c7fd420b97e63fea0d8c1851fe1065636083da831f0e0c190411f8c7a08ec2b1410f8c0627ea082c2511f75040e39287b11f8903c622d8e4c81831d2c50d40bd86420c3a02ecfc1008b02f438d804500ba40ac3f486231cc902f600680450e3601740438bf320a1027e7589029185a398a022c71b008a0174824408b9d66251c7324045808a100c02e803904161c6c0458eb3128e1fa4732408b8e36017401c800d01e21c940408a6f018e0c543848e64808b022c38d80450362017401c800d013e1c94537838911fe0c542cd815320562bfc11f8e6504e6009405e80c11d6502f681591270179027e04f902a808b06c402e8039001a040c3928a6f062a020481b80451d66126c161823e808b40ac02287091e9e236c7324103a05615cc82840f18f624142060c00f0216449c36a408b820a022c105871b00ba00e400684031f0600b406082c5115e414a060c72501021a54060408b820a082c114871b00ba00e4006808b1f163a5c04f872514de0e2447f811f062a391c11f8025128e003c08582730daa23c403780f114be214c0ca810281170174815800d0072017404f8725023e3994016842f010229bc8d2838911fe084c18a83490a52467411f86090c2a0eac13983ff00b6205c535810f031e23c41ef808b0a3d08a638d805d1f06082c02e902b020a017425d87811e9e13f401c802d00ba095c5ff80110322414c1d9831f07ea043c167806f05360fea105c71b0363017400690408347020406341419ef60f5c812410580ba1c6c81b83d71f0502be139854c80bb01741bc80ae818311840d140af8072017404080af018e082c057814100ba00e404080c7020a102c3f485bd0181050602e80390102031c08281410036239c0d841418282047c7134141823e397c0188b3309d2294c73340af828202ba10dc457086e15541df414195f20172057c141015e0174105c11f1cc50506057814100ba047c72e41bd862a29ba0a0c141015e01740de811f15e2399a0dec11f1c7d06c608f8e5e828302bc02e8105801a047c73040f1802202040f18804819712ec20a855712bd02be02e8a6f065a02bc065805d0072009408280f1028229bc18a81bd1d61050601c805d004a032c057810501e206c4012810501e229bc18a823f04e6050475541bd84ce05020d8c03900ba29bc18a823f04e605040488e8e8283009411940f181e240a45378315008a3d32078d1a5066e02f47bd859b027613a412f8163058207d407840bd8976050420a40af80ba29bc19680cb00ba00e405e803900ba29bc18a8025043602bc7564105a34a29bc1b280250102084c1a481a3020a213408581b104c2039a05ec1bd205212ec01280bd206906f60de8a6f062a0904155902c837b12ec57784bb004a02f47a440cb80ba2be4006803900ba29bc18a8025019606f4114820b047e3b24139823383622132114ca6f062a009475d821b909a099c0d8c10b001e469453783650712009404081b0841729bc18a823f04e602420ded1a514de0d9418a8389004a0204748884d001e042c11f8273036323c436a84830902084c29483df030e4672065c00d207e00340658f4a83470e245378081042621f41d5919c831f4694537836506920412065d0270cea410a02ec0cb0a860172094c01b05610176006805d019604a43e686b308060a0c25a8265207e2ffc8264129801a00e402e80cb207e40d40188b33130213a48258a531d61032e0658129001a1c940c787e91cb9063e0068039204e10244a3818f05323d1a0c7ceab216e40b2065c18f02521024065848f17e611f40d184bd1d01068e065818f02522fcc24784090072251c06786f10b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae1a7830f062a145c01b85830d9a0c6c72f84a30fdd00a60f090290292078401482db1e2202ac1668f1681571d9c4578f1901563b7216dc1e105b6220c26642e593ce1bcc831414983c240a40f08eff03c20b6c37f834f061e0c542c184071cba128c0a442db80520784019902f0df23dea0f0c58303c200a4217814700663e0473190490ce62bac7a642ad80663e020f0c583005207841578883095a220c019843309de1d9c09d8f8883f70ab471641e1805207ec0f080f685673c8458e8e3081ef3c2c78184ed0dc21d9c07b80ab1e1907860fd82b3069e0c4c217893303c202ac3ee80f713961d942ca82da856700cc15980f701560b92159c7650566166c7bf41fb85ce07ec25642e7806607ec172c1890df204720c2c6f303090b6e379904485671bcc4f38437056639e2169c73b1e010b36441868c80531cec8128147069e145c014830f062a40dc2518e5e859713bc24c855913cd0b0e0b68f4e829305b40a440d58eb2035215ac7b30efa1aec5184235846a092a159c45b21090abe35b824a8293052481542ad89463c1a125c4070d92453a0d7c007034d04360038e6320523e0422b874f03ee02a425a904d0dfe12c425785e309d206bc08681cb04963ac2154ce7b08ae4192136c38104810926361820084130ccc1fe420188121fca0f8c03d1fb503060e680c0833741042518e60830b414c58e8e6883071f640f840f78d9a0102017c081005e03dc00b81e30d561c341048325067e016c165826d034105ae1d083a703b90346085800f00dd031e12481aa80e301647de405d9faa2fcc7ec403d807a016438a8284807b3f0401e82011f7e3ce47dd8af11f8900f61548185007a01747da403d80e20aa410081851f5a3b847df88a3007901c638a828500620f5c365816b030611b400a844900e2034406341838e2a0a14018816b0d960f5c154819b0b6e1e2414e8f391f5a3f0c7268f651f8a060c13d86a085531c541474201830a00347d68715050a06143808200851f1cec142c0271f7908861108fd6844b1adc26d88b90d761ff20e8c09704b906de2c0912b0d76208445c40af89b20b4a04dc16d02ed018e35f86f48097026c7b4402d800e145a013cfc7005a009c025848f1f7d012e0a2871703a23b82013c0271f7600b40db8ee109ee012c7df828f21b6393421c8fc30b2a0892025c02d036e3b8421782851f5a018c05782c70d7e1ecc112804b0f321802142cadd069e1b3430087730f66158c30c83e4836f00b40138fbb081206dc7df85f31d36251c1478e4c836f00b4217804d1f5a018c36886bf0e161ecc3008337015e08942ca8606815f1afc3d98601066e3eb4013802d081210bc0db85a3015e097211cc47d1c55086e22b8205913a15920e8c5950de500b6013802d1fa63fa40e8822f1fd907460168fe3004e3f4c7f481d11ed619347f586b10ece08e47f741d1805a009c0e88fe91fa607541968f3d15e23fb20e8c02d1fd23f8c0198fb7001a217a016cfc103a200b47b2859b213a3efc2c181c51f5907d60fa892083a33f042de8fbf085e00cc0bb86bf080e13ec078402d804e00b47e98fe904363952016cfc1005a3d940138fbb0dce3932016c0271f76393422b8fc103a213b43708f8d225e00b477041d19f823efc3b38fc9006600347d641b78d7e05b43d983e90a56180410783d3101e1a24343848681371d9c7b6406988ae02a2026c02f0a2d009e7e3802700d201347e04069804e16f47df40578b220a14196841f00ad01360bf8fbe804f0134142804d040a015c359840309aa026c01386eb00d20eb423b82a903a10136217804d055a06dc0a3c6b3028e24ca0dbc2ad085e06da156c04d092210bc0bb86b30d7e0c6c0c242a98a260d6a150c7b302f906167e487671f8103c635f87b3089901363178205085e03c402685211f8e06143598f391d363b847c68f65039a036472688270f6616045804185817e06147d64205885e12440bb81b7836e081400f8895080e021420d805700d3021400f840709aa078c1d68069067225342a786a5169906de0db82058d9a1ea41f241b78c5e015404280330d9a145c1a78add000200bc30082050ee6052435b842d21ca12840db404d80fe0132144c6ff00fe100420e84c105b9096e2bc829e82d31bfc0b441779f7e018e7d681c500c500b60ea8351005a084c4e3832d02ed08863b38fdc83a71d9c77741c5801a06563b38fc881e31864895406381e23ef2026c4d500360134210806282f3160435b825b053d03c67e08fc3032a188c0ca80f102f106567e180671f7506160c28f8d0e523b820bcc76f086d03ce07980b4823b1d9c82d402b802a11b40158a070b0e01c42a5811d07ea0c045df82ae82133f140229058819b2f04448405980b200c42e340a385563eb202cc2a101460164066810902f106160928f648213042400685ff1f761b2c2d8819482f3033402c878b030a074c7d740cd80b2033414986c10b6204242b085ff051214c460e81c4819b05e4066805903a71b2c2d881090bfe065614482b282f3061402c81010e7a3fc4668902a819b1e2c02cc0cd02f206540e980591f9a3f842d885c70ac200ac2b382e31ca106560668179032a01641549026832b0b344a780370a7a1b1c161820882f30494066817906f208847e685b10b8e158401585671ca20b8c0ca8fe08443) (ReplayFast.packedGroup 6 0x447a09ac1cd0ac215942b385e3026a28b487041a7a23e0cac19b8311078e0e2c1d188bf03fd069637f8be481db0b3c18280ec83370d2c0c2c383062505f600982950c0a037a0bcc52502a9057e012808101ce084c36a41578006069a0a0c1ab0ac904fe0b68fa0823f11540ab40fb8d72047c09f80fb1042161419a8784823f007419a8141023d055e22b8e64828f0ca41878311078e1a9c00e81e300fa0c940ae89f508e209341dc413f803a0cbc8b5410d8d720432090c2fb0e02101c35782bb076204842dc8464824b0bec15d83b107da22ca08fc58507a9043600e813e81fb1ad488b40f99d5640b43d88f9881eb097419b85a1221d01268158eff1d56012472e4075889e01d2072c0372079034619b86c504f6116c2fe8b1c819b102c06640c580f62012055c02703e101c601280d080d31a4408f404d80723ed2000c237000100e60268006806f1d9c81a4029805200dc774800700b23b94013840900723b9c37f8070807300a4775802900723b8c014803717e63ba201cc029006e3ba42c085630252178c4178e82806f001c0148edf01563b8c01b800d007203140148007006e01a477280270c4218fc11986771dad02ae01480691dca009c0f5803680d300a40038edf006e003401c80691dc602ac062ced315e23baa055c037005201a477180071dbe003401c912707123bac2b98ed880d300dc01480f5007a073c776403783a600a601b80291f8100de0038fad006e3ef403480ab007a3f1a055c0690c420cdc07c406982023efc0ca8405000e08b411984e900d2126204dc017141e01f40f1815d11b60da41dc403780523f04165809b004e00dc21780071f66101c25e8176813700dc00384e280e312dc0bb4037859600da034c4910bc617d405580fc806f00dc02ec00d1f7d00de013842f000e05dc358859910b100a60388027006e1bfc0bc8028809716041124037805220047df402980b200a47de4033911a0e5a014cfbb004e00a437f840909220164003809a805b1bfc1004007800e00040168ee90e763b94013888303a5001e000873b050a000401688830e760884003802d000200cc15780068067220c019804b0b061cec0a380371fbe394433f8fe0806f13bc09d8fe70dc6394a016c62f000f001c000802d1dd23b8c02c8ee50b0608e2016c007000201a40168fcf00b23f2a016c069000e0004016803700b22bac0f840378e763f5a016c069000e000428b80371fae145c01b802d00b901a60008fbb0002009c0038fc1005a00a67df828b1f89001e000828f11060652000c0290002001c1a7831307062b7418a858303f60d3c0af4029818a001e003834f06262b7418a85830d9a000402c802906f205f43d98069000e00042c181570b2a0d3c014837915ba1b34189817d0f66039418a82b3021a38dc2518f2a80d338bc2518f1c80530d3c189802915ba0af403488d10b5500a60038add048a00040d380591e163c042478f028003001c1a78add0002165411340018052001c0008add062a00b41a78313024a0e0c4f38583069e066c0afc6df0179049600080c5869e0c4c56e831511060af41c582d10919000600381570b2a049400080290de63e1a034c3c907150006014800715ba1b341a78583062a0314000815f0eaa0de403486010bc61ecc0ac819a82bf055c2ca834f06260ddc56e83150b0606cc11f86f30bc609cc2b185ab0ace0b041df87a71cf1055e1a783130aca06ec4e5410d95ba1b341a783790c021dcc2c64001800e03141a780290a16165428b800105620b92062c007018a039656e8245034e0392062cadd0d9a0d3c12281a70c020dbc1898583057a0e2c1f383c90b561ecc151402d869e0c4c15e8add046a092c2628771212500a60148007005a0164062903917e6001a014c00700b200a2062c0c50f7a0b3411a810c818b0164441903c805b055c062802d000e01640c281a482af001c016849106f21d540ab805915ba1b341a78315047e09cc13582c108a613cc81d40c5800e01640af802d000e03140c2c6cd07f201a20afc62f20bd0316003802d02ae12441bc875500b20d3c2c1850b1cbe409481d85950db2057c2f180c482af01640928f7c805b00b4003805902ae2b74366834f0b06180418a8e7309461ecc8374157805a001c072810d95ba0af41a78315094a0c4a016c00700b240cc01681a681cb055c30c80698ac62b741a787730c0100a63179024800f01a478280e500d2001c014903f0516412a07bd1271e9903960728069830a01a401480f7045e1d9c79740f791060434034800701ed061603480071e0504361698069821a0b2c0148007021a01a42c1840b03c21d9c0c241e18ece422415480a880d3160c4418e6100d24112086c10d11060782166c73b206506164419046821b001c39d903320760d3c19888a3062640f4055c3890e49001e01480ab021a061437f84070a2e001c156c65101b906160809034821b04340558f04821b043405582ac821b02ac0148185021a1b341a78add0b06180418a8e6309461ecc824410d881601540a98f9f0a2e160c08641858156039639d9034815702ac44180e5015702ac01485830ece39ac57586e51ea903960558029069e0c3c18a858301ca23740fd40e58a2e001c2c180330e0206140728e44830b160c2cd88dd030902ae05581e18a2e00dc0a4c7672079)) (q (ReplayFast.packedGroup 6 0x320b4c0391f5905260018fc88287416c4158f0c827f000c13340858a220214309895c825b1d9c7ff405380063ef4022903c80a3045c08a805300a202743b083c0820b0a7c12d857f013a0b7444640a78d3602da03dc3ef05f618aa030c7b30d7e189c16b82f904ea029a024c68f09ea064c25a8170804b1e1c0304015802a00940228049027e052409680d5080e1bfc03f8143020a194403d413f808a052409680d5080e050c0828767008a3ae482a873120b104b60b480d5808a10ca024c015004a012406a9033051240d206ac12d01aa101c37f807f05120ab481440d5825a011481f90270e36410435882b508fa15f42bb8e6101aa0d8a096c169025240fa024c015004a000c02490330b321fbc03cc3811051012600a8025009201e409684070b321bfc0a181790e360a6409f87751d661d4c161417981ba3ac4398904a827f1bfc20388030e3604fa096c045207e3abc38d90410257410c35886fb056901e681384070fca09e40a1902a809305a4022903f0c4606dc730877f208100560128049002a01e407ac105008a03d2082c5530207011407640f58ece087482c4079802a012401280f5008a01e435882b506c615f42bb80d58b5a035207ac7e504ee07bc7314079a0960874814404b84d204ac1b140158092009400a8079008a1d9c3f282771cd5005600a8049004a012c03cc47f0c6a1f92025c0450fca09dc0258e62802b0124012849101ea0054141847f00f103d602287e504ee06dc7314049804a0124071c0450fca09e42a4407b808a1522024c025009213f4071807b0812251c3bc871b025a3c1a071c02509fa188c05c407ba06a412481482bf20950126012804901c601ec07a90491d62094481440f58fca09e475980cf2055038e31187df209101ee7569025019e40d2024c4fd004b000c12b802502ee3efc2038178804b01240128003032a038c7dd822f1f890096024810300063f0c7de80251c9a09ec3b38fc900f603d47dd407b800600a4230867f1ec900960018fc3005201ec3628025001e27840ca910d13023eec07a827311e201c442d828710a61402081c10300063f0c7de876704f61e8c7e4410380063f0c7de8e4d1d3604140018e9b092200a40d181028093000c12b804902ee01240018fc1000610240bcc6d11f7e1dac0d24049800605e40248fc100063ef47e281830b2e3eea0c1c0ab036d01260bc80031f8601247de4179800605e47e08003005210244a38e4c82f3000c74d8fc1019e000c72686231f7505d602b803c82e724a424b4151802e107c0a881e90715044e0f1801705d602d408a811282c709cc09a40d5813a120406a413591e20edc103413180b60dfc33c412f88fe09a2092c6c50081048635f82a082270adc2e191368223166c09d81f502c503e6012809d02220c0a074c29d060d02ae022800300ae07ac05540d9859e1d7408983068057090c33d8b4f08da03640bc802a804300842358b9900f30a0403c40d1962a397a058c07d0216009428e80e8812b01ec376404984f6034412e4003812a02c4024810d04ae0484380840721fe0cac35c80f9026a04940d880030032447c188879103064782092c32b0d7223fc1a187b70bae47843fc85d10fa61e82090c32b0d7208ac587812113c502c605880950092047e08680f986561ad40ee86d70ada1afc092812f0ff610fc3eb887111fe18c402d829113c502c607c8013114209cc19586b904aa02c404a812f027a04c207cc32b01f24104730827b110103e604a8ab3023e008c0108019223e03e419b817304ba09ec82885731f4105ce73385731c91047e323832b023d04d6195812f0d72004c0fc80b1114209541d8813d03b6478489487b50f1a0e1c2c94131977244a2097c38506960c3208fc049061e398c19b811e824b00140984031880a00c208fc86320910256323832b0d72095c08f80191142025412a411f824a095c08f832b04c6012408680ed025e1d9c7aa903d1cd615ac33282e320a904be19582630092043473190350cca06ac8244125821a095c08f81250ece40c47aa86e51cd5049612b811f0092398c8258eb10a0a40a208fc32b13c6049458740ed899a40a2058c31d0fed025612c8373012900c6018918e812b08a40d84081886640fa024c10d0536025405880490712301c30d8be1101219140404049812a02c4076804881fb2c542ca83dd092d01260248059041a40940979032809308340244081810205ca024c09501620124076c6190aca28c488f832b0f264782024c0950162447c1958135053602541958311021e191c88f80b10336277c02d805909c228c40ed91e103ba15dc3c9878d072a1594307896d013a1d740768049023e03f209ac6b9081228c438191e10f221aba07ec43509d20c142a840ed8a1203b2058c32313750256106864700b210240d380951f363e6472484570046447c0ab83371f3a05d44318fa501fa3e8204ac1a70536043402c81b31d5a3d248128e5f039a008c35c832b026a055c18880b12066158c25d8567012a0b8420741b3834e0a6c0868409036603f40e7811f08f106ce0d981d308ae07840dd8f53004605d40ab8f4a837706ec21b41e19d6e008c0ab848f1d5d074e734802302ae123c73041cf9d563d1c72e902b163a06ee2ca813483673aac7a3902f091e04d48138595028a1bcc77f41ab8592) (q (ReplayFast.packedGroup 6 0x22400f816900ca3fd42dd80611fe1007e0328089003e00847f8401f803e3cfc037c7811fe90196149812c803f007c0868fac803f02240328ff1003e06342b78b991de2395c25a872b15cd01967fa808900c33fec395839a809b06f47c8404981de001a021c0c70569006600c807d03c60ca40a3825302ba09541b8814d070607041854041928e002614d8008806f00dc80684f3202500de27b84ef2031002e0138fb0801305fc0048405001600dc0218041009201340858081043e00541428045021602040bf800b04c20b5c242807107de0bcc04a8310809b00a419b84050812005412f84ff080e019406a40498082010c01b8049005205c4187831506261024202823f04f2005409080e3209101261898203061e0024005804d04ea0f9c03883bd0f9e0252020c08f0086101c35580370082102420280611f8240d481f8045209e17e41a881d504060e2c1f3804902b23c12030c043080a01840378075802a0a12037c04300cb100c07a80e280c3010c2038fbf080e0352021c4070d5600dc020817f0806003c021806100523bc4032806f00f6400c0ea863f062a3d0c11f856b026609cc209818100e901ee20386ab006e0104030817f1de201bc20184050bea01ec0ac900080f701bc0bf84050eca233a037c40902fe100c2028407200a403c80a828b20390196778837708121014005840707c607dc032900f202a13bc0d681cb092a032425a80f280cb101c202840308120ddc1f180650582117c801900d0b361d9c43a86f320360cdc80c83850c9a02f41fd875b202d0196032845f1fe9019680787a720290186021803702fe002420184050016003c02683e701620c24032807111e201bc2ef82f3059e09c4103819100c21102032c3f507ce042c004800b001e01ec13a82f5027a21b40c880e7040e19c40328393029d02c6021804d07de0f9c08580370012100c005800f061e02c4061807b04ea21b414b809511de1c1c03240b187ea0fbc1f3810b080e0024202800b00e223c404a82e905fe431c073838b0ce215041fd851e812b042c0078095026e18aa037c10b0012002c3ce83bc809b0124187804d06d20d9c038404d878e003c09c805b07460252024c10b0012002c1d08049049e0f2c02d404986da0dac0384043806e10240bf800f06260c441b2806f009a02dc778810b0102010c02d83a907560252021c40902fe02dc778831302160204201900506220d94004800b00920ef413a804302690126085840902fe100c80283130012002c007912704e2012403d80b101cd02de204817f080e4054202900f09de0c4418a840902fe002c3568407001e056412085e30bee0a9424a827f096a045405b406f80de02ea040c00900160202037c17f011e0f8c20386ab006e01040378313066e1d94778810b0012002c08840bb82fe10147f940b1871a01c2037c4070d5600dc0208311062605fc7d9808f02fe101c202900d06ca0cdc004800b07c6166c43a8ef1021601bc040c3cf07a2039a037c40702fe100c8018315077a010c0b1823e806f01bc01b8407081205fc040901501620e243df40b1880a101c8068409202a0c4c04783e31de2166c09d86f309d21d9c80c8233203502060bf8037080a3fcc01b817f00de3bc4165840902fe00dc7fb403f825a3fda01bc06f005210240b88037018a102420180ed0812101407280b1081213bc01f808121b64122040c4ef06220c3c1e389bb0012003c1a1805b022a0a5c8748072807f0c3c19b8c630ece05e482a403780de05c42048407007e057c040840509de40f42048405006d00fe03781710812031403781710812101c040806f02e21024202803f206a163c81e403f80de05c401f8409080a101c05d82df11c60b1c08e904c81771ab401f86ab001e02ec3a38741001244bc22787af101a0c8205dd123080a101c03781d70306002c00780b70176045c08a80db030e063c0e44183862a01bc871802882bf05c420480c5895a3c12058c409080e0202037c03f02fe002420184050016101c007810b218e039c274867100de02c40da80c5034212d429f82fb0a3e01cc2278015092a104480140b180de0fd4004803f0016042c0738217218e100c203800f062202c40f381e302be030c2f480b681f33fcc7f8864d1ff102c6201800b080e003c0e380c50c7617a2037c009007e002c08580e7042e003c037831111fe016c0f283a9012901be004803f0016042c073800f06fa06d415b8094807f00fc1fa83ed056e060c0bf83f505aa0b5c058810b11fe002c00780b722b619240da80f9032e01c411d89f0807f060c0bf800f007e0b5402d837d03ca106404a403f8d5a05fc004800b0d56003c17a82f9022a0bcc0378073016e0d548ad81990bbe151c324809d042a061416c8653007d06162a3809d042a12a407f803e83070f3c0c2417f8d4e1aac34c803882f307742b689bb14de1ff2069c6bf0d62449c196831b042101a62c08b7f225611dc3be80690431012e0bc8ef101a60164780804b02ae06da025c1791de2000c06980291dfe11f471687e504e6012a069c00301a600a20abc15702f328d4003415782f205c40ab8ef700b23bd42048ef30f5a05fc88b8efc82f305c40ab8ef717e63bea0abc05902e23bd4204870102ae1c5c0b682b10b2a3be42288ef282e3000c022802880a7014c7f9400d8006) (ReplayFast.packedGroup 6 0x3c022800700661afc02c86b101a60202007c0370686017c02e80330d7e016400380690032010c02087e1001e1e7c29b8fff00fe1b4403087f1033a1ecc15a857d0aee012c04e80510902029c03b404380b201a429b8fff1fe200cc3688e5704361fc4030804280bf00dc02f80799fea001c7fd8bf31fe1017e00c803300b2009c022870303150176305888c8033001c01b805d000601647fa829b0c8e017c27680192012294c750401980b203343a78019009e396a034cffb1fe2013c74f405f80b2408c805804f1d51017601986b50d7e0d2c18d832b02f20c440b5838a80b300dc02c404980920c7402f405980b23fcc00180530f7a00cc20486bf0a42020c7be86b102da17343d98141056a3d2430085950b5a17442be83370696027402e8269041e1cd414b816b0cf1017602c848101a1012e1c988c88067001c0198059207640dc02e804b006e3fcc291800319a200a202ec03300b240941b0805d1d5a01040348071806e3fca034c059206e397c22e881280bb00cc02c9037011200dc7f9800300f23ef2019c00700ba009c0198063800602c202ec05d006600dc38d804680bb00cc003902a8067016404c806700d2414c01b8ff90006009c022905517e6410403f805d05b23c1c16384f700e239943cf8f830e523e8403185630066159c177871f1466105438287cb171901c6001840b007609dc22b8395053a2b7a02ec06700ba102423e808a80d301740338eb280030004778405d806e013c7fd804f00061f24013404f8df6131c208804f0fda115422b844f098e158c38982a505561c2c02e849100d239947e180030a6a3fe2034c0690faa02bc3814069881201c202ec4c70ac6017403440718d5e092435e80270006037c72b40698b66018a027c45500ba013c2b185e311724264031404f88aa115c227805d0112158c027861900d2414c24e80aa80d3113c26385b2809f39247d08fa5009e20dc0924063a08218647d0405d80ba00dc7fd8063014a1bec1f5406380c6017401b8ffe80bb018c00180cf00d201747e4406980c601a4263804505561d3c73590b5010a3d52034c0030211018e14687bd006e018c034812b010d018e01b80890126131c04d80030e9e019c2088e571ff2113c03882950d6a037c17f8062813700dc0498059053211e4033844f013605dc41b802681371d44155823d039a09cc1348f4e81273fec0018fc508f2024c04d40b1806e3fc2057c521015702ac01c80af000602c40038a351fe23dbc79f911f0536191c19b8e9f1cae12ec07e40b18162016401c80151fe902c651a8068815f1ae4204911701f502ae003808f1fe202961058ff48137016481c809980ce414204ac0591fe5021e02c8ff5010e05da047c05900290216008809881071afc1a187bb0c0102063d982b5018e1804102833703a101f65dc860080f707ac0964073865a449c1fb815080e31ad40be402b8d6e00aa037c01b015d01ae001872480d3000c7fa404f852a1ad435e86f50eb605f2017c4c7005d011e0038ff0807f000c0228026806f28d401c402f847a038438840078462145c017820d0c460a742c0856300d604a401b832703e60c542b080070f7a0cf435b8059080628c415c877d0f1e1abc023803f0e06043c38683e10642036401480150e560902023c5810ac21adc01b8327000e1ef451885630efa175402386610b2a091c5d18424808f00bc01b8315041a04a402c8047092209b40bb4047805e0834311829d0b02158c0358129006e0c9c0f983150ac2198400387bd067a1adc02c8403007e043c38683210b4628c415c8381013a1df43c786af0e0603641208028807f00bc2c085630ac2198431180070f7a016402386250c5228f201bc5810ac21adc3c18793061d00be317820d0c461adc21887b300d1001e317802f1ffe00bc31186d30b02301c35b806b00b2013c0ab8037089e0d742128725000e04a425a8ff5162e00fa01bc071009e01bc027815700e612d436986b700b2100c24a9117006d01ce02781570da61604603806b00b22e2c5bf8a9f0036165439280071fea0d3401f4071809e1b4c7fa806f8d6e160411880590806001c89e81df153e0d7413784a6809f04a42c08c07067a08c489585610b6a183403780ff0c86013a037c6b7225618340a28581180e16d419e8231084a02941af804f893a03aa01fd0111d463d0485b8fb0805f01640558059207a00bc3118e6a805f06dc5bf8595163a415200cce250e9e3a82004c299001200640f1801700aa07640178621065a01bc027809b010a456c14282a5007d00be0f1807d005e070c309806f83b2078c03e8017065a107c027858b033e02d2017d127037e00ba027c41f02ba0c3c2ee804e807f034c41490550ece4122017ca5f005e00fa02dc49105320026196807d03c61c341928017061e05741b4805b001202d417e82ea801301f40f180570012070c537841f0c72206430f4009861e05741b4841f0bba0c4400c807d02ce446c004804102de044c40c8222805f0064017800680cb01940378ff702ca27cc4aa805b08f2113c22b84551cae3fe400887351ff62fcc7fa8105035e0464039406fa24e188431f833702963dbc0b4859b10ea196c7788ff50106101c0698ffb0f2a3fe432b8e5680cb3ffc030c76705323fda010cff500de3cfc25d87671ffe2be41e28f90803f)))) (q (q (ReplayFast.packedGroup 5 0xcdc11b803900020fa420380271cc601043d2802b802a41342d2825e804f001c09182370072000401d88630e12412406e83150d621ecc39785db041d0096003823700720004022830f06260c540128e630946412441b8120804b001c11b80390002011402087a5002a413409085a50f55008611b8039000201140788f88803308dc01c8001008a10cc00c801f846e00e400080450ece3d543f2823700720004022827304f2024482a4019846e00e400080450ece188489383c701963ae402d838b02d6003600c87e480171d9c31f8f8880033fec0038ff7001a00b400f8ffd00023fd4276800b02763dba005c007003e3ff4006802d00023fd42768ff70ece3ffc2ce86e11f21000600380011fe23fdc11b800b0259007e0038ff7000201ec7f8400d800e3fdc0068e9f003e3fe401081271cad008600080d71fe1003600380011fe23fdc00d88e71de21d9c7ff86b7004a07ac3658027020e3fd47fe8ff91cae128c451804c8003001c0068e9f1fee08dc20587671ffe00ac7fa84070e0200840b68001058a03e47b7402b8972001c0b98ff6804308dc149802a801b02240108033001a001c01a4021800e131c7fb80210ece00b47ff803f062a29bc7c8806515de3cfa01fc23701460902010cffd000e3fdc0808020806b00847fb4033800e00b426387150e5608dc7fb87671ffe00047fa853907363fe2006c00708163fdc00f812d001a1cac0808ffb1fe23ff47fc883b1d3d00ae080802b0072003403f80ad03520a7434b875f1ff63fc47fe8ff91cae1d2c22e827d160617642e98b110aaa2c4a015c007007200347fb4001800e00e40068ff7001a00e4016800b0066056c7fd8ffd1ff2115407c873701523dbc74f800106a200ac0fe85a900d900ce0058039001a3fc2015c4070e021abc365802d00fe002c00680390e023fc43288ff880171c0435b81eb0c8200ac01f800a80570fa44aa8130801707ac01c800d0056002c01c800d04561cac32083ef057207ac02a805703da00cc7fd8ffd1d3e3cfc0608ff8806700e400680328057190411582b903d600e401a802b04860b6408d80e8807f20942e5875f099e0284214403380aa3e42016c071000e095c81a876700a5009e35b846b04ce1ecc46482f0801f001c02b8f4c800f003c0478006803309e482a400f801e02bc003400f801e001c35e802c801f003c01b8046801f003c033800f006e001c810804f17e63a941448ff4801f00dc04a40078066003c189830f000e1b0c0244007800e016400c803f00f1001e00783130066001c0068120800f001c00cc00f06260484019400780b214dc0038068801f016400c802700be) (q (ReplayFast.packedGroup 4 0x1adc00d904900de08943d986bf04ce055434f83370055006e11b80390e360002007c007046e00e4000800b0012003c00d840b01120104230809f11ce3e0401680190f82412200cc237007205ec000400b801208dc01c8001008a0064005827304ee1d9c0978e6a801708dc01c80010016006402286bf002a1ecc03e4019846e00e40008045001600643b39055017e00540a140198ece002c0168009046e00e400080451e1a415402084611cd619fc7c4400b801608dc01c80e30001002e0048237007204fc00040098012009411b80390002011401a8189004a0064005856b046e00e4000804507ae1e7c016801501e20efc153400b8012009411b8039000201140058025046e00e400080450955002601a801f02a6009411b8039000201143b38f5507d2188403980190012005c893834b0b1601fc0ec80330715007e003823700720004022801f01d900d60038027846e00e40818000803f0094091801e804b001c11b8039000202e40038025207e08dc01c80010fca001c11b8039000209cc13b82691cc6113c23a8041005a44bc7824025800e40a411b8039000200941eb879f0c7e00b473184e51e99009600382370072000402283e900fe00941a580271e9a03dc004801703b201cc1c5858b006708241d183a50166446a013c007004a) (ReplayFast.packedGroup 3 0x47e0866320510026004800100c63eea004c6b708060004331816900123f1c3b39117029100260ba8001801a002c11b80390002002402287670fca3ae413c905505da003a006c007004e08dc01c8001001a04fc0058767046e00e4000800b002a00640168045208e16f482d4019801a1acc2cc8237007200040068057008a006c7aa802102c20064735400d846e00e40008045001a006e3b3800b846e00e400087e5000e08dc01c800104f241240058007046e00e4000827304f209dc824812f1cc5003e11b803900021f9404b84108017001c81480091d62412c0dc802e8013001c005800f046e00e40048001008a))) (q (ReplayFast.packedGroup 2 0x3f1a007c00d0da200140058001003a1d9c3858fc909f21ecc893832d147d003600580090002003400e8017002205a47e18e9b1c9a1ccc0e28fbe801b002c000800d000600a401e8fc70ece3f241e68014801b00040b48013006e002c0048ff91e7e1a0c72b400b800e00047e08003006e3fda004c0070012) (q (ReplayFast.packedGroup 1 0x5a401485f10062239c7df806b011a3a6a001c00f00161d9c0028003006e3ffc0038005023e0032002c00d0da20004005870b0ece001401e8fc904ca) (ReplayFast.packedGroup 0 0x28001000601d40b440038006008a002c0030046000c00580090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36315 : (runProg 6 (evenMask 217) (s36315,get4 s36315 0) p36315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h57 h73 h85 h89 h118 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s36315 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u59 59),Z7588,(R u65 Z19 65)⟩,⟨Z740,Z5069,Z740,Z740⟩,⟨(R u96 Z1658 96),Z5786,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2327,Z6616,Z2327,Z2327⟩⟩,⟨⟨(R u65 Z231 65),Z3672,Z7799,(R u65 Z231 65)⟩,⟨Z1014,Z5213,Z1014,Z1014⟩,⟨Z1863,Z6004,Z1863,Z1863⟩,⟨(R u48 Z2467 48),(R Z6874 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z372,Z4742,Z372,Z372⟩,⟨(R u96 Z1244 96),Z5377,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,Z6178,Z2006,Z2006⟩,⟨(R u113 Z2724 113),(R (R Z7109 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z565,Z4903,Z565,Z565⟩,⟨Z1502,Z5563,Z1502,Z1502⟩,⟨(R u122 Z2170 122),Z6412,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7336 u21 21) u85 85),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 (R u96 Z3310 96) 112),(R Z7618 u118 118),(R u65 Z71 65)⟩,⟨Z774,Z5104,Z774,Z774⟩,⟨Z1756,Z5834,Z1756,Z1756⟩,⟨Z2343,Z6698,Z2343,Z2343⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1040,Z5258,Z1040,Z1040⟩,⟨Z1905,Z6046,Z1905,Z1905⟩,⟨(R u112 Z2487 112),Z6961,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z405,Z4767,Z405,Z405⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5416,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2025,Z6230,Z2025,Z2025⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7146,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z617,Z4929,Z617,Z617⟩,⟨(R u96 Z1546 96),Z5649,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2217,(R (R Z6457 u21 21) u85 85),Z2217,Z2217⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z7428 u21 21) u85 85),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z160,Z3437,(R (R Z7661 u21 21) u85 85),Z160⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5141,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1800,Z5869,Z1800,Z1800⟩,⟨(R u112 Z2385 112),Z6758,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1148,Z5291,Z1148,Z1148⟩,⟨Z1936,Z6078,Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z7001,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,Z4805,Z502,Z502⟩,⟨(R u89 Z1389 89),Z5476,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2061 112),Z6290,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2836,Z7218,Z2836,Z2836⟩⟩,⟨⟨(R Z665 u73 73),Z4981,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1580 32),Z5708,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2248 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R (R Z7505 u21 21) u85 85),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z181,Z3564,Z7741,Z181⟩,⟨Z967,Z5178,Z967,Z967⟩,⟨Z1839,Z5962,Z1839,Z1839⟩,⟨(R u112 Z2428 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨(R u32 Z1203 32),Z5332,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1973 u118 118),Z6130,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2660,(R (R Z7083 u21 21) u85 85),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4860,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1431 32),Z5511,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6348,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2890 u118 118),(R (R Z7295 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z697,Z5053,Z697,Z697⟩,⟨(R u32 Z1633 32),Z5749,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2287 112),Z6575,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,Z7540,Z3151,Z3151⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3236 u59 59),(R Z7592 u118 118),(R u65 Z27 65)⟩,⟨Z744,Z5077,Z744,Z744⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5794,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2331,(R Z6636 u118 118),Z2331,Z2331⟩⟩,⟨⟨Z247,Z3708,Z7814,Z247⟩,⟨Z1022,Z5224,Z1022,Z1022⟩,⟨Z1867,Z6014,Z1867,Z1867⟩,⟨(R u112 Z2474 112),Z6893,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z379,Z4750,Z379,Z379⟩,⟨(R u89 Z1281 89),Z5386,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2013,(R (R Z6186 u21 21) u85 85),Z2013,Z2013⟩,⟨Z2750,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2750,Z2750⟩⟩,⟨⟨Z579,Z4907,Z579,Z579⟩,⟨(R u89 Z1511 89),Z5574,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2177,Z6420,Z2177,Z2177⟩,⟨(R u123 Z3030 123),(R (R Z7342 u21 21) u85 85),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R (R Z7645 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5110,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,Z5848,Z1761,Z1761⟩,⟨(R u48 Z2350 48),Z6727,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,⟨Z1113,Z5262,Z1113,Z1113⟩,⟨Z1912,(R (R Z6054 u21 21) u85 85),Z1912,Z1912⟩,⟨(R u113 Z2511 113),Z6967,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z475,Z4774,Z475,Z475⟩,⟨(R u89 Z1341 89),Z5427,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨Z2821,(R Z7158 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z628,Z4937,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5669,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u123 Z2225 123),(R (R Z6462 u21 21) u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7456 u118 118),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3454,(R (R Z7667 u21 21) u85 85),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z926,Z5145,Z926,Z926⟩,⟨Z1814,Z5883,Z1814,Z1814⟩,⟨(R u112 Z2389 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z3879,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1173,Z5304,Z1173,Z1173⟩,⟨Z1946,Z6088,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z7009,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z506 u73 73),Z4814,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1398 89),Z5484,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2070 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R (R Z7229 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R Z670 u73 73),Z5007,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1600 96),Z5723,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2255 48),Z6536,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R (R Z7511 u21 21) u85 85),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z185,Z3579,(R Z7749 u118 118),Z185⟩,⟨Z980,Z5186,Z980,Z980⟩,⟨Z1846,Z5978,Z1846,Z1846⟩,⟨(R u112 Z2432 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z348,Z4576,Z348,Z348⟩,⟨(R u32 Z1215 32),Z5342,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨Z2671,Z7088,Z2671,Z2671⟩⟩,⟨⟨Z545,Z4868,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5537,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2138,(R (R Z6356 u21 21) u85 85),Z2138,Z2138⟩,⟨(R u122 Z2983 122),Z7313,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z714,Z5057,Z714,Z714⟩,⟨(R u96 Z1646 96),Z5757,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2305,(R Z6584 u118 118),Z2305,Z2305⟩,⟨(R Z3156 u121 121),Z7548,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3264,(R Z7600 u118 118),(R u65 Z63 65)⟩,⟨Z749,Z5091,Z749,Z749⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5811,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2335,Z6658,Z2335,Z2335⟩⟩,⟨⟨Z267,Z3719,Z267,Z267⟩,⟨Z1028,Z5230,Z1028,Z1028⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u112 Z2478 112),Z6909,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z386,Z4754,Z386,Z386⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5399,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2017,Z6198,Z2017,Z2017⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7129,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z593,Z4913,Z593,Z593⟩,⟨(R u32 Z1522 32),Z5582,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u122 Z2182 122),Z6428,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 Z3034 123),(R (R Z7411 u21 21) u85 85),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R (R Z7651 u21 21) u85 85),(R u65 Z127 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5122,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨(R u48 Z2361 48),Z6740,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,⟨Z1133,Z5266,Z1133,Z1133⟩,⟨Z1922,Z6064,Z1922,Z1922⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z6975 u21 21) u85 85),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R (R Z482 u9 9) u138 138),Z4785,(R (R Z482 u9 9) u138 138),(R (R Z482 u9 9) u138 138)⟩,⟨(R u122 Z1351 122),Z5460,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2039 48),Z6254,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2828,Z7175,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4948,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1560 96),Z5692,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u123 Z2229 123),(R (R Z6468 u21 21) u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3078 u58 58),Z7492,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨Z173,Z3460,(R (R (R Z7673 u21 21) u85 85) u118 118),Z173⟩,⟨(R Z932 u81 81),Z5154,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1819,Z5922,Z1819,Z1819⟩,⟨(R u48 Z2404 48),Z6798,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z330,Z3883,Z330,Z330⟩,⟨Z1192,Z5308,Z1192,Z1192⟩,⟨Z1954,Z6104,Z1954,Z1954⟩,⟨Z2628,(R Z7027 u118 118),Z2628,Z2628⟩⟩,⟨⟨(R Z510 u73 73),Z4820,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5494,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2079,Z6314,Z2079,Z2079⟩,⟨Z2862,(R (R (R Z7233 u21 21) u85 85) u118 118),Z2862,Z2862⟩⟩,⟨⟨Z678,Z5019,Z678,Z678⟩,⟨(R u96 Z1604 96),Z5733,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2269 112),(R Z6552 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,Z7525,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z189,Z3617,(R Z7771 u118 118),Z189⟩,⟨(R Z988 u81 81),Z5193,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,(R (R Z5984 u21 21) u85 85),Z1852,Z1852⟩,⟨(R u112 Z2436 112),Z6842,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z352,Z4724,Z352,Z352⟩,⟨(R u32 Z1221 32),Z5360,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1991,Z6148,Z1991,Z1991⟩,⟨Z2675,(R (R Z7095 u21 21) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z555,Z4874,Z555,Z555⟩,⟨(R u96 Z1456 96),Z5545,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2159 u58 58),Z6378,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2987 122),Z7322,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z721,Z5061,Z721,Z721⟩,⟨(R u96 Z1650 96),Z5765,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2311,Z6600,Z2311,Z2311⟩,⟨Z3167,(R (R Z7568 u21 21) u85 85),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u48 (R u32 Z3284 32) 48),Z7608,(R u65 Z67 65)⟩,⟨Z765,Z5097,Z765,Z765⟩,⟨Z1750,Z5816,Z1750,Z1750⟩,⟨Z2339,(R Z6674 u118 118),Z2339,Z2339⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3759,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1036,Z5247,Z1036,Z1036⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6038,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2482 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z398,Z4759,Z398,Z398⟩,⟨(R (R Z1330 u25 25) u58 58),Z5412,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2021,Z6212,Z2021,Z2021⟩,⟨Z2796,Z7136,Z2796,Z2796⟩⟩,⟨⟨Z612,Z4922,Z612,Z612⟩,⟨(R u32 Z1532 32),Z5586,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2202,Z6448,Z2202,Z2202⟩,⟨(R u123 Z3044 123),(R (R Z7424 u21 21) u85 85),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨Z139,Z3399,(R (R (R Z7655 u21 21) u85 85) u118 118),Z139⟩,⟨Z894,Z5137,Z894,Z894⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5864,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2375 112),Z6749,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z297,Z3863,Z297,Z297⟩,⟨(R (R Z1144 u85 85) u118 118),Z5277,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1930,Z6073,Z1930,Z1930⟩,⟨(R u122 (R u113 Z2557 113) 122),(R (R Z6981 u21 21) u85 85),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z498,Z4795,Z498,Z498⟩,⟨(R Z1381 u25 25),Z5470,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2047 48),Z6272,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2832,(R (R Z7203 u21 21) u85 85),Z2832,Z2832⟩⟩,⟨⟨Z653,Z4965,Z653,Z653⟩,⟨(R u32 Z1575 32),Z5702,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2233,(R (R (R Z6473 u21 21) u85 85) u118 118),Z2233,Z2233⟩,⟨(R u123 Z3086 123),Z7500,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨Z177,Z3512,(R (R (R Z7681 u21 21) u85 85) u118 118),Z177⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5167,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨(R u48 Z2408 48),Z6808,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,⟨(R Z1197 u85 85),Z5318,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1963,Z6120,Z1963,Z1963⟩,⟨Z2648,Z7068,Z2648,Z2648⟩⟩,⟨⟨Z522,Z4840,Z522,Z522⟩,⟨(R u32 Z1420 32),Z5503,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2872,Z7257,Z2872,Z2872⟩⟩,⟨⟨Z692,Z5042,Z692,Z692⟩,⟨(R u96 Z1608 96),Z5745,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2279 112),Z6570,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R Z7534 u118 118),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z193,Z3652,Z7778,Z193⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨Z1857,Z5996,Z1857,Z1857⟩,⟨(R u48 Z2461 48),Z6859,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z357,Z4735,Z357,Z357⟩,⟨(R u96 Z1236 96),Z5369,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1999,Z6166,Z1999,Z1999⟩,⟨Z2679,Z7101,Z2679,Z2679⟩⟩,⟨⟨(R Z560 u73 73),Z4889,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1476,Z5557,Z1476,Z1476⟩,⟨Z2166,(R (R Z6401 u21 21) u85 85),Z2166,Z2166⟩,⟨(R u122 Z2991 122),Z7331,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u96 Z1654 96),Z5779,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2315,Z6608,Z2315,Z2315⟩,⟨(R u122 Z3190 122),(R (R Z7572 u21 21) u85 85),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3233 u59 59),Z7589,(R u65 Z20 65)⟩,⟨Z741,Z5070,Z741,Z741⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5787,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2328,Z6628,Z2328,Z2328⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R Z7803 u118 118),(R u65 Z233 65)⟩,⟨Z1015,Z5217,Z1015,Z1015⟩,⟨Z1864,Z6006,Z1864,Z1864⟩,⟨(R u48 Z2471 48),Z6887,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z374,Z4746,Z374,Z374⟩,⟨(R u96 Z1245 96),Z5378,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z6180,Z2007,Z2007⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7110 u21 21) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z567,Z4904,Z567,Z567⟩,⟨(R u89 Z1504 89),Z5564,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2171,Z6414,Z2171,Z2171⟩,⟨(R u122 (R Z2996 u121 121) 122),(R (R Z7337 u21 21) u85 85),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z87,Z3331,(R Z7623 u118 118),Z87⟩,⟨Z775,Z5105,Z775,Z775⟩,⟨Z1757,Z5835,Z1757,Z1757⟩,⟨Z2344,Z6700,Z2344,Z2344⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨Z1041,Z5259,Z1041,Z1041⟩,⟨Z1906,Z6048,Z1906,Z1906⟩,⟨(R u113 Z2506 113),Z6962,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z4768,Z459,Z459⟩,⟨(R u89 Z1338 89),Z5417,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2026,Z6232,Z2026,Z2026⟩,⟨Z2815,(R Z7147 u118 118),Z2815,Z2815⟩⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5652,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u123 Z2218 123),(R (R Z6458 u21 21) u85 85),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z161,Z3439,(R (R (R Z7662 u21 21) u85 85) u118 118),Z161⟩,⟨Z920,Z5142,Z920,Z920⟩,⟨Z1809,Z5870,Z1809,Z1809⟩,⟨(R u112 Z2386 112),Z6764,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z309,Z3876,Z309,Z309⟩,⟨Z1165,Z5293,Z1165,Z1165⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z7002,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z503,Z4807,Z503,Z503⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5477,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u112 Z2064 112),Z6294,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2837,Z7219,Z2837,Z2837⟩⟩,⟨⟨(R Z666 u73 73),Z4992,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1581 32),Z5713,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2249 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R (R Z7506 u21 21) u85 85),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z182,Z3566,Z7744,Z182⟩,⟨Z968,Z5183,Z968,Z968⟩,⟨Z1843,Z5964,Z1843,Z1843⟩,⟨(R u112 Z2429 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z345,Z4392,Z345,Z345⟩,⟨(R u32 Z1209 32),Z5334,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1974 u118 118),Z6132,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2664,Z7085,Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4861,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1432 32),Z5522,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6350,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2891,Z7301,Z2891,Z2891⟩⟩,⟨⟨Z702,Z5054,Z702,Z702⟩,⟨(R u32 Z1642 32),Z5750,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2295,Z6576,Z2295,Z2295⟩,⟨(R Z3152 u121 121),Z7542,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u123 Z3248 123),Z7593,(R u65 Z30 65)⟩,⟨Z745,Z5078,Z745,Z745⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨Z2332,Z6640,Z2332,Z2332⟩⟩,⟨⟨Z261,Z3710,(R Z7833 u118 118),Z261⟩,⟨Z1024,Z5225,Z1024,Z1024⟩,⟨Z1868,Z6016,Z1868,Z1868⟩,⟨(R u112 Z2475 112),Z6894,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z380,Z4751,Z380,Z380⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5388,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2014,(R (R Z6188 u21 21) u85 85),Z2014,Z2014⟩,⟨Z2754,(R (R Z7114 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z588,Z4910,Z588,Z588⟩,⟨(R Z1516 u85 85),Z5576,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u122 Z2178 122),Z6422,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u123 Z3031 123),Z7356,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R (R Z7646 u21 21) u85 85),(R u65 Z118 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5111,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,Z5849,Z1762,Z1762⟩,⟨(R u48 Z2351 48),Z6734,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨Z1114,Z5263,Z1114,Z1114⟩,⟨Z1918,(R (R Z6055 u21 21) u85 85),Z1918,Z1918⟩,⟨(R u113 Z2513 113),(R (R Z6972 u21 21) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z4775,Z478,Z478⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5430,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2032 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2822,Z7159,Z2822,Z2822⟩⟩,⟨⟨Z634,Z4938,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5671,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2226,(R (R Z6464 u21 21) u85 85),Z2226,Z2226⟩,⟨(R (R Z3074 u58 58) u59 59),(R Z7479 u118 118),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3455,(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z927,Z5146,Z927,Z927⟩,⟨Z1815,Z5887,Z1815,Z1815⟩,⟨(R u112 Z2390 112),Z6787,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z3880,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1180,Z5305,Z1180,Z1180⟩,⟨Z1948,Z6098,Z1948,Z1948⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7017 u118 118),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R Z507 u73 73),Z4816,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5486,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2071 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2841,(R (R Z7230 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z671,Z5014,Z671,Z671⟩,⟨(R u96 Z1601 96),Z5727,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2259 48),Z6540,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3117 57),Z7522,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z186,Z3614,Z7755,Z186⟩,⟨(R Z984 u81 81),Z5189,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R u112 Z2433 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z349,Z4676,Z349,Z349⟩,⟨(R u32 Z1216 32),Z5351,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,Z6140,Z1981,Z1981⟩,⟨Z2672,(R Z7090 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z546,Z4870,Z546,Z546⟩,⟨(R u96 Z1450 96),Z5538,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,Z6362,Z2145,Z2145⟩,⟨(R u122 Z2984 122),Z7316,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z715,Z5058,Z715,Z715⟩,⟨(R u96 Z1647 96),Z5758,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2306,Z6586,Z2306,Z2306⟩,⟨(R Z3157 u121 121),Z7553,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u48 (R u32 Z3274 32) 48),Z7601,(R u65 Z64 65)⟩,⟨Z761,Z5093,Z761,Z761⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5812,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2336,Z6660,Z2336,Z2336⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3724,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1029,Z5236,Z1029,Z1029⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6032,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u112 Z2479 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z389,Z4756,Z389,Z389⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5404,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2018,Z6202,Z2018,Z2018⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7131,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z600,Z4916,Z600,Z600⟩,⟨(R u32 Z1523 32),Z5583,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2184,(R Z6432 u118 118),Z2184,Z2184⟩,⟨(R u123 Z3035 123),Z7415,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,(R (R Z7652 u21 21) u85 85),(R u65 Z128 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5127,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5859,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2362 48),Z6741,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z294,Z3860,Z294,Z294⟩,⟨Z1138,Z5267,Z1138,Z1138⟩,⟨Z1923,Z6066,Z1923,Z1923⟩,⟨(R u113 Z2551 113),(R (R Z6976 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4789,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u122 Z1352 122),Z5463,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2041 48),Z6256,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2829,(R (R Z7176 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4952,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1561 96),Z5693,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2230,(R (R Z6469 u21 21) u85 85),Z2230,Z2230⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7493,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩⟩,⟨⟨⟨Z174,Z3462,(R (R Z7674 u21 21) u85 85),Z174⟩,⟨(R Z933 u81 81),Z5156,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1820,Z5930,Z1820,Z1820⟩,⟨(R u48 Z2405 48),Z6799,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨Z1193,Z5309,Z1193,Z1193⟩,⟨Z1955,Z6108,Z1955,Z1955⟩,⟨Z2645,Z7039,Z2645,Z2645⟩⟩,⟨⟨Z512,Z4821,Z512,Z512⟩,⟨(R u123 Z1404 123),Z5499,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2083,Z6320,Z2083,Z2083⟩,⟨Z2864,(R (R Z7234 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z679,Z5025,Z679,Z679⟩,⟨(R u96 Z1605 96),Z5738,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2273 112),Z6556,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,Z7527,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z190,Z3618,Z7772,Z190⟩,⟨Z989,Z5194,Z989,Z989⟩,⟨Z1853,Z5990,Z1853,Z1853⟩,⟨(R u112 Z2437 112),Z6848,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z353,Z4732,Z353,Z353⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,(R Z6152 u118 118),Z1993,Z1993⟩,⟨Z2676,Z7097,Z2676,Z2676⟩⟩,⟨⟨Z557,Z4875,Z557,Z557⟩,⟨(R u96 Z1457 96),Z5547,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2162 u58 58),Z6380,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2988 122),Z7324,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z723,Z5062,Z723,Z723⟩,⟨(R u96 Z1651 96),Z5767,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2312,Z6602,Z2312,Z2312⟩,⟨(R Z3179 u58 58),(R (R Z7569 u21 21) u85 85),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u112 (R u96 Z3300 96) 112),Z7611,(R u65 Z68 65)⟩,⟨Z771,Z5098,Z771,Z771⟩,⟨Z1751,Z5828,Z1751,Z1751⟩,⟨Z2340,(R Z6676 u118 118),Z2340,Z2340⟩⟩,⟨⟨Z276,Z3760,Z276,Z276⟩,⟨Z1037,Z5248,Z1037,Z1037⟩,⟨Z1899,Z6040,Z1899,Z1899⟩,⟨(R u112 Z2483 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z401,Z4760,Z401,Z401⟩,⟨(R Z1333 u58 58),Z5413,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2022,(R Z6214 u118 118),Z2022,Z2022⟩,⟨Z2797,Z7138,Z2797,Z2797⟩⟩,⟨⟨Z613,Z4923,Z613,Z613⟩,⟨(R u32 Z1533 32),Z5597,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2204,(R (R Z6453 u21 21) u85 85),Z2204,Z2204⟩,⟨(R u123 Z3045 123),(R (R Z7425 u21 21) u85 85),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨Z141,Z3433,(R (R Z7656 u21 21) u85 85),Z141⟩,⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5138,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨(R u112 Z2376 112),Z6750,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z298,Z3864,Z298,Z298⟩,⟨(R (R Z1145 u85 85) u118 118),Z5280,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1931,Z6074,Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z6993,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z4799,Z499,Z499⟩,⟨(R (R Z1383 u25 25) u59 59),Z5471,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u48 Z2048 48),(R Z6274 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,Z7209,Z2833,Z2833⟩⟩,⟨⟨Z658,Z4969,Z658,Z658⟩,⟨(R u32 Z1576 32),Z5704,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u123 Z2235 123),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 Z3087 123),(R (R Z7502 u21 21) u85 85),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨Z178,Z3514,(R (R Z7684 u21 21) u85 85),Z178⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5171,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R u48 Z2409 48),(R Z6813 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z335,Z4148,Z335,Z335⟩,⟨(R Z1198 u85 85),Z5323,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1968,(R (R Z6121 u21 21) u85 85),Z1968,Z1968⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7070 u21 21) u85 85),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z531,Z4848,Z531,Z531⟩,⟨(R u32 Z1425 32),Z5505,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6328,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2873,Z7258,Z2873,Z2873⟩⟩,⟨⟨Z693,Z5047,Z693,Z693⟩,⟨(R u32 Z1627 32),Z5746,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2280 112),Z6572,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,Z7535,Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3656,(R Z7787 u118 118),(R u65 Z221 65)⟩,⟨Z999,Z5204,Z999,Z999⟩,⟨Z1858,Z5998,Z1858,Z1858⟩,⟨(R u48 Z2462 48),Z6862,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z359,Z4736,Z359,Z359⟩,⟨(R u96 Z1238 96),Z5370,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2001,Z6168,Z2001,Z2001⟩,⟨Z2680,(R Z7102 u118 118),Z2680,Z2680⟩⟩,⟨⟨(R Z561 u73 73),Z4900,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1482,Z5560,Z1482,Z1482⟩,⟨Z2167,(R (R Z6402 u21 21) u85 85),Z2167,Z2167⟩,⟨(R u122 Z2992 122),(R (R Z7333 u21 21) u85 85),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u96 Z1655 96),Z5783,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2317,(R Z6610 u118 118),Z2317,Z2317⟩,⟨(R u122 Z3191 122),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u59 59),Z7590,(R u65 Z23 65)⟩,⟨Z742,Z5071,Z742,Z742⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5788,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2329,Z6630,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z238 65),Z3677,Z7804,(R u65 Z238 65)⟩,⟨Z1018,Z5221,Z1018,Z1018⟩,⟨Z1865,Z6008,Z1865,Z1865⟩,⟨(R u112 Z2472 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z377,Z4747,Z377,Z377⟩,⟨(R u96 Z1247 96),Z5380,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2009,Z6182,Z2009,Z2009⟩,⟨Z2748,(R (R Z7111 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z568,Z4905,Z568,Z568⟩,⟨(R u89 Z1505 89),Z5565,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u122 Z2172 122),Z6416,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3333,(R (R Z7643 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z777,Z5106,Z777,Z777⟩,⟨Z1759,Z5836,Z1759,Z1759⟩,⟨Z2345,Z6718,Z2345,Z2345⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨Z1907,Z6050,Z1907,Z1907⟩,⟨(R u113 Z2507 113),Z6965,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z4769,Z471,Z471⟩,⟨(R u89 Z1339 89),Z5422,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2027,Z6236,Z2027,Z2027⟩,⟨Z2817,Z7152,Z2817,Z2817⟩⟩,⟨⟨Z621,Z4933,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5658,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2223 123),(R (R Z6460 u21 21) u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R (R Z7430 u21 21) u85 85),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3451,(R (R Z7663 u21 21) u85 85),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z922,Z5143,Z922,Z922⟩,⟨Z1812,Z5871,Z1812,Z1812⟩,⟨(R u112 Z2387 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z310,Z3877,Z310,Z310⟩,⟨Z1166,Z5298,Z1166,Z1166⟩,⟨Z1941,(R Z6084 u118 118),Z1941,Z1941⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z7004 u118 118),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z504,Z4810,Z504,Z504⟩,⟨(R u123 Z1395 123),Z5478,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2065 112),Z6298,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2838,Z7221,Z2838,Z2838⟩⟩,⟨⟨(R Z667 u73 73),Z5001,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1582 32),Z5720,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2253 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3111 57),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨Z183,Z3568,Z7747,Z183⟩,⟨Z972,Z5184,Z972,Z972⟩,⟨Z1844,Z5970,Z1844,Z1844⟩,⟨(R u112 Z2430 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z346,Z4512,Z346,Z346⟩,⟨(R u32 Z1210 32),Z5336,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1975 u118 118),Z6134,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2668,Z7086,Z2668,Z2668⟩⟩,⟨⟨Z543,Z4862,Z543,Z543⟩,⟨(R u96 Z1440 96),Z5524,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6353 u21 21) u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2892 u118 118),(R (R Z7308 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z705,Z5055,Z705,Z705⟩,⟨(R u96 Z1644 96),Z5752,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2302,Z6578,Z2302,Z2302⟩,⟨(R Z3153 u121 121),Z7545,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R u123 Z3255 123),Z7597,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z747,Z5083,Z747,Z747⟩,⟨Z1723,Z5808,Z1723,Z1723⟩,⟨Z2333,Z6652,Z2333,Z2333⟩⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨Z1025,Z5227,Z1025,Z1025⟩,⟨Z1869,Z6026,Z1869,Z1869⟩,⟨(R u112 Z2476 112),(R Z6896 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z382,Z4752,Z382,Z382⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5393,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2015,Z6194,Z2015,Z2015⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7117 u21 21) u85 85),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z590,Z4911,Z590,Z590⟩,⟨(R u32 Z1520 32),Z5579,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u122 Z2179 122),Z6424,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 Z3032 123),(R (R Z7399 u21 21) u85 85),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,(R (R (R Z7647 u21 21) u85 85) u118 118),(R u65 Z125 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5114,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,Z5850,Z1763,Z1763⟩,⟨(R u48 Z2352 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z291,Z3831,Z291,Z291⟩,⟨Z1115,Z5264,Z1115,Z1115⟩,⟨Z1919,(R (R Z6056 u21 21) u85 85),Z1919,Z1919⟩,⟨(R u113 Z2516 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4779,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5453,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u48 Z2035 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2823,(R Z7163 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4942,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1558 96),Z5679,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u123 Z2227 123),(R (R Z6465 u21 21) u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7489 u21 21) u85 85),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u132 132),Z3456,(R (R Z7669 u21 21) u85 85),(R (R Z166 u3 3) u132 132)⟩,⟨(R Z930 u81 81),Z5147,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1817,(R (R Z5906 u21 21) u85 85),Z1817,Z1817⟩,⟨(R u48 Z2402 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z3881,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1181,Z5306,Z1181,Z1181⟩,⟨Z1950,Z6100,Z1950,Z1950⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7018,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R Z508 u73 73),Z4817,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1400 89),Z5487,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2073 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2843,(R (R Z7231 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z676,Z5015,Z676,Z676⟩,⟨(R u96 Z1602 96),Z5728,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2260 48),Z6546,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3118 57),Z7523,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z187,Z3615,Z7769,Z187⟩,⟨(R Z985 u81 81),Z5191,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1848,(R (R Z5981 u21 21) u85 85),Z1848,Z1848⟩,⟨(R u112 Z2434 112),Z6840,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z350,Z4716,Z350,Z350⟩,⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1989,Z6142,Z1989,Z1989⟩,⟨Z2673,Z7091,Z2673,Z2673⟩⟩,⟨⟨Z547,Z4872,Z547,Z547⟩,⟨(R u96 Z1451 96),Z5541,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨(R u122 Z2985 122),Z7319,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z718,Z5059,Z718,Z718⟩,⟨(R u96 Z1648 96),Z5759,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2308,Z6588,Z2308,Z2308⟩,⟨Z3158,(R Z7557 u118 118),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u48 (R u32 Z3280 32) 48),Z7605,(R u65 Z65 65)⟩,⟨Z763,Z5094,Z763,Z763⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5813,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2337,Z6670,Z2337,Z2337⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3733,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1031,Z5237,Z1031,Z1031⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6034,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),Z6925,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z391,Z4757,Z391,Z391⟩,⟨Z1307,Z5408,Z1307,Z1307⟩,⟨Z2019,Z6206,Z2019,Z2019⟩,⟨Z2787,(R Z7132 u118 118),Z2787,Z2787⟩⟩,⟨⟨Z606,Z4920,Z606,Z606⟩,⟨(R u32 Z1530 32),Z5584,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨(R u123 Z3042 123),Z7416,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,(R (R Z7653 u21 21) u85 85),(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5128,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5862,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2363 48),Z6742,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R Z1142 u85 85),Z5269,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R u113 Z2552 113),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4790,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u122 Z1353 122),Z5464,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2044 48),Z6264,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2830,(R (R Z7190 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z647,Z4957,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5697,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u123 Z2231 123),(R (R Z6470 u21 21) u85 85),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7494,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩⟩,⟨⟨⟨Z175,Z3465,(R (R Z7677 u21 21) u85 85),Z175⟩,⟨(R Z934 u81 81),Z5157,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1821,(R Z5934 u118 118),Z1821,Z1821⟩,⟨(R u48 Z2406 48),Z6802,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z332,Z3885,Z332,Z332⟩,⟨(R Z1195 u85 85),Z5310,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1957,Z6112,Z1957,Z1957⟩,⟨Z2646,(R (R Z7041 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z518,Z4828,Z518,Z518⟩,⟨(R u123 Z1406 123),Z5501,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u57 Z2086 57),Z6322,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,(R (R Z7237 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z680,Z5027,Z680,Z680⟩,⟨(R u96 Z1606 96),Z5743,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2274 112),Z6566,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,Z7531,Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z191,Z3619,Z7776,Z191⟩,⟨Z991,Z5197,Z991,Z991⟩,⟨Z1854,Z5992,Z1854,Z1854⟩,⟨(R u48 Z2457 48),Z6850,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z354,Z4733,Z354,Z354⟩,⟨(R u96 Z1232 96),Z5363,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1994,Z6154,Z1994,Z1994⟩,⟨Z2677,Z7098,Z2677,Z2677⟩⟩,⟨⟨Z558,Z4878,Z558,Z558⟩,⟨(R u96 Z1458 96),Z5548,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2164,(R Z6384 u118 118),Z2164,Z2164⟩,⟨(R u122 Z2989 122),Z7325,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5775,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2313,Z6604,Z2313,Z2313⟩,⟨(R Z3181 u58 58),(R (R Z7570 u21 21) u85 85),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u112 (R u96 Z3306 96) 112),(R Z7613 u118 118),(R u65 Z69 65)⟩,⟨Z772,Z5101,Z772,Z772⟩,⟨Z1753,Z5832,Z1753,Z1753⟩,⟨Z2341,(R Z6686 u118 118),Z2341,Z2341⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨Z1038,Z5253,Z1038,Z1038⟩,⟨Z1900,Z6042,Z1900,Z1900⟩,⟨(R u112 Z2484 112),(R Z6954 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z403,Z4762,Z403,Z403⟩,⟨(R u89 Z1335 89),Z5414,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2023,(R Z6216 u118 118),Z2023,Z2023⟩,⟨Z2807,Z7139,Z2807,Z2807⟩⟩,⟨⟨Z614,Z4926,Z614,Z614⟩,⟨(R u32 Z1534 32),Z5603,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2212 u59 59),(R (R Z6454 u21 21) u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R (R Z7426 u21 21) u85 85),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z158,Z3434,(R (R Z7659 u21 21) u85 85),Z158⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5139,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1797,Z5866,Z1797,Z1797⟩,⟨(R u112 Z2377 112),Z6751,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z299,Z3873,Z299,Z299⟩,⟨(R (R Z1146 u85 85) u118 118),Z5287,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1932,Z6075,Z1932,Z1932⟩,⟨(R u113 Z2602 113),Z6994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z500,Z4801,Z500,Z500⟩,⟨(R (R Z1386 u25 25) u59 59),Z5472,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨(R u48 Z2050 48),(R Z6276 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2834,Z7211,Z2834,Z2834⟩⟩,⟨⟨Z659,Z4971,Z659,Z659⟩,⟨(R u32 Z1578 32),Z5706,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2237,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2237,Z2237⟩,⟨Z3105,(R (R Z7503 u21 21) u85 85),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z179,Z3533,Z7734,Z179⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5173,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1834,Z5958,Z1834,Z1834⟩,⟨(R u48 Z2410 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z336,Z4172,Z336,Z336⟩,⟨Z1199,Z5326,Z1199,Z1199⟩,⟨(R Z1971 u118 118),(R (R Z6122 u21 21) u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7072,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4849,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1426 32),Z5506,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2110,(R Z6332 u118 118),Z2110,Z2110⟩,⟨Z2876,(R Z7260 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z694,Z5050,Z694,Z694⟩,⟨(R u32 Z1628 32),Z5747,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2281 112),Z6573,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3146,Z7538,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3658,Z7797,(R u65 Z225 65)⟩,⟨Z1005,Z5207,Z1005,Z1005⟩,⟨Z1859,Z6000,Z1859,Z1859⟩,⟨(R u48 Z2465 48),Z6863,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z360,Z4737,Z360,Z360⟩,⟨(R u96 Z1241 96),Z5373,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2002,Z6174,Z2002,Z2002⟩,⟨(R u113 Z2718 113),Z7103,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z562 u73 73),Z4901,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1498 89),Z5561,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u122 Z2168 122),(R (R Z6404 u21 21) u85 85),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z7334 u21 21) u85 85),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z738,Z5067,Z738,Z738⟩,⟨(R u96 Z1656 96),Z5784,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2319,(R Z6612 u118 118),Z2319,Z2319⟩,⟨(R Z3208 u118 118),(R (R Z7574 u21 21) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3235,Z7591,(R u65 Z24 65)⟩,⟨Z743,Z5072,Z743,Z743⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5792,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2330,Z6632,Z2330,Z2330⟩⟩,⟨⟨(R Z244 u85 85),Z3680,(R Z7808 u118 118),(R Z244 u85 85)⟩,⟨Z1019,Z5223,Z1019,Z1019⟩,⟨Z1866,(R Z6012 u118 118),Z1866,Z1866⟩,⟨(R u112 Z2473 112),Z6892,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z378,Z4749,Z378,Z378⟩,⟨Z1250,Z5381,Z1250,Z1250⟩,⟨Z2010,(R (R Z6185 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2749,(R (R Z7112 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z574,Z4906,Z574,Z574⟩,⟨Z1508,Z5573,Z1508,Z1508⟩,⟨(R u122 Z2176 122),Z6418,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2998 122),(R (R Z7339 u21 21) u85 85),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3335,(R (R Z7644 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5107,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,Z5837,Z1760,Z1760⟩,⟨(R u48 Z2349 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z287,Z3828,Z287,Z287⟩,⟨Z1108,Z5261,Z1108,Z1108⟩,⟨Z1911,(R (R Z6053 u21 21) u85 85),Z1911,Z1911⟩,⟨(R u113 Z2509 113),(R Z6966 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z472,Z4773,Z472,Z472⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5423,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2028,Z6238,Z2028,Z2028⟩,⟨Z2818,(R Z7153 u118 118),Z2818,Z2818⟩⟩,⟨⟨Z622,Z4936,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5668,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2224,(R (R Z6461 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3052,(R (R Z7433 u21 21) u85 85),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3452,(R (R Z7666 u21 21) u85 85),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z923,Z5144,Z923,Z923⟩,⟨Z1813,Z5872,Z1813,Z1813⟩,⟨(R u112 Z2388 112),Z6773,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z320,Z3878,Z320,Z320⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z1943,Z6086,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7005,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z505,Z4812,Z505,Z505⟩,⟨(R u89 Z1397 89),Z5480,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2067 112),Z6300,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2839,(R (R Z7228 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R Z669 u73 73),Z5002,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1599 96),Z5721,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2254 48),Z6534,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3112 57),(R (R Z7508 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z7748,Z184⟩,⟨Z979,Z5185,Z979,Z979⟩,⟨Z1845,Z5974,Z1845,Z1845⟩,⟨(R u112 Z2431 112),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z347,Z4536,Z347,Z347⟩,⟨(R u32 Z1212 32),Z5337,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1976 u118 118),Z6136,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2670,Z7087,Z2670,Z2670⟩⟩,⟨⟨Z544,Z4863,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5534,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2136,(R (R Z6354 u21 21) u85 85),Z2136,Z2136⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7312,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z706,Z5056,Z706,Z706⟩,⟨(R u96 Z1645 96),Z5756,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2304,Z6580,Z2304,Z2304⟩,⟨(R Z3154 u121 121),Z7546,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3261,Z7598,(R u65 Z62 65)⟩,⟨Z748,Z5087,Z748,Z748⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5809,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨Z2334,(R Z6656 u118 118),Z2334,Z2334⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1027,Z5229,Z1027,Z1027⟩,⟨Z1870,Z6028,Z1870,Z1870⟩,⟨(R u112 Z2477 112),(R (R Z6905 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z385,Z4753,Z385,Z385⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5394,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2016,Z6196,Z2016,Z2016⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7128,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z591,Z4912,Z591,Z591⟩,⟨(R u32 Z1521 32),Z5581,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2180,Z6426,Z2180,Z2180⟩,⟨(R u123 Z3033 123),Z7404,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R (R Z7648 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5116,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u48 Z2360 48),Z6739,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,⟨Z1121,Z5265,Z1121,Z1121⟩,⟨Z1920,Z6062,Z1920,Z1920⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z6974 u21 21) u85 85),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4784,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1350,Z5459,Z1350,Z1350⟩,⟨(R u48 Z2038 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2827,(R Z7166 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4947,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1559 96),Z5686,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2228,(R (R Z6466 u21 21) u85 85),Z2228,Z2228⟩,⟨(R Z3077 u59 59),Z7491,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨Z172,Z3458,(R (R Z7672 u21 21) u85 85),Z172⟩,⟨(R Z931 u81 81),Z5152,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1818,(R (R Z5907 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u48 Z2403 48),Z6796,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z329,Z3882,Z329,Z329⟩,⟨Z1184,Z5307,Z1184,Z1184⟩,⟨Z1951,Z6102,Z1951,Z1951⟩,⟨(R u113 Z2617 113),Z7026,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z509 u73 73),Z4818,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5493,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u112 Z2074 112),Z6310,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2856,(R (R Z7232 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z677,Z5016,Z677,Z677⟩,⟨(R u96 Z1603 96),Z5731,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2261 48),Z6548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7524,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z188,Z3616,Z7770,Z188⟩,⟨(R Z986 u81 81),Z5192,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,(R (R Z5982 u21 21) u85 85),Z1850,Z1850⟩,⟨(R u112 Z2435 112),Z6841,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z351,Z4720,Z351,Z351⟩,⟨(R u32 Z1219 32),Z5359,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z6146,Z1990,Z1990⟩,⟨Z2674,Z7094,Z2674,Z2674⟩⟩,⟨⟨Z548,Z4873,Z548,Z548⟩,⟨(R u96 Z1452 96),Z5543,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2154,Z6372,Z2154,Z2154⟩,⟨(R u122 Z2986 122),(R (R Z7320 u21 21) u85 85),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z720,Z5060,Z720,Z720⟩,⟨(R u96 Z1649 96),Z5764,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2310,Z6598,Z2310,Z2310⟩,⟨Z3166,Z7563,Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u48 (R u32 Z3283 32) 48),Z7606,(R u65 Z66 65)⟩,⟨Z764,Z5096,Z764,Z764⟩,⟨Z1749,Z5814,Z1749,Z1749⟩,⟨Z2338,Z6672,Z2338,Z2338⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3758,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1034,Z5242,Z1034,Z1034⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6036,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),Z6926,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z392,Z4758,Z392,Z392⟩,⟨Z1321,Z5409,Z1321,Z1321⟩,⟨Z2020,Z6210,Z2020,Z2020⟩,⟨Z2795,Z7133,Z2795,Z2795⟩⟩,⟨⟨Z611,Z4921,Z611,Z611⟩,⟨(R u32 Z1531 32),Z5585,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2193,Z6446,Z2193,Z2193⟩,⟨(R u123 Z3043 123),Z7422,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,(R (R Z7654 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z883,Z5133,Z883,Z883⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5863,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2364 48),Z6744,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z296,Z3862,Z296,Z296⟩,⟨(R (R Z1143 u85 85) u118 118),Z5272,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1927,Z6072,Z1927,Z1927⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z6978 u21 21) u85 85),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z497,Z4794,Z497,Z497⟩,⟨Z1360,Z5469,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z6270,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2831,Z7202,Z2831,Z2831⟩⟩,⟨⟨Z652,Z4961,Z652,Z652⟩,⟨(R u32 Z1574 32),Z5701,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u123 Z2232 123),(R (R Z6472 u21 21) u85 85),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7497,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩⟩,⟨⟨⟨Z176,Z3509,(R (R (R Z7678 u21 21) u85 85) u118 118),Z176⟩,⟨Z936,Z5160,Z936,Z936⟩,⟨Z1822,Z5951,Z1822,Z1822⟩,⟨(R u48 Z2407 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨(R Z1196 u85 85),Z5312,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨Z2647,Z7054,Z2647,Z2647⟩⟩,⟨⟨Z519,Z4839,Z519,Z519⟩,⟨(R u32 Z1419 32),Z5502,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u57 Z2089 57),Z6324,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2866,Z7250,Z2866,Z2866⟩⟩,⟨⟨Z689,Z5031,Z689,Z689⟩,⟨(R u96 Z1607 96),Z5744,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2275 112),Z6568,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3140,Z7532,Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z192,Z3620,(R Z7777 u118 118),Z192⟩,⟨Z992,Z5198,Z992,Z992⟩,⟨Z1856,Z5994,Z1856,Z1856⟩,⟨(R u48 Z2458 48),Z6856,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z356,Z4734,Z356,Z356⟩,⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z2678,Z7099,Z2678,Z2678⟩⟩,⟨⟨(R Z559 u73 73),Z4879,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1466,Z5555,Z1466,Z1466⟩,⟨(R u122 Z2165 122),Z6388,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2990 122),(R Z7327 u118 118),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u96 Z1653 96),Z5778,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2314,Z6606,Z2314,Z2314⟩,⟨(R Z3184 u58 58),(R (R Z7571 u21 21) u85 85),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u112 (R u96 Z3309 96) 112),Z7617,(R u65 Z70 65)⟩,⟨Z773,Z5103,Z773,Z773⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨Z2342,(R Z6688 u118 118),Z2342,Z2342⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1039,Z5257,Z1039,Z1039⟩,⟨Z1901,Z6044,Z1901,Z1901⟩,⟨(R u112 Z2485 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z404,Z4763,Z404,Z404⟩,⟨(R u89 Z1336 89),Z5415,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2024,Z6218,Z2024,Z2024⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7140 u118 118),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z616,Z4927,Z616,Z616⟩,⟨(R u32 Z1535 32),Z5638,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2214 u59 59),(R (R Z6456 u21 21) u85 85),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R (R Z7427 u21 21) u85 85),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z159,Z3436,(R (R Z7660 u21 21) u85 85),Z159⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5140,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1798,Z5868,Z1798,Z1798⟩,⟨(R u112 Z2378 112),(R (R Z6752 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R Z1147 u118 118),Z5288,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1934,Z6076,Z1934,Z1934⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6996 u118 118),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z501,Z4804,Z501,Z501⟩,⟨(R u89 Z1388 89),Z5473,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2058 112),Z6278,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2835,(R (R Z7215 u21 21) u85 85),Z2835,Z2835⟩⟩,⟨⟨Z660,Z4974,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5707,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2247 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3106 57),(R (R Z7504 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z180,Z3542,Z7737,Z180⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5177,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1837,Z5960,Z1837,Z1837⟩,⟨(R u48 Z2411 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z343,Z4212,Z343,Z343⟩,⟨(R Z1200 u85 85),Z5330,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1972,(R (R Z6124 u21 21) u85 85),Z1972,Z1972⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7082,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4854,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1430 32),Z5508,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2130 u121 121),Z6336,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2887 u118 118),Z7265,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z695,Z5051,Z695,Z695⟩,⟨(R u32 Z1629 32),Z5748,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2286 112),Z6574,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,Z7539,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3660,(R Z7798 u118 118),(R u65 Z227 65)⟩,⟨Z1010,Z5211,Z1010,Z1010⟩,⟨Z1860,Z6002,Z1860,Z1860⟩,⟨(R u48 Z2466 48),Z6870,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z366,Z4741,Z366,Z366⟩,⟨(R u96 Z1242 96),Z5374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,Z6176,Z2004,Z2004⟩,⟨(R u113 Z2719 113),(R (R Z7108 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z564 u73 73),Z4902,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1499 89),Z5562,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2169,Z6410,Z2169,Z2169⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z7335 u21 21) u85 85),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z739,Z5068,Z739,Z739⟩,⟨(R u96 Z1657 96),Z5785,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2326,Z6614,Z2326,Z2326⟩,⟨Z3211,(R (R Z7577 u21 21) u85 85),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36315 ok36315)
