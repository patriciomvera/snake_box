import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29025 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3424597) (lf 1098962979393536026) (lf 2113602)) (node (lf 99517413499013) (lf 9297861658262689251352) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593321028) (lf 9298239972726016966702) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642313) (lf 2105462) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479126669) (lf 3539325) (lf 13556842570) (lf 112710479126669)) (node (lf 3288670225) (lf 6715371533333206204444) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 7896161339924160348238) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955257345633878072) (lf 97865662087176) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46731190542357) (lf 837761894164414504) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465887019158) (lf 9371927859933582409756) (lf 104465887019158) (lf 104465887019158)) (node (lf 103367511432038939215151126) (lf 10805673996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 7748308128972945932302) (lf 3285391) (lf 3285391))) (node (node (lf 120409073868947) (lf 6198817656675055681552) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 6863008542915004121128) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 141297579900954) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 945863679390810132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 11945787430) (lf 10134560903)) (node (lf 57727649128485) (lf 7895963151853741735960) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328519692063694914) (lf 8855274924974350483510) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16107798700) (lf 17247944808) (lf 16107798700) (lf 16107798700))) (node (node (lf 1215997190170869775) (lf 918813493921603600) (lf 945866980341727306) (lf 1215997190170869775)) (node (lf 1378133375436881971) (lf 7600842270470639566876) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 9372026971011221946454) (lf 14027399313) (lf 14027399313)) (node (lf 67627146502203) (lf 909801899438981128) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 118207768879251) (lf 837768491234181172) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 7822203200455068467230) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 17248141326) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 7748515294555805351950) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280076) (lf 9297915697060171284496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 8043681228427855724584) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 311329) (lf 16980353229) (lf 16980353229)) (node (lf 3309875) (lf 7231817313704694988822) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187370117) (lf 3457393) (lf 7748515314347014651954) (lf 110511187370117)) (node (lf 7181131823) (lf 7896107267041817853976) (lf 7181131823) (lf 7181131823)) (node (lf 114912724082885) (lf 8043681238323460374586) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161131920359472) (lf 675614712372822024) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7600842263877932630150) (lf 981868287690825752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 7600896313666168111132) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130453138) (lf 725162012505718792) (lf 119861130453138) (lf 119861130453138)) (node (lf 14020102025499227619388) (lf 84671790792716) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1253401) (lf 963880277192015939) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 9371783745845017919518) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 2105364) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 82465922400276) (lf 3277079) (lf 3277079))) (node (node (lf 52228882882575) (lf 8043618164838932889616) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548473) (lf 9150666016837537234984) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 909824992068845618) (lf 17114587355) (lf 17114587355)) (node (lf 3195205) (lf 882787998256103446) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 97864454570034) (lf 13624270987)) (node (lf 12684992653) (lf 9372026936926361485336) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 8855365006862502707272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138555110105300) (lf 675614718815289352) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 97316511015053) (lf 1144000075715338268) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 141296371941384) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105473) (lf 134149814779916) (lf 2105473) (lf 2105473))) (node (node (lf 50029859676187) (lf 7379382255796850196496) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9371909846634584522782) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 88520753217558) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 90167872618516) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 9298122862643030704144) (lf 1318945) (lf 1318945)) (node (lf 11953868503918762827842) (lf 7896026214343152943150) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1827033) (lf 141300398358596) (lf 1827033) (lf 1827033)) (node (lf 3457357) (lf 1125984577425555482) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 97867541135396) (lf 1138823)) (node (lf 98967590576260) (lf 6862900447727854010392) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912455598217) (lf 9371765743541136310324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098120) (lf 111061479784522) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112711552966797) (lf 3473791) (lf 14093713490) (lf 112711552966797)) (node (lf 11879702697) (lf 7822176177757792567324) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 9372081009808703979598) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410180837560) (lf 7748515291257270468616) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1243039678521868309) (lf 783720897659125804) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 6715371534432717832222) (lf 8120639543) (lf 8120639543)) (node (lf 122060287959250) (lf 1157559254048997388) (lf 122060287959250) (lf 122060287959250)) (node (lf 3350935) (lf 90169483231246) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 7526983229984559317008) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341879) (lf 8855256902879259574312) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1157522971775352868) (lf 8389369941) (lf 8389369941)) (node (lf 3162411) (lf 851988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 1098986069003108390) (lf 22541666230281)) (node (lf 89464347826477860678582280) (lf 7600842268271616311320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416439435) (lf 8855337975369133785142) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974479) (lf 141304022384758) (lf 1974479) (lf 1974479))) (node (node (lf 96216999387271) (lf 702645109250031640) (lf 1098993765584797778) (lf 96216999387271)) (node (lf 102816619602099) (lf 9371729701549977747484) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 9372081016405773746266) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140411) (lf 9224470989938833129480) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 100615985488019) (lf 837769590745808950) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 6863008537417445982238) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 1157559254183215118) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3408145) (lf 111060204470286) (lf 3408145) (lf 3408145))) (node (node (lf 990879889489084556) (lf 7895981161854204739600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516145) (lf 7896134297435675148328) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 111061479538726) (lf 6376087639) (lf 6376087639)) (node (lf 3522871) (lf 90170020102166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261177481) (lf 3178869) (lf 115460666966066) (lf 110512261177481)) (node (lf 163834346553388) (lf 7822338305145354944536) (lf 163834346553388) (lf 163834346553388)) (node (lf 13758980293) (lf 8043699252721969889338) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 909801896485748744) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1143997876692082712) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 8855274910680699322396) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 74769341095944) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599029) (lf 97865930522636) (lf 16980599029) (lf 16980599029))) (node (node (lf 84628054252200188107210772) (lf 963883575726948419) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 8043681222930297585694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 10805379092) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424537) (lf 945838390622994452) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550798350) (lf 8043681215233716191248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 9372062974519473537064) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1098976176418750514) (lf 14967038111) (lf 14967038111)) (node (lf 3375433) (lf 10067181590) (lf 3375433) (lf 3375433)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 134153572876356) (lf 42333143965709)) (node (lf 4228243495) (lf 6641539521041959993372) (lf 4228243495) (lf 4228243495)) (node (lf 1504246261309063182) (lf 9298113886230101524552) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 69827109511255) (lf 84671522357256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674566190327676371080) (lf 819741998096760862) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 8855364982673246896156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716114) (lf 88520081440780) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1056881) (lf 909804098462236684) (lf 1056881) (lf 1056881))) (node (node (lf 1270064574955225115) (lf 9297843639466133225488) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107357) (lf 9371927861033094037534) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 738678859909857306) (lf 138003676356763) (lf 138003676356763)) (node (lf 3473695) (lf 115454224154644) (lf 3473695) (lf 3473695))) (node (node (lf 270353) (lf 9372080975723843518480) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 9297996778346138517550) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 13556596769) (lf 1810649) (lf 1810649)) (node (lf 3440975) (lf 801725403986542618) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 9463472261) (lf 3359067) (lf 9224254832549881741348) (lf 9463472261)) (node (lf 161631833538599) (lf 7895918115857467949080) (lf 161631833538599) (lf 161631833538599)) (node (lf 114362699776136) (lf 7822338320538517733428) (lf 114362699776136) (lf 114362699776136)) (node (lf 1007723) (lf 1157562556744679498) (lf 1007723) (lf 1007723))) (node (node (lf 7527046286980976582794) (lf 702640711203520528) (lf 16375513192) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 9371702679952213475356) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 9371909876321398472788) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979483) (lf 111059801817096) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650343447) (lf 837765192699297838) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 9297915704756752678942) (lf 8120639529) (lf 8120639529)) (node (lf 122060287959190) (lf 141296773791758) (lf 122060287959190) (lf 122060287959190)) (node (lf 3514795) (lf 97866064740366) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 9371657637358869921808) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 7822257249148155150376) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 909817295487451172) (lf 8389369885) (lf 8389369885)) (node (lf 3309867) (lf 945866977925742612) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188989886728896521) (lf 3211625) (lf 852006) (lf 1188989886728896521)) (node (lf 828759099802157192) (lf 7600878297068635340824) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119860593516682) (lf 9371900852629469298742) (lf 119860593516682) (lf 119860593516682)) (node (lf 16174932143) (lf 76974940848136) (lf 16174932143) (lf 16174932143))) (node (node (lf 113811198713999) (lf 783709902542848024) (lf 113811198713999) (lf 113811198713999)) (node (lf 100067639189650) (lf 6863008536317934354460) (lf 100067639189650) (lf 100067639189650)) (node (lf 120410953392339) (lf 9372081032898448162936) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654890217658) (lf 639588120819515404) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 118209782210711) (lf 918836583665786938) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 7379535385880762466334) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 90170758299668) (lf 14564384921) (lf 14564384921)) (node (lf 3522833) (lf 9530425358) (lf 3522833) (lf 3522833))) (node (node (lf 1302559) (lf 7822203192758487072784) (lf 1302559) (lf 1302559)) (node (lf 1056825) (lf 7896161319033439420456) (lf 1056825) (lf 1056825)) (node (lf 6376054863) (lf 10805379110) (lf 6376054863) (lf 6376054863)) (node (lf 3375425) (lf 97866601611286) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7379454313395251101828) (lf 3342709) (lf 137450899849266) (lf 7379454313395251101828)) (node (lf 4094009357) (lf 7896161310237346398232) (lf 4094009357) (lf 4094009357)) (node (lf 13758980237) (lf 9150566947541339553850) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 1125974681820758024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854089) (lf 810733699330375708) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 7600959364060951412764) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 882794046778015752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549821) (lf 9224173754562449391628) (lf 16980549821) (lf 16980549821))) (node (node (lf 119307280507017) (lf 1117009263874179139) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 8043699237328807100446) (lf 1548349) (lf 1548349)) (node (lf 104575551798932480008470554) (lf 17247944724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3162395) (lf 882790193923571732) (lf 3162395) (lf 3162395))) (node (node (lf 105014032031887) (lf 7600977371862391160848) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 7895990184446622285868) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 1157562555134066738) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3539273) (lf 7748542320551616135190) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1207006483456327693) (lf 3309947) (lf 9002920942854914785348) (lf 1207006483456327693)) (node (lf 104465417232526) (lf 7600770212876601507868) (lf 104465417232526) (lf 104465417232526)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 1684415537923153974) (lf 7231862342004387381256) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10403111059) (lf 927828389891956766) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 725164211797442572) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 9529622542) (lf 2105585) (lf 2105585))) (node (node (lf 102814874558611) (lf 6862891436130552741904) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091061) (lf 6715398561528040243240) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1157522971104264218) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260709) (lf 882803388063301652) (lf 3260709) (lf 3260709))) (node (node (lf 1319057) (lf 6715317487938654404632) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 8855337970971087274030) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 14093533217) (lf 1777873) (lf 1777873)) (node (lf 3162451) (lf 882790197279359002) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 13221601413) (lf 3408225) (lf 134151425392676) (lf 13221601413)) (node (lf 57727649128487) (lf 6420223625954293252120) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 9372080995515052818484) (lf 1663051) (lf 1663051)) (node (lf 16174915757) (lf 141301337997394) (lf 16174915757) (lf 16174915757))) (node (node (lf 25840603766799) (lf 783705504496336912) (lf 137455329034356) (lf 25840603766799)) (node (lf 16174686353) (lf 9297933718055750565916) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 9372062998708729348180) (lf 14027432137) (lf 14027432137)) (node (lf 68727731871803) (lf 9127772168) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047979033067543) (lf 963865983540813870) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639129) (lf 8043555122140730982430) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 88520215805966) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 9002812826777043746830) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 7600815242275805528080) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292335) (lf 9371783751342576058408) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1157559255659610148) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 115455700910100) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 1098993765584617510) (lf 110511187370119)) (node (lf 101166882300040) (lf 7379535382582227583000) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458639373) (lf 9150666024534118629430) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114456239) (lf 6567680476157833232392) (lf 17114456239) (lf 17114456239))) (node (node (lf 113810124955783) (lf 900803493190197272) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864371) (lf 8043600157037493141532) (lf 64325255864371) (lf 64325255864371)) (node (lf 119861130461395) (lf 1157502079175065608) (lf 119861130461395) (lf 119861130461395)) (node (lf 2072701) (lf 6567716507153875517452) (lf 2072701) (lf 2072701))) (node (node (lf 7896026205551489900690) (lf 1116994970222878778) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 138001394393267) (lf 8043618172535514284062) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 97867339808788) (lf 16711885001) (lf 16711885001)) (node (lf 3293461) (lf 9224281842053018107918) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870927) (lf 7379517363785671557136) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 9150548923247225389096) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 141304022384678) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 7453367393773962166294) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597722763) (lf 3277175) (lf 9224281861844227407922) (lf 9597722763)) (node (lf 11879686285) (lf 8855401009271242670104) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 9372026955618059157562) (lf 14832738501) (lf 14832738501)) (node (lf 139104933028053) (lf 7231799291609604079624) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072140) (lf 963856087936163868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675520925874) (lf 8855337961075482624028) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134704738771155) (lf 1157540562082611208) (lf 134704738771155) (lf 134704738771155)) (node (lf 14093889002893308837950) (lf 9224254819355742208012) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7969822190145161576584) (lf 5756068777307456864272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 8043735266125826129950) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1157522970835828758) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326235) (lf 90162503909396) (lf 3326235) (lf 3326235))) (node (node (lf 8191075032088930599054) (lf 7896161305839299887120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 761937) (lf 17248583748) (lf 761937) (lf 761937)) (node (lf 3342667) (lf 7231862351899992031258) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552835723) (lf 3416479) (lf 1126007667170279492) (lf 112711552835723)) (node (lf 3288719377) (lf 8855148809891132719132) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 9372062992111659581512) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528440393817) (lf 9224110701968642834440) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161240211) (lf 1080950779504255006) (lf 14161240211) (lf 14161240211)) (node (lf 104465954169010) (lf 9371909845535072895004) (lf 104465954169010) (lf 104465954169010)) (node (lf 52232641470487) (lf 88520081588236) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 6567716508253387145230) (lf 3219847) (lf 3219847))) (node (node (lf 120407194820755) (lf 7895909104260166680592) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298010295745849426076) (lf 9150368779262130241576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029609626) (lf 1157536165243994138) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 1098976173398310932) (lf 3211559) (lf 3211559))) (node (node (lf 160532187643941) (lf 7822122132363240767512) (lf 160532187643941) (lf 160532187643941)) (node (lf 116561924366468) (lf 9150548926545760272430) (lf 116561924366468) (lf 116561924366468)) (node (lf 1712289) (lf 2105448) (lf 1712289) (lf 1712289)) (node (lf 3293523) (lf 10335617050) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 882795691481808932) (lf 1106053)) (node (lf 98967590600869) (lf 9371648634557661675544) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101460473106039078920) (lf 9372026949020989390894) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 66528037642281) (lf 16778535034) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552868493) (lf 3359103) (lf 134153975529546) (lf 112711552868493)) (node (lf 7583703081) (lf 6862945485923151052828) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 8855392031758801862734) (lf 5436465169) (lf 5436465169)) (node (lf 136905641107641) (lf 801715507442368520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801155093) (lf 900812289283219496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 1157540562351046668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 84671925010446) (lf 3293443) (lf 3293443))) (node (node (lf 6862900449933387776138) (lf 6346391609265000529936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 7379517376979811090472) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1125988427864424474) (lf 8389369947) (lf 8389369947)) (node (lf 3424553) (lf 107760058925076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 909824986230177830) (lf 10134610055)) (node (lf 57728185999397) (lf 8855193843688383250456) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416455883) (lf 9150422830154240180278) (lf 120410416455883) (lf 120410416455883)) (node (lf 16913105068) (lf 141304022384744) (lf 16913105068) (lf 16913105068))) (node (node (lf 1216014783430656015) (lf 927820693310562320) (lf 111058594103370) (lf 1216014783430656015)) (node (lf 168228903354419) (lf 7895990175650529263644) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 9372062999808240975958) (lf 16174948497) (lf 16174948497)) (node (lf 13946297033705294348346) (lf 945830695518486536) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100615985504407) (lf 918833285130903604) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 8043564129339985739806) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1157536164438687758) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 882783599270068238) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736230924) (lf 9371702673355143708688) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 8855337967672552390696) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1318950) (lf 14832738461) (lf 14832738461)) (node (lf 3326259) (lf 84672461881366) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261111941) (lf 3482023) (lf 882803391418892338) (lf 110512261111941)) (node (lf 163831125229612) (lf 8043681219631762702360) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432139) (lf 8855337977568157040698) (lf 14027432139) (lf 14027432139)) (node (lf 13577380161131920359472) (lf 738665108095533064) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7600842271574581174410) (lf 1080947480969371672) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987297813) (lf 7822257242551085383708) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 693629111620550664) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658288700) (lf 90169349013516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 1080973869248479299) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109979) (lf 7600959365160463040542) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398212635) (lf 111061479538708) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 801723200399654932) (lf 3326231) (lf 3326231))) (node (node (lf 86440483642843358226989070) (lf 7600959357463881646096) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 9298239969427482083368) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 1157536166854606898) (lf 14967070879) (lf 14967070879)) (node (lf 3227973) (lf 9224254824853300346902) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3449251) (lf 111063828348996) (lf 13624369291)) (node (lf 846773498580074636) (lf 9372080980121890029592) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 7896161336625625464904) (lf 1695823) (lf 1695823)) (node (lf 138555110105268) (lf 6051225685288554807304) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 97316511015049) (lf 756691603313459230) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 9298077833243826683932) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206597) (lf 1157562552315494408) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056895) (lf 9396207628) (lf 1056895) (lf 1056895))) (node (node (lf 50031738724379) (lf 7600743184681767469072) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 8855419026968287068190) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 141297311350806) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490077) (lf 107756703236116) (lf 3490077) (lf 3490077))) (node (node (lf 270367) (lf 9298239956233342550032) (lf 270367) (lf 270367)) (node (lf 1459208065542299714) (lf 9150404811357684154414) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827025) (lf 1098986072023400516) (lf 1827025) (lf 1827025)) (node (lf 3490125) (lf 7231925402294775332890) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 7453286336677250744356) (lf 1204359)) (node (lf 30239724216359) (lf 7379409281792660979736) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 7822257255745224917044) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 141300801011786) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 134154512400466) (lf 6346382602072256233604)) (node (lf 11879702673) (lf 7895963154052764991516) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 8855401042256591503444) (lf 7583965257) (lf 7583965257)) (node (lf 140754200232120) (lf 882780300735184904) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1243039680132481045) (lf 900814488306475052) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639449) (lf 7379454321087469649950) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176150) (lf 88520082243596) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3416479) (lf 9529769998) (lf 3416479) (lf 3416479))) (node (node (lf 8043618171440365453450) (lf 7822131135164449013776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 9150404808059149271080) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 882795697723179044) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 16375513108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3260771) (lf 1126007667169984550) (lf 40133852274697)) (node (lf 89464347826477860678565896) (lf 6862999526919656341528) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593524939) (lf 9150485880549023481910) (lf 119860593524939) (lf 119860593524939)) (node (lf 1974447) (lf 5534653800828964536328) (lf 1974447) (lf 1974447))) (node (node (lf 113809185431687) (lf 711652308504789016) (lf 115456640614482) (lf 113809185431687)) (node (lf 100617462112403) (lf 6862999529118679597084) (lf 100617462112403) (lf 100617462112403)) (node (lf 1522263958689046594) (lf 9298276037806919712880) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139105067032763) (lf 1125974681821560840) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118208171532435) (lf 1116992771199623222) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341787) (lf 7379517371482252951582) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 1157562552718147598) (lf 14564384981) (lf 14564384981)) (node (lf 3440913) (lf 115458251046926) (lf 3440913) (lf 3440913))) (node (node (lf 990895282853224602) (lf 9371720687753653223440) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 499769) (lf 8855364989270316662824) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 141300800765990) (lf 6376087631) (lf 6376087631)) (node (lf 3359035) (lf 738672810179985430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261243017) (lf 3195253) (lf 11946229810) (lf 110512261243017)) (node (lf 163834346553390) (lf 7822347312344609701912) (lf 163834346553390) (lf 163834346553390)) (node (lf 112713566560397) (lf 8043708259921224646714) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867093) (lf 945830694041583624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 711654507528044572) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 9150422815860589019164) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135158293) (lf 88519813152776) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599005) (lf 7748434228663000907788) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107210760) (lf 1080977167783411779) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 8855337962174994251806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 17247830036) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473689) (lf 82470351585300) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614550765582) (lf 8855337954478412857360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 9372080988917983051816) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 1157559256599134258) (lf 17114587343) (lf 17114587343)) (node (lf 3424585) (lf 134150485868566) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 13154304068) (lf 42334217707533)) (node (lf 3154436111) (lf 6715326497336932417564) (lf 3154436111) (lf 3154436111)) (node (lf 1504253957890457614) (lf 8855401035659521736776) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 69827109511223) (lf 693629116385280008) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 837756396606275614) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 7896161312436369653788) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098997070630109380) (lf 141296639574028) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105599) (lf 945832894541742092) (lf 2105599) (lf 2105599))) (node (node (lf 1270064576834273307) (lf 5829873768000938803216) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091067) (lf 9372026940224896368670) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 88521021112346) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522847) (lf 6979633172) (lf 3522847) (lf 3522847))) (node (node (lf 1319071) (lf 5829873772398985314328) (lf 1319071) (lf 1319071)) (node (lf 112713432342661) (lf 9371783754641110941742) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 13557309514) (lf 1810641) (lf 1810641)) (node (lf 3457359) (lf 107762474844186) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 11074084997) (lf 3391835) (lf 111061680865316) (lf 11074084997)) (node (lf 1384489) (lf 8043492068447412797464) (lf 1384489) (lf 1384489)) (node (lf 118760746287240) (lf 9371900851529957670964) (lf 118760746287240) (lf 118760746287240)) (node (lf 876619) (lf 141301337882706) (lf 876619) (lf 876619))) (node (node (lf 7527046286980775231620) (lf 711647910458277904) (lf 966760) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 6862963500321660567580) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 8855419056655101018196) (lf 14027448521) (lf 14027448521)) (node (lf 69827377979451) (lf 115457848393736) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836387863) (lf 900815587818102830) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 9371702681051725103134) (lf 8120639513) (lf 8120639513)) (node (lf 122060220809366) (lf 1157507577135939598) (lf 122060220809366) (lf 122060220809366)) (node (lf 3547567) (lf 7453286324582622838798) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 6420223621556246741008) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 8043618178033072422952) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 90170758856740) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 111057654333460) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188989886728962057) (lf 3260777) (lf 16375513126) (lf 1188989886728962057)) (node (lf 101166882300068) (lf 7822239225953552613400) (lf 101166882300068) (lf 101166882300068)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 2089167) (lf 630578721601978376) (lf 2089167) (lf 2089167))) (node (node (lf 96217938911371) (lf 810731500307120152) (lf 96217938911371) (lf 96217938911371)) (node (lf 102266662445202) (lf 7379517370382741323804) (lf 102266662445202) (lf 102266662445202)) (node (lf 118211795902611) (lf 88520082333708) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144052860663316666) (lf 9224011624975863758860) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118209782145159) (lf 927843783054745658) (lf 118209782145159) (lf 118209782145159)) (node (lf 8254873627) (lf 7527109338470707314718) (lf 8254873627) (lf 8254873627)) (node (lf 14564368585) (lf 141298250317844) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 137448483930126) (lf 3178773) (lf 3178773))) (node (node (lf 17044242358287) (lf 7895990169053459496976) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056817) (lf 9298113868637915480104) (lf 1056817) (lf 1056817)) (node (lf 8523604055) (lf 17247830054) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 7453286328980669349910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379454317793297612932) (lf 3162487) (lf 7748542335944778924082) (lf 7379454317793297612932)) (node (lf 11068316686594672459788) (lf 8855392002071987912728) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432133) (lf 9298140900131284402234) (lf 14027432133) (lf 14027432133)) (node (lf 1675407239156768820) (lf 5682272789415183171592) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 44531361898505) (lf 837755297094647836) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 7822320292945868685340) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 10805641224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445872513900345000124) (lf 107761535320076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828750302635278472) (lf 1117012562409111619) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 7822347315643144585246) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 137449758998548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 10334978068) (lf 3244315) (lf 3244315))) (node (node (lf 105014031999119) (lf 7896125277042280857616) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105505) (lf 9371729710346070769708) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 13153894433) (lf 778333) (lf 778333)) (node (lf 3162443) (lf 909809596020375574) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1207006484530167821) (lf 3342715) (lf 945863680867319876) (lf 1207006484530167821)) (node (lf 1450033) (lf 7822131141761518780444) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 9298239987019668127816) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684412239320891446) (lf 90169080578056) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12013723795) (lf 954849988058832926) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9371900838335818137628) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254355) (lf 1157509776025010188) (lf 65426915254355) (lf 65426915254355)) (node (lf 3162371) (lf 78072305057806) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 7379400270195359711248) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 7379481348182792060968) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 882794047985975322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309861) (lf 11945787412) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 6862891440528599253016) (lf 1351717) (lf 1351717)) (node (lf 954875284611965060) (lf 9150485876150976970798) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105561) (lf 14094180434) (lf 2105561) (lf 2105561)) (node (lf 3195219) (lf 9224254827052323602458) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 13221798021) (lf 3440993) (lf 11006820388) (lf 13221798021)) (node (lf 57728185999399) (lf 6715371531134182948888) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979623499) (lf 7379535399074901999670) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980222125) (lf 1126015366369067090) (lf 16980222125) (lf 16980222125))) (node (node (lf 43432789811215) (lf 810727102260609040) (lf 16778215542) (lf 43432789811215)) (node (lf 8855234388183685070992) (lf 6862972507520915324956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 9372081013107238862932) (lf 16174948557) (lf 16174948557)) (node (lf 69827243630683) (lf 137448081276936) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1252047979033116695) (lf 1080959575597277230) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622839) (lf 9371720695450234617886) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 141296773939214) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 801718806916775950) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569877) (lf 7822176171160722800656) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819292319) (lf 7600959370658021179432) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 141298250989604) (lf 14832804045) (lf 14832804045)) (node (lf 3162419) (lf 115456640434196) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 1126015363751493670) (lf 110512261111943)) (node (lf 828759099802157192) (lf 8043618169236979400728) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12249052440094493458500) (lf 9372026953419035902006) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139654084542638) (lf 78074452492296) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198828687) (lf 918817891968114712) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299827) (lf 9371765730346996776988) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380739747986) (lf 1157503178686709768) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727732084797) (lf 7231799293808627335180) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7896026202252887867526) (lf 1144016568389754938) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393243) (lf 8855274911780210950174) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 107762944606228) (lf 14564270233) (lf 14564270233)) (node (lf 3326229) (lf 78073245270030) (lf 3326229) (lf 3326229))) (node (node (lf 52228882915343) (lf 7822239221555506102288) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 9298122875837170237480) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 882803394304573490) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 7748515298953851863062) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403029131) (lf 3309943) (lf 945853785262669874) (lf 10403029131)) (node (lf 103915460010125) (lf 9298122867041077215256) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 9372062984415078187066) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028021) (lf 82472499068936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072136) (lf 981870486714081308) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098979476296319140) (lf 9298059818845317169180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330785989) (lf 74773770280968) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114816735) (lf 111060070252556) (lf 17114816735) (lf 17114816735))) (node (node (lf 972878685320454280) (lf 5829855753602429288464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074909) (lf 8855392005370522796062) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 882794047717539862) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375389) (lf 11006148628) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 8855391997673941401616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 729169) (lf 909834887673495620) (lf 729169) (lf 729169)) (node (lf 3375437) (lf 90170288537626) (lf 3375437) (lf 3375437)))) (node (node (node (lf 86321394720901) (lf 3441021) (lf 1098986069137719364) (lf 86321394720901)) (node (lf 7583703087) (lf 9150296715071022415900) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 9372081006510169096264) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950943320) (lf 882780298319020040) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 1116979577060089886) (lf 14161436819) (lf 14161436819)) (node (lf 855785096552530070) (lf 8855419025868775440412) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65426781003799) (lf 801729253753634828) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227907) (lf 7231799294908138962958) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776331) (lf 8043483056850111528976) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 9297942731852075089960) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 141297579786266) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 97864454127636) (lf 3227943) (lf 3227943))) (node (node (lf 160532187676709) (lf 7895909108658213191704) (lf 160532187676709) (lf 160532187676709)) (node (lf 1646665) (lf 9371909855430677545006) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 16375881844) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342675) (lf 134150754304026) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 1138821) (lf 3539285) (lf 11006165028) (lf 1138821)) (node (lf 94569275629700) (lf 6198817661073102192664) (lf 94569275629700) (lf 94569275629700)) (node (lf 12101532535098593320968) (lf 9372062977818008420398) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129453998121) (lf 17249026170) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049477) (lf 3383707) (lf 13556957258) (lf 95118293049477)) (node (lf 7583703057) (lf 7379454319987958022172) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 9298239990318203011150) (lf 5436448841) (lf 5436448841)) (node (lf 140754200461528) (lf 107761266884616) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46732801187861) (lf 1080956277062393896) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 9372026939125384740892) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 141296640262156) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 693632415859687438) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 6862900443329807499280) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 7822239234749645635624) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1157562553523453978) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 13556596756) (lf 3457321) (lf 3457321)))) (node (node (node (lf 82472902656135) (lf 3162467) (lf 13153894438) (lf 82472902656135)) (node (lf 57727112224777) (lf 7895981166252251250712) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 9371783759039157452854) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554572898476) (lf 1126034058066739316) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1216014783430770703) (lf 963849490866397200) (lf 1098989367672602698) (lf 1216014783430770703)) (node (lf 168229171789875) (lf 8043564128240474112028) (lf 168229171789875) (lf 168229171789875)) (node (lf 8855378520966094717072) (lf 9372081014206750490710) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13946306040904549089338) (lf 945830696458010632) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 118208171548823) (lf 981883680853614644) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 9371729702649489375262) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 945844441963970574) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 882783600209592334) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 6420241635954756255760) (lf 121506572230797) (lf 121506572230797)) (node (lf 9371806279240076607646) (lf 9298059825442386935848) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 1056806) (lf 16980353181) (lf 16980353181)) (node (lf 3391797) (lf 693636812966674454) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 9224254840246463135794) (lf 92919001391241)) (node (lf 1342130966965370924) (lf 8855337958876459368472) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912724082829) (lf 9150485882748046737466) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974481) (lf 74769340989448) (lf 1974481) (lf 1974481))) (node (node (lf 7600842271574581174406) (lf 1116976278525206552) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93091568025198314593337380) (lf 7896044218846057807900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 725164211529007112) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025499227422780) (lf 9395552268) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759285257) (lf 1117002666804314179) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295844221082) (lf 7822320294045380313118) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626206978075) (lf 115459526115348) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375385) (lf 882787994900283412) (lf 3375385) (lf 3375385))) (node (node (lf 86441664234464075638292494) (lf 7822320286348798918672) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 9372026945722454507560) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 945853789087875122) (lf 14967038159) (lf 14967038159)) (node (lf 3293509) (lf 111060741341206) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 3473785) (lf 115461874925636) (lf 1155085)) (node (lf 1433647) (lf 6198817663272125448220) (lf 1433647) (lf 1433647)) (node (lf 1504253957957607498) (lf 8855392028460266979400) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 136355885252788) (lf 693629111956094984) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 114908697043081) (lf 783713201077731358) (lf 114908697043081) (lf 114908697043081)) (node (lf 65425170161715) (lf 7896134290838605381660) (lf 65425170161715) (lf 65425170161715)) (node (lf 9003002018649834406084) (lf 725157614727577612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1056893) (lf 137448349712396) (lf 1056893) (lf 1056893))) (node (node (lf 50031738740763) (lf 7822104113566684741648) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9150566932148176764958) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1157559254720086038) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359007) (lf 311316) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 9372026932528314974224) (lf 270365) (lf 270365)) (node (lf 1459212463588810818) (lf 9371765740242601426990) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105567) (lf 1157559257807093828) (lf 2105567) (lf 2105567)) (node (lf 3359055) (lf 97866870046746) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 107763145932836) (lf 1204363)) (node (lf 161631296618535) (lf 7600770210677578252312) (lf 161631296618535) (lf 161631296618535)) (node (lf 118761216090308) (lf 7896044232040197341236) (lf 118761216090308) (lf 118761216090308)) (node (lf 1621361843598065704) (lf 141300801126474) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 14093828178) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 9150548947436481200212) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 882780301674709000) (lf 2056315) (lf 2056315))) (node (node (lf 1243039680132513813) (lf 918828887084392492) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639541) (lf 7895963155152276619294) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176150) (lf 1125988426924900364) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3449251) (lf 1125977980355788814) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 7895918111459421437968) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 11007172644) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 966676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 13556596774) (lf 40134926016521)) (node (lf 97318121808009) (lf 7379508360984463310872) (lf 97318121808009) (lf 97318121808009)) (node (lf 113263389532298) (lf 9371846809433940754486) (lf 113263389532298) (lf 113263389532298)) (node (lf 17114734799) (lf 6051162634893771505672) (lf 17114734799) (lf 17114734799))) (node (node (lf 96217938927759) (lf 756688304778575896) (lf 1126015363751673938) (lf 96217938927759)) (node (lf 102816485367955) (lf 8043591149838238384156) (lf 102816485367955) (lf 102816485367955)) (node (lf 1522266157712302146) (lf 9372063014101892137072) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204578660539) (lf 6567680478356856487948) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100615985488007) (lf 1144014369366499382) (lf 100615985488007) (lf 100615985488007)) (node (lf 3959840795) (lf 7600878300367170224158) (lf 3959840795) (lf 3959840795)) (node (lf 14564384969) (lf 88521021014036) (lf 14564384969) (lf 14564384969)) (node (lf 3457297) (lf 9530310670) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 7379481334988652527632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 9298086847040151207976) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 141301337702438) (lf 8523604059) (lf 8523604059)) (node (lf 3391803) (lf 10066640918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 6198790635083801870468) (lf 3277173) (lf 134152364916786) (lf 6198790635083801870468)) (node (lf 1417261) (lf 7896134288639582126104) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 8043735281518988918842) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867061) (lf 74773770174472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854093) (lf 774704902311346204) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460787) (lf 9297996768450533867548) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972254741) (lf 141296371286024) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980598973) (lf 801717706465624076) (lf 16980598973) (lf 16980598973))) (node (node (lf 84628054252200188107194376) (lf 1117005965339246659) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126003273486450842) (lf 9150485867354883948574) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072694811) (lf 134151224066068) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490073) (lf 1098960780235292692) (lf 3490073) (lf 3490073))) (node (node (lf 87421577519247) (lf 9150485859658302554128) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 7527055302971760164908) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 141299190513714) (lf 14966972575) (lf 14966972575)) (node (lf 3457353) (lf 10067296278) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 137452107808836) (lf 42334217805837)) (node (lf 11879702671) (lf 6862900449926877265948) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 9150548940839411433544) (lf 14027448523) (lf 14027448523)) (node (lf 66528440148023) (lf 9002704737087451774984) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 900806791725080606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 725162012774154252) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105597) (lf 801718802353127438) (lf 2105597) (lf 2105597))) (node (node (lf 1270064576834289691) (lf 6198808649475800924176) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058221) (lf 9372062969021915398174) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 141297579245594) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 134148203528212) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 6198808653873847435288) (lf 1319069) (lf 1319069)) (node (lf 117111478853765) (lf 7600959373956556062766) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 13557047370) (lf 2105565) (lf 2105565)) (node (lf 3490127) (lf 882790196339834906) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 13221568645) (lf 3318163) (lf 115459727441956) (lf 13221568645)) (node (lf 22542605918217) (lf 9297870665461944008728) (lf 22542605918217) (lf 22542605918217)) (node (lf 118761216090248) (lf 9372026952319524274228) (lf 118761216090248) (lf 118761216090248)) (node (lf 16980517069) (lf 1098993768604794962) (lf 16980517069) (lf 16980517069))) (node (node (lf 7527046286980976582788) (lf 756683906732064784) (lf 16778215528) (lf 7527046286980976582788)) (node (lf 11879653521) (lf 7895981168451274506268) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9298239993616737894484) (lf 16174948559) (lf 16174948559)) (node (lf 68727732002907) (lf 9127657480) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 47832447000599) (lf 918829986596020270) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 6862963501421172195358) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 725164211931660302) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 7748434229762512535566) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069845) (lf 6862945479326081286160) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325087) (lf 8855274917277769089064) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 141298250874916) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 1098989367538040852) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 966694) (lf 92918464454791)) (node (lf 96768365985928) (lf 9297978751853001097240) (lf 96768365985928) (lf 96768365985928)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089135) (lf 6051171642093026263048) (lf 2089135) (lf 2089135))) (node (node (lf 113811198697611) (lf 819738699561877528) (lf 113811198697611) (lf 113811198697611)) (node (lf 102266796662930) (lf 7822239228152575868956) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410819158163) (lf 10805583892) (lf 120410819158163) (lf 120410819158163)) (node (lf 138555311210682) (lf 882782497342128140) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 6715326495144419672198) (lf 963872580610580538) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550665754) (lf 7600896314765679738910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 10804838420) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 7748542316153569624078) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870935) (lf 7379508356586416799760) (lf 34636696870935) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 9371900844932887904296) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 141303619682342) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 801723204023762966) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793767399558) (lf 3211639) (lf 909824988243640370) (lf 7379454317793767399558)) (node (lf 97318390243469) (lf 9298113859841822457880) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 9371927876426256826426) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675405039931916340) (lf 6051207670890045292552) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44531361882121) (lf 918820090991370268) (lf 44531361882121) (lf 44531361882121)) (node (lf 846777897163571364) (lf 7896107269240841109532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 102762974726248130400518164) (lf 17248092168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711704186634616894) (lf 882782499758440460) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972865490711134344) (lf 1117024657037197379) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124077) (lf 8043708244528061857822) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 738678859641421846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 1098962979258581012) (lf 3277083) (lf 3277083))) (node (node (lf 122606218043535) (lf 7822347307946563190800) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 8043618180232095678508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 13154656324) (lf 778329) (lf 778329)) (node (lf 3244363) (lf 9002956946363166375958) (lf 3244363) (lf 3244363)))) (node (node (node (lf 95117487743115) (lf 3375485) (lf 9002956971651933814852) (lf 95117487743115)) (node (lf 3288719405) (lf 7895918118056491204636) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 9372026963314640552008) (lf 13893197967) (lf 13893197967)) (node (lf 2039929) (lf 7748371176069194350600) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8855401011470265925660) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106587159) (lf 738678858970333196) (lf 48934106587159) (lf 48934106587159)) (node (lf 3187075) (lf 1098956382188765198) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558603) (lf 7600761199080276983824) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091053) (lf 7822203205952626606120) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 10805788698) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326245) (lf 945853783786012692) (lf 3326245) (lf 3326245))) (node (node (lf 1315079681447624741) (lf 7379400274593406222360) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112163609419908) (lf 7822347324439237607470) (lf 112163609419908) (lf 112163609419908)) (node (lf 1777825) (lf 17248698450) (lf 1777825) (lf 1777825)) (node (lf 3227987) (lf 111061009776666) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 882795696314450053) (lf 3473761) (lf 137449960325156) (lf 882795696314450053)) (node (lf 57727112241161) (lf 6862945483724127797272) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328513094859710530) (lf 7896044233139708969014) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 16913400012) (lf 134151224066152) (lf 16913400012) (lf 16913400012))) (node (node (lf 43433863553039) (lf 837748700024881168) (lf 945866979402203210) (lf 43433863553039)) (node (lf 1466419) (lf 7379481341585722294300) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 9150666042126304673878) (lf 14027432081) (lf 14027432081)) (node (lf 69827243630651) (lf 7748542312855034740744) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 87421443301523) (lf 1116988373153112110) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 6862972508620426952734) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 882794047180668942) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 107761669537806) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 7895963147455695224848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 7822320299542938452008) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 141299189956646) (lf 16980353237) (lf 16980353237)) (node (lf 3195187) (lf 7919697940) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 107764085456946) (lf 92918464454789)) (node (lf 7181033517) (lf 7600959361861928157208) (lf 7181033517) (lf 7181033517)) (node (lf 12249052440094493458444) (lf 9372062982216054931510) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974385) (lf 639585920856735752) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 927825091357073432) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 7379535384781250838556) (lf 29140480991253) (lf 29140480991253)) (node (lf 117661972979858) (lf 88519813005320) (lf 117661972979858) (lf 117661972979858)) (node (lf 68727329235005) (lf 82472767504396) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7896026205551489900678) (lf 927851479636181059) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911276699) (lf 9150422816960100646942) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 141300398063636) (lf 16711884953) (lf 16711884953)) (node (lf 3162391) (lf 9224470993237368012814) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431771) (lf 9371765723749927010320) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 9371909852132142661672) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 11946696754) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 882787997316579350) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3342711) (lf 9002956961756329164850) (lf 13624254603)) (node (lf 12684992677) (lf 9371909843336049639448) (lf 12684992677) (lf 12684992677)) (node (lf 13758931085) (lf 9372080998813587701818) (lf 13758931085) (lf 13758931085)) (node (lf 136905641074869) (lf 7748308125674411048968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849055752) (lf 1080949679992627228) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675319574692) (lf 9371846795140289593372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705007206611) (lf 141296371826696) (lf 134705007206611) (lf 134705007206611)) (node (lf 17114816703) (lf 115458116829196) (lf 17114816703) (lf 17114816703))) (node (node (lf 1269787) (lf 6198790635077291409424) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 9371900839435329765406) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 10805755926) (lf 138003542139083) (lf 138003542139083)) (node (lf 3391773) (lf 945846087204503572) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627843104910) (lf 9298113855443775946768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 9372080991117006307372) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 945863684692525124) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 7748371185964799000602) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112709673787525) (lf 3473789) (lf 1126007667170394180) (lf 112709673787525)) (node (lf 3288702993) (lf 9297870667660967264284) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9298113888429124780108) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445950812216) (lf 9127116808) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 945853788618670227) (lf 1144001175226966046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101167352135830) (lf 9150566931048665137180) (lf 101167352135830) (lf 101167352135830)) (node (lf 65427317907479) (lf 882794047046451212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3252619) (lf 82472901722126) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820747) (lf 8855139796094808195088) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228341815) (lf 9371729708147047514152) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 1098966830100152346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 13153894420) (lf 3260711) (lf 3260711))) (node (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 8855419035764380090414) (lf 57730333745221) (lf 57730333745221)) (node (lf 876611) (lf 17248977012) (lf 876611) (lf 876611)) (node (lf 3375445) (lf 10335731738) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 1204357) (lf 3359063) (lf 909817289648685092) (lf 1204357)) (node (lf 98967322140804) (lf 6420178589958019465240) (lf 98967322140804) (lf 98967322140804)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 945866983227408458) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093893) (lf 3441023) (lf 137452510462026) (lf 112710479093893)) (node (lf 11879702701) (lf 7600815248872875294748) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 9372026966613175435342) (lf 7583965261) (lf 7583965261)) (node (lf 140754200461496) (lf 7453367386077380771848) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1243022086335823893) (lf 1116985074618228776) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 9372080982320913285148) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1098966829160628236) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326211) (lf 9224065669270903930894) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539944263826) (lf 7379409277394614468624) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228309023) (lf 7896026211044618059816) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 90170758316068) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 14093533204) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3195235) (lf 945863679390810150) (lf 1122313)) (node (lf 57727649128457) (lf 7379481339386699038744) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221707) (lf 7896107283534492270646) (lf 120410282221707) (lf 120410282221707)) (node (lf 2089201) (lf 1157562559563251828) (lf 2089201) (lf 2089201))) (node (node (lf 96216999387275) (lf 1116971880478695440) (lf 1126010965705277514) (lf 96216999387275)) (node (lf 168229171806259) (lf 9150368772665060474908) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 140204713140443) (lf 1125974681821446152) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 118209782161559) (lf 1116991671687995444) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 6862999530218191224862) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 141296774479886) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 9224254820455253835790) (lf 3375377) (lf 3375377))) (node (node (lf 846764701413228684) (lf 7600833256674315042832) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516153) (lf 9371846801737359360040) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 2105382) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 7231862349700968775702) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 111062620389426) (lf 110511187435657)) (node (lf 163834346455084) (lf 9298059816646293913624) (lf 163834346455084) (lf 163834346455084)) (node (lf 121509793849541) (lf 7822338323837052616762) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974449) (lf 9126969352) (lf 1974449) (lf 1974449))) (node (node (lf 7600842271574514024582) (lf 1134990677303123992) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973740197) (lf 8043618171436002656284) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 738678858701897736) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025498824769596) (lf 1125976880844161036) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 48929945329673) (lf 1117004865827602499) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004373065261234) (lf 7896107270340352737310) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626341195803) (lf 141301337702420) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408153) (lf 10066509844) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798358) (lf 7896107262643771342864) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 9298275998224501112872) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 141299190399026) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 115458787917846) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 13154189380) (lf 24740957921293)) (node (lf 3288719399) (lf 6346391615862070296604) (lf 3288719399) (lf 3288719399)) (node (lf 12322848423588720623630) (lf 9150539933640156676168) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138554908508340) (lf 7231817306008113594376) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 6493974569610265067656) (lf 810734798842003486) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217476) (lf 1157503178955145228) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1056889) (lf 9002920912068589207564) (lf 1056889) (lf 1056889))) (node (node (lf 1270046982769180699) (lf 7895891089861657165840) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107373) (lf 9298140884738121613342) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 141297311465494) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408159) (lf 111055640772628) (lf 3408159) (lf 3408159))) (node (node (lf 270361) (lf 9372062961325334003728) (lf 270361) (lf 270361)) (node (lf 1459212463857246274) (lf 8043618181331607306286) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1826977) (lf 1126007669787672644) (lf 1826977) (lf 1826977)) (node (lf 3408207) (lf 801725403047018522) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 80273610948740) (lf 3211609) (lf 882795693897973796) (lf 80273610948740)) (node (lf 161631833489447) (lf 7822131139562495524888) (lf 161631833489447) (lf 161631833489447)) (node (lf 972891882211803272) (lf 8043618184630142189620) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8255266891) (lf 1126010968322555978) (lf 8255266891) (lf 8255266891))) (node (node (lf 7527046280383705464964) (lf 684626312694005776) (lf 137453047332946) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 9297915703657241051164) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9298122900026426048596) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979499) (lf 9224254817156718952456) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1237015) (lf 927836086473351212) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 9150341752166807830558) (lf 3825541145) (lf 3825541145)) (node (lf 118761685926038) (lf 88520215658510) (lf 118761685926038) (lf 118761685926038)) (node (lf 3482023) (lf 7231925395697705566222) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 7379535391378320605224) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 17248321572) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 16778215444) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 14093533222) (lf 40134926082057)) (node (lf 101716168319113) (lf 7379517368183718068248) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860459298954) (lf 7896161326730020814902) (lf 119860459298954) (lf 119860459298954)) (node (lf 17114734767) (lf 630578717172793352) (lf 17114734767) (lf 17114734767))) (node (node (lf 113810124972175) (lf 774702703288090648) (lf 9224471030620763357266) (lf 113810124972175)) (node (lf 102266796671155) (lf 9371756723147742019612) (lf 102266796671155) (lf 102266796671155)) (node (lf 1522266157846519874) (lf 9372081028500401651824) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139654890217690) (lf 78074720927756) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 118208171532423) (lf 900822184887869498) (lf 118208171532423) (lf 118208171532423)) (node (lf 8254873651) (lf 9297978755151535980574) (lf 8254873651) (lf 8254873651)) (node (lf 16711885015) (lf 141297579147284) (lf 16711885015) (lf 16711885015)) (node (lf 3490065) (lf 134149948997646) (lf 3490065) (lf 3490065))) (node (node (lf 990895282853224588) (lf 7527055287578597376016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 9371873823335123632168) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 6979633185) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 7231925400095752077334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 3309941) (lf 11946344498) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 8855364980474223640600) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 8855419042361449857082) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 74774709698568) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898509) (lf 783712101566103580) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 9371783744745506291740) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1157522969896304648) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549853) (lf 801717707405148172) (lf 16980549853) (lf 16980549853))) (node (node (lf 101715094462601) (lf 1080980466318344259) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 7600977379558972555294) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626072629275) (lf 141303619682324) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522841) (lf 82471291109396) (lf 3522841) (lf 3522841))) (node (node (lf 105014032031895) (lf 9298059812248247402512) (lf 105014032031895) (lf 105014032031895)) (node (lf 1450145) (lf 7822203208151649861676) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 1125997774183022642) (lf 17114587295) (lf 17114587295)) (node (lf 3490121) (lf 137449020801046) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1206988891270283277) (lf 3277179) (lf 7748542345840383574084) (lf 1206988891270283277)) (node (lf 12819226767) (lf 7526983236581629083676) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300559) (lf 9298122893429356281928) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826975031351) (lf 693629117324804104) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252833928) (lf 918821190502998046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 8855392004271011168284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716100) (lf 1157507577001721868) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2105593) (lf 882783596853755918) (lf 2105593) (lf 2105593))) (node (node (lf 87421711769747) (lf 6420169578360718196752) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058205) (lf 9372080983420424912926) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 801729254693158938) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195173) (lf 137447141064724) (lf 3195173) (lf 3195173))) (node (node (lf 1319065) (lf 6420169582758764707864) (lf 1319065) (lf 1319065)) (node (lf 117111747289221) (lf 7822320302841473335342) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810593) (lf 17248632906) (lf 1810593) (lf 1810593)) (node (lf 3539279) (lf 9002893898167406329882) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 11074117765) (lf 3375457) (lf 11006705700) (lf 11074117765)) (node (lf 57727112241189) (lf 9371657641756916432920) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211803272) (lf 9372062981116543303732) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16980517037) (lf 1157559258746617938) (lf 16980517037) (lf 16980517037))) (node (node (lf 1171471) (lf 774698305241579536) (lf 16375529588) (lf 1171471)) (node (lf 16174686377) (lf 8043555121041219354652) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9372026969911710318676) (lf 14027448465) (lf 14027448465)) (node (lf 68727732002875) (lf 134149546344456) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 47832447049751) (lf 927837185984978990) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 7527046288075924013086) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 1157509776159227918) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 801718805977251854) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 7379454313390888255504) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 9150422822457658785832) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 1098968479837356068) (lf 16980353243) (lf 16980353243)) (node (lf 3457325) (lf 111058593857556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 16778215462) (lf 110510650499207)) (node (lf 101166412497032) (lf 9371765728147973521432) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535388872717) (lf 9371909859828724056118) (lf 44535388872717) (lf 44535388872717)) (node (lf 1695919) (lf 639585916427550728) (lf 1695919) (lf 1695919))) (node (node (lf 96217938911367) (lf 837753098071392280) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 7896026204447548293148) (lf 1482805) (lf 1482805)) (node (lf 120410953375891) (lf 725156514947497992) (lf 120410953375891) (lf 120410953375891)) (node (lf 139654822838458) (lf 9395404812) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7895918115861830975622) (lf 981886979388497978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399648923) (lf 7822257243650597011486) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 17247289364) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 909805197973864462) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915351) (lf 9371756716550672252944) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 8855401018067335692328) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 17247944742) (lf 8523604047) (lf 8523604047)) (node (lf 3473729) (lf 107762206408726) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767399556) (lf 3252619) (lf 909824989183164466) (lf 7379454317793767399556)) (node (lf 11879686309) (lf 9371900836136794882072) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 9150666026733141884986) (lf 14027432077) (lf 14027432077)) (node (lf 1675407238955171892) (lf 675614713446580232) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907356971112272592904) (lf 927827290380328988) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9002857885867424759972) (lf 8043681221830785957916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 909815644542287880) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093889002893577273406) (lf 9002893890470824935436) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 972878685320454294) (lf 1144050653250650179) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124061) (lf 7896161313535881281566) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 141297310810134) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293467) (lf 84670314397716) (lf 3293467) (lf 3293467))) (node (node (lf 7010483411371519295630) (lf 7896134284241535614992) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 565315) (lf 7896161321232462676012) (lf 565315) (lf 565315)) (node (lf 778321) (lf 13154394180) (lf 778321) (lf 778321)) (node (lf 3293515) (lf 82471291781142) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112709673787531) (lf 3391869) (lf 945863681806843972) (lf 112709673787531)) (node (lf 3288719401) (lf 8043492070646436053020) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 9298276015816687157320) (lf 14966972559) (lf 14966972559)) (node (lf 66528440393833) (lf 738665113598590984) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 981871586225709086) (lf 12013756563) (lf 12013756563)) (node (lf 855785096552530070) (lf 9298122869240100470812) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65427317907539) (lf 1157515273583230988) (lf 65427317907539) (lf 65427317907539)) (node (lf 3195139) (lf 1125977980355641358) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 7822122127965194256400) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 8855220874082240544808) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 17248239642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 97863514603540) (lf 3162407) (lf 3162407))) (node (node (lf 160531650773029) (lf 7600761203478323494936) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561655931012) (lf 7896161322331974303790) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105553) (lf 1319016) (lf 2105553) (lf 2105553)) (node (lf 3277139) (lf 115459056353306) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 9597689991) (lf 3490145) (lf 9002956954059747770404) (lf 9597689991)) (node (lf 26940786647049) (lf 7600815246673852039192) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519691929477186) (lf 8043618185729653817398) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 16913399980) (lf 141303619682408) (lf 16913399980) (lf 16913399980))) (node (node (lf 43433863667727) (lf 900799095143686160) (lf 9002956974950468698186) (lf 43433863667727)) (node (lf 32439284441139) (lf 7527055294175667142684) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 9298239994716249522262) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 9002920909869565952008) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100615582834835) (lf 819754092724666420) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 7379481342685233922078) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 10805690382) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 7453367389375915655182) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 9150341744470226436112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 7896107275837910876200) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 107762944606246) (lf 14832803997) (lf 14832803997)) (node (lf 3277107) (lf 6567734527049943171094) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92919001325701) (lf 3441009) (lf 7453367409167124955186) (lf 92919001325701)) (node (lf 7181131821) (lf 7822320290746845429784) (lf 7181131821) (lf 7181131821)) (node (lf 12249052440094493409292) (lf 9372080996614564446262) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657395039200477232) (lf 639585921796259848) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7600770206283894702214) (lf 954846689523949592) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412517) (lf 7527109337371195686940) (lf 64324987412517) (lf 64324987412517)) (node (lf 119860996235410) (lf 141296371138568) (lf 119860996235410) (lf 119860996235410)) (node (lf 14020102025499227619420) (lf 675616916899020812) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7896026205551422750854) (lf 954873077803057219) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 138001528610995) (lf 9297996769550045495326) (lf 138001528610995) (lf 138001528610995)) (node (lf 9150562459341049888920) (lf 1318932) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211543) (lf 738672804676943892) (lf 3211543) (lf 3211543))) (node (node (lf 34636696838159) (lf 7822257235954015617040) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105535) (lf 9150566937645734903848) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 17248436274) (lf 14967070927) (lf 14967070927)) (node (lf 3178821) (lf 9002893895968383074326) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403045515) (lf 3408249) (lf 1098976173398753330) (lf 10403045515)) (node (lf 11611185293) (lf 9298239960631389061144) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 7822347338732888768584) (lf 14832738445) (lf 14832738445)) (node (lf 139104664330421) (lf 675614717875765256) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 1116978477548462108) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 7822338307344378200092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704470319301) (lf 1157559253780561928) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061709118423230) (lf 9396092940) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32437673631771) (lf 6420151563962208682000) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9298122870339612098590) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 17248206870) (lf 138003542139035) (lf 138003542139035)) (node (lf 3440925) (lf 90166933094420) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843072142) (lf 9371900831738748370960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 9371756733043346669614) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 107762944901188) (lf 1827037) (lf 1827037)) (node (lf 3440973) (lf 10335076378) (lf 3440973) (lf 3440973)))) (node (node (node (lf 95118293082253) (lf 3506557) (lf 115462277578826) (lf 95118293082253)) (node (lf 7583703085) (lf 9371657643955939688476) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 9372081008709192351820) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 945830694041731080) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139004497941) (lf 810740296400142376) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954168982) (lf 9298140883638609985564) (lf 104465954168982) (lf 104465954168982)) (node (lf 12617996333166656897046) (lf 1157532865769537548) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3260675) (lf 7453160223793056235534) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 9297861653864642740240) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 7379508369780556333096) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1157559254988521498) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 909834881834975252) (lf 3309863) (lf 3309863))) (node (node (lf 99517145063557) (lf 8855139800492854706200) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 9150666020136072118318) (lf 57729259970569) (lf 57729259970569)) (node (lf 23757406274) (lf 1319030) (lf 23757406274) (lf 23757406274)) (node (lf 3391829) (lf 137449289236506) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p29025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c61f864d1c3d0b5e37586ef187a1bc461d86ed0bee17cc3008c2d05ae187433083e908190b5e37586f118761bbc61e8603171a0f441e6823923621bac3778c3d0dda30fc3788c3b0c062e341e6861f22c230243268de50c0230b401d8db505ae451c7138c24a363379437586f118761bbc61e8601185a180c5c680fb05621bc437683d1079a187c30e81fd047600ec021800f00f245926f2c6eb0de230ec3778c3d0c0230b437691b10c3e18746f283e9236946de431887aa36b1bb43758c3f0dde30f4618864b1bf9379637586f118761bbc61e8603171a0f341e38de51c2f07f416f474f8e261d3a6f2c6eb0dde30f43768c3f1812193470b85f30bda13946f28c310992353a8d8c6eb0de230ec3778c3d0c0230b42fb85f3236210328d9c1fd046546c637886ed0c3a1bac61d86ef187a180461683e90cc135466a886771a95389e713832f1b951efe2ff87bf235f21ac41251ad8dda1bc41e883c7226546ae37886ed0c3d46a62f983d3079a055c010815a9a5317b41e983c7035d2f960d78aba85af36d416b911317ca03e40074be59b6a1bac1e883bf00be34a4138826b17c9444e1e383bf228e0d2216bc6eb0be617b41e983cd078e0b5c0099113002e056c6a781af186228dc0808aba85af372c37583cd078e366416b8c09057a353a8d3c34301ee0ad28d2c05f0319468e37886ed0c391fde25786ff80021fdc41c86fea3430d0c0c1519f839a06128cec5f70be6006400884168de7000401987170de5466e3bb871790d61c5a8ccd1210421438603d81ae8dfb091c3c686fd105243828cbc0f9232b017c0075193858607ea870c61321c146461268bec82f70e540bd81dc953346441ac83551531464654983611599463e373851b0b5217728c6c4991a6d05d61df85e503b905c60ba8171001d462e02d808ea31307b40d5516f8bba45bc26a518786de07b40b981aaa30b07b41b4839107a9460e25e8574940f027404d8a06831314cc2744187831200340c34b43892616fc8be8b430bf6108c8c0c53307f133fe67e8cff07a945fe1f4859b08c145f62c9859507f134ce6998d3107a945ee21184789453283404c8a28a17f1ecc1da4bed8bfe42fc1234b43892611e258fcb43013a026c58f4b43968602645f65169a2d20ed28bcc1fd047545de02d808aa2eb1c4c41151738e1a21825b8cb8d071a2dc23cac8790f2945c60f685a3011206b28b7c8190fff21e43ff481f8e22207c2ee516b86c245aa8b6c5e108f145ae2c68253087e1e643f1c8210fc545a63d88883910a220a8b3c4230ae91cfe436873e8f4b21e43d2475390ae1d4a67bc4a701f933d667b8cf507a94596147836d03fa098a8b1c1ef02b217cc1ea516183fa0db416b515f86da0a3c1ea415383de054a0ebc1eb03ad34de1f484169a6b34d469b83d4a2bb0e441a2515b90721e3a877c41d21de09220acc1ef02b145661c9834aa2af07ac1ca81d68ef702943bd86d990ae1c8a27cc6e30b661b6227ac4f909ea17723d5c8850f55455637186d8972f21e43ae4807910a201a3f2c8850fc92e56890820c904f209c2ff47418efa1a7641c874082f317b42f283d3077e05e42bb80f503b51a5e2f685e501f603dc2bb468f8dda1bac34786970d3a1a84654469b8de21bbc5cb8b8f0c022e52347c6ed0dd61a3c62a869518b91a3e34d868f18a5454e135824aa2a342f43bb514f8df61d4a8a6c0592229452e126861e993b1bc43778c9c8e131c243c951498e121f1a8a3c6ed0dd61abc8a383db216a15ac6fa51478dda1bac35883290d5e150437891470c3e093412187050f21451e37886eb04ca09ac31d8d2108c611d46f7861308411e0638487808e4321b439051458026081237cc6f90421450e00a83f48e031e7c38091418dfe000289fc015001d30e637886ef0c0a181c61c4c9d8c0a181c64e513d87ce1bd63df86f522771bcc000513989d230c289bc7090ee944d600c844b07f144ce131861ea2631bc4376844b0c3912b61ed84aca25f42f43c4512da1c61fc2869c00121a607ea399c86b0e6544ae0c8816aa2530084007512787b6193432582a5223612b23fcc8150ff120ae2ff84ad1056449641c87f6a247108c30e51218bfe1de44368826a23f112430e511d87b612bc153911b8ff220543d05119842e083a88bc2e921ff17fc87f82a6a22b006400746f98ef21be43ce82a6a22717cc2f6801b09dd44460c8810ca21f42dc3ce510d8546442e3ce91098df21de4107510785ce359a882c4df0cc1440e17482a6a20320ac2ff50bd90d61db23a8c7510e3721ac38d47d5a17a1f5287fc82b21fb20e43cf46fb90ae1bea87dc03701d943e612690f7a182092287ac43321d143ce3378c04883f0f6420f50f1a16a17fa862c6ef0dda0b3c3314421a18a1082877c79121db20543eb50eb8f161be43bc820ca1d3107c3ea86fd21cf1bec00050c5a18a1f52872c2e10421438e43587bea1c30f642ff50df8422432e8658778a1bb17fc41687058e0a1c0c00050db81e64366011800ea1af07e486ac00121a71db443586f2a1a3064403950cf80b2433600f800ea1971be437bc6f7000143262ff90bf0495431e42b878ca17742ec12550c58dfa430e41485fea18317fc85fc78d217b215c41450bb842242e63c590b790da1de285ac3d91bdd42ce1548662a163122c14186050c81) (q (ReplayFast.packedGroup 6 0xf4c0ba8b6b0dda32bc3778cad0be617b42f283cd078e1924325864d192e305427482d91b9604fc26082a90af231648a3815f1ad9372e37586f107a605d45b584b1194e05846bb4d658be60f4c1e6801102b5345e2f683d3078e333407881aa925b17b41e983c7125933361e983cd0be6055a651c6f10dd617dc2f683d307a20f1c230842700c2018c2128ca701d606b40ba8c8713ca2c145b5809b02c2345a64cc8210e9930f6093815898770e1c1da4bdf86c6068a1aec64d06b92e365ef8dd89627372c6da83cd077e359417b8b1296db1bc43758b6d0c022e325b6c6f10dd62db463a4c3787a20f348bc4c31982e205a616c5dd184b1d24431881a8e1f1c3c3964c17910a1d92609d1b7100130260a6822b034530163ce885590da21525efccd507fe37e25e9c0ef13c92e363038bc496db180c5d34b618de21bbc3758cad14c22f1463a8607005e33725aecdcd220e36da592c3e7163737940fc4b1385ce01e2557c7130e61279e01180ec932317dc1e983d1012a024c02c80ec925b016c0d5483f8bee0f4c1e8804901dd1f563df83e68d7b20942ff46438bfe1f5420e422b8eba21e43a340af8e1e2102053c64905bd01fe0878079022202bc18386f10dde1bb437586e10bda0f4c1e380a70c921af45b78b6b16da1804115868114fe21840d7870d107e190c13f8285163601fc4c846bd814e19240878079022202bc08a83070be617941e983bf03be076c49685530d7a03dc15a817f13ce144426046bd821e01e41e683c705aa1af402f89e701f2003c00f8ccf199a0ba467049e78de21bbc37586e10be617b42f284e70a1a0f746508ca30c022196340840710ca1f3642187cc8aa71bbc3768662814f043c03c8111015e04542f283d3077e029c4f3855303bd279e37886ef0dda1bac5b78b6b16da2d74300864b1c3d154e03c810f0222045405780a70dd617941e983cd078e0efc0ed855301ee05bc16c89b715e603fc60949b7820604045574553877e179408783d303b6017c03c83cd078e154c16f86bd001e007c66682ed19c11af610091aa8aa701e40878111022a02bc05383bf0bca0f4c0ed85530dde1bac35e8c990206305a35ec10f0dd61b842f985e50c02387c35e8643107e1c343e58407099e1444648455380be1bc437786ed0dd617b41e983cd078e32bc6568c970c96040c0808cdf182a2c1400f82df035e05bc00b800e815f1bc437585e507a60efc245848d08fe2dac4f28c87015e077a053c5f30bda13bc27483070de21bac2fb85e507a60f441df8553014e077c5b08b6b096609fc141828516362c4c4c880ed01d601d400889ab806a003a053c5f30bda13bc27486f10dd617dc1e983d113562d845b584b304f60a1459289910152029c007914d002a03ba4d5c5f30bda13bc1ee84e90de21bbc37585e507a60efc0ed805f01f2302420387cd0e1e21944d58cad04f60a1460280ad13cd26ae2f985e50de21bac37086810d7a268e2888ca08d7b1bb4375827b04fe0a0c14286bd0c9a27a40568c068d7b1bac1e683c70d7a02b44db89ab1c2e268a35ec6eb079a0f1c5ef8bd31c2e2df22a9c3dd0bca0f4c1df86bd0aa6077a35ec6f10dde1bac3708b6b16da180420386430d771f2c431883e8aa7025c25383dd060e079c37886ef0dda1bac37085e507a60efc0ed815d00be03e460484070f921f2c3e687150e1a1c3c408872b107e219406d864313ca32bc6568ca1171a02bc34084b10d761af46438ca70b56154a604c6f10dd63024300860717ca2f12604c6f10dde1bac656860517922f961e883cd046608e400990cc971b025c18381e70de21bac370872b0f6a036c1da89e5070a02b460147878e261e1a55dc5f307a60f340ab91a9137b03cc007492d8dde1bb4330483d81e2003a3c2c3e909dd0b5e031800e80f31bac3778c3d0de21bb42f985ed0c3a01e416b851f0a4630c461683e909cd1e0e142848f0c850d761ae86c685af01e437886ed0c3a187c37585ed07a60f1c3c182d7157602240d742d785ae1bac3778c3d0de230ec3768c3f0dc217cc1e983cd0b220d8c363822b10ee0ebc18883130e162e3451b883d02b6190c025848b18591e0e37586ef187a1bb461f85f30bda1924325913884570d8c2c886810d8e217c0fac87910ed01e637886ed0c3a187c16b86eb0dde30f461d8c3f0dc217b41e983c703ea2e341888283125a01e4340885f10c21c2c3868877107e190c2ec848f0d8e26f41b1808317c901e611581f30de21bb430e861f0dd61bbc61e85f307a60f3428d851f0a46149c61b8c31185a28dc259815b235201040078079235908ae49686eb0de230ec0fa8b8d05061bbc61e831105ae1b842f983d3079a1e1434085db0a4e190c51b883f02b61c340138783045524b637886ed0c3e093430e82d70dd61bbc61e8c3f125a17cc2f683cd078e1924325864d1862302427782d9089203ec15a83291c16184c87b47858dd61bc461d82830dde30f418886ed0c3a187c16b86e10bee0f4c1e8886110ca1c34387883f0f0a190c115848f004e26f404180ee87c30f843bac7c7226e07ea0fac6f10dda1874219861f049a0b5c375892d0dde084c61286610cc6130c26f82b703fa36546f0877503e937963b987c5902a1f12612c6eb0de21bb430f83cd078e309470b8c088eeb1dd48a483e6984b1bac3778c3d0dda) (ReplayFast.packedGroup 6 0xe1462c8c03016605ea01fc3d3079a17cc0ad802723521bac37786f1195a146c40c87290dda32bc2c881e50dc2012c01f8c75091a17748c780db0b6a329c04b8b6b023a05d40be800e81af1bac37887b30dda32bc1b181e50dde32b43708125024e2dac03c8309070e0ed437586f1019a30543b381e5006e1bbc65685f70be60f4c1e883cd02b603444f280eb1006025c6a58d050322070a068c0370de21bac140827d178a45945ed40cd8f661d9c3a386ed0dd61bc4657836303ca00dc3778cad0dc217dc1e983d1061a1ed453080d70baa146c2918ca118ea3334092812716d601e41c383b50396025c07589e501a21bc437585f3079a0ea414080cd178a072c0258b6b024a0562068c6eb0de21bbc65680d70a4631d428d8ca10baa1d1c3da8a61061a1ecc3b386ed195e0d8c0f280370dc233bc092812716d601e41c383b503960a040688bc5009632e206bc6eb0de21bbc65687470f6a298418686ed195e193442f872903ca1b842f983d3079a19f43408121020a056c8d48157192e009c020811f001e071440189e5136e035c06e49b7806e1bc4375848d234631d41f48ca281af009c37886eb07a20efc1408279178a300c0258c75091a035c04b8270900701140238b6c838b0f4c1e686eb0de21bbc65687470f6a29842f9812102ae0c343768caf0c9a1b8442f867d0f661d9c1b181e5006e17dc1e88191019e3284092812716d601e41c381c3076a025c0668802819f20643b386ed0dd61bc4657859103ca00dc3778cad0dc217dc1e983d10cda01e40918b6b0b6a17740e28097019e200e07589e4823f1bac37786f1023e32b2090c6eb0dde1bc465686ed195e193415b85531a9d047e090811f194219b403c4041808200fc5b647b5861a079429380ff02911d260f3859101fe2f7a388c1e718110bbe37786ed22090aae078822780b6003a0b7c3b502961ed4095c8630e9104a63da83b480ef337c0a18d4e80eb17b41e983c702de06aa01bc0370de21bac3778cad1a260aac03a800f01e603c403b8b6b025204ac03c8ca10cda36046db8dcd228e444c714833118b101de37686eb0de232bc1e382ab1a2600dc03a800f01e217b41e981ab160a0d8c1778a610e221924079810f0dde32b4189852703ce1b841e883cd077e01dc38587470f66217c0a58681004e08e417c8bc500f2089c61d40778dda1bac3788caf078e0aac689803700ea003c07885ed07a606ac58283630b220bbc53087110c9203d40f380650dc217943ae887703421b0c0b0868d0aee329a03ac6f10dda1bac1e983d1077e016402d880304e205d46018b6b0132279403b80750c491c4637686eb0de232bc3778cad0be617b41e983cd078e03cc07a80f105b213a40d58c15192e26dc3268d4e8557344c01b86eb0de20bbc53085e507a60f341e383bf1abe1c44401800f1a362c4c69582ab05b134ae37886ef0dda1bac2f985e5079a0efc86282f70cc201e408a8ca10966142a589c6f10dde1bb43758c150cc61bb437586f1195e1bbc656864d0bda0f4c1e38b129a371bac37882ef14c2357c3888803006e344c00786ed195e1bbc65685ed07a60f1c68d8c150c9a34ac589cd4f162603fc07b81ab160934ae1778d5f0dd61bc45308711100600dc689800f0aa6346e37886eb0bca0f4c1e683c7077e0b54155c2ab01ee01e40ed811116d5344e17783d1079a005c0088231233a2d82401c6ed0dd61bc465785ed0bca0f1c1df805900b6017468d9147069615e46958c590d32329a388cd5f006e1bac37882ef14c217dc2f985e507a60f441e683bf012e077c5b58111036601e417b88030e22003c00b8011003208c42078b608e23016c3888d6c90071bc437585ed07a60f1c15580f7182a06ac69780ff16091c4637886eb07a20efc04b8802815703ec16c40378dd61bc43888037015202ac31d40378dd61bbc3788cad0bee0f4c1e883bf01da00dc01a8b6d1a4e36cc401c27104d6300a388c6eb0de2279440185e5003e0efc1e9802103be2dac1778a6107a209c460180990e22344a401c80307a20f3411c4d1787a20efc138480385de200c5b088698bee17cc20a48038dd61bc44f28bc505020bbc530802900061bbc65683130a4e079c032801f0042015c40180dd0e561c343a487110295200e37586f10bee17cc2f284832346321c23c844b08191ea60f3814d01ba1e9e3a488630e551c4637886eb0be617941e683bf0a220bfc650811500f10bc6388880285df46a466682ef021e1bc437586ed195e1bbc65686e1023a345c090811f01e603d40788b6b160a328403c851b0cda0c241c38d811c3237340b0815f224e316433e911310d20bc438987a885df3594666810f00ca1bc437586ef0dda0f4c1e383bf001e016402d805d125a05d45828b6b1b9635fc1778079024e32842da87a702be316485983448f4f1bb437586f1195e0d8c2c881e50dc20f1c1df81a10eb61d8c38a87110eca21fc0e386c307021a341a58c5885df1bb437586f1195e0d8c2c881e50dc217b42f2838705de06843ad87630e2a1c443b2887f038e1b0c2d7868d0af2329a177c3870dd61bbc3788cad06121bb465783630b221b842f685e5078e0efc0b0815f194e31642bc83450d1a451c14e86c305de21d444287a69aff1bac37883d302ea2dac2f685e51afe05846538579228e36d26e5c6eb0de2))) (q (q (ReplayFast.packedGroup 6 0x180c5cc40b582c6057c5b4407f8666092203bc20b1b6500fe6d98e2105d2371a01bc6f10dd617b41e983c7006e00fc0d78b04807f468c37586ef0de232b41e883bf078e0f3401f810f00fe458c53085f707a600dc07789e5016a1bb465780cd00ee192c3268c97182a45fc63a8b61005632e40338e1717b501de06686eb0de20f441df83c7079a00fc087807f22c601dc53040cd8bee00dc05a85ed08c21bac37786f1195a0f441df83c7079a00fc087807f22c62984189852707a603bc4f286ed195e0d8c2c881e50dc217cc2f2864905de1b1c43b870b1032217c33e850d194213ec27e8d0319b203542ee407f816a00fc08786ed0dd61bc465783630b2200dc3778cad0bee0f341df8027019a325c067811f14c2149c18980d1234645fc63a82ff00fd03460f28120819f00fc08786f10dd617cc2f283d3079a0efc0ae81db16d6058406b8ca6819b02d401f810f0dda1bac3788caf06c616443778cad0dc217cc2f685e507a60f341df864b0a3e03340ae81db16d6058465385790aea1a3425386c310f61c3440084d302020342066c6eb0dde1bc465686ed195e00fc08783630b2217cc1e983cd038502d601f810f0dda1bac3788caf06c616443778cad0be60f4c1e680b502ba033401380cf192e070e068851f03ca0c4c0808121829a08ac0cf40cf819a02d437886eb019e329c2b68063007e17cc2f6812109ce043c37886eb0be617941e983cd077e0054007801f03be142c5b58ca102260342090c571021e1bc437585f307a60f3434b817902ae2dac5308111038601e2066c6f10dd602d40ae80cd0242325a066c6eb0dde1bc465683d1077e0f1c1e6803f021e458c53083130a4e17dc1e9803701de27943768caf06c616440f285f30c960404066819f0e161d7c3a3870d029a200401584d518ea0f7420b4121807e04842f9817da31a468a090c6eb0de20f441df83c7079a043c8b18a610bee0f4c01b80ef13ca31d40158cd4819f00fc08786eb0de217cc2f280cf0b52268a067c541016a018c0c786ed0dd61bc465780cf18b2062c34c80f702f9033e2a080b500c6057401f810f006e1bc437586ed0be617b41e983d1079a0f1c09081c502ae033c5308101192e10bc22484ef218a44ca0e2c3c7077e0d1a067c03f021e00dc37886eb0be60f4c1e6815719d6033c53041c3879a0efc17b417d816a057420c86ed0dd61bc465783630b221bbc65686e1079a0f1c2aa88110e2a21d436186490c9a0b6460a41218a821bb437586ae816b00fc08780370de21bb437585e507a60efc0ed8b6b016a329c0b085af19e6047c530811100f2033c07f8c1502421abc6c241218dda1bac3788caf078e0efc346869918b204761548348819f1bac37786f1195a0c4c29386ed195e0d8c2c881e5006e1b842fb83d307a2067c3ae870b0e8e20640a685dd004e03545e940b5807e043c37586f10be60f4c1e680d10dd61bc405a80cf192e040469740b58dd61bc41df85e5007e043c1e981db16d60f1c0db815f18b2047464b811f14c2040405a868d0695047e01f810f1999047637586f1007e043c1e985f3079a035e06780d182ae2982067c6eb0de20efc2f2803f021e0f4c0ed8b6b0be6044c65084b10a1902d637686eb0de232bc1b1859103ca00dc3778cad0dc217dc1e983d10c96147c36188770e161d1c40c85dd2346108c643848308fe279463a80ef107e011c0138bc514c20c440a640a78962139a020c6f10dda189201fc6ed0dd61bc465783630b221bbc65686e1079a0f1c01f870b10ee01041ae86c7014e3052020c041234502ce07d800e80831bc437586ed195e1bbc6568363007e1c2c43b85910dc21b1c3258c970c9201042f985ed0f09010601f870b10ee1bb437586f1195e16443778cad0dc202d402080cf016501060208013006e1bc437586ef195a17dc1e983d116da358c6828021032201446bd80eb00be20f2067c1fd235502d637586f10dde32b46a880d0808300fc38586eb0de203443248041019e1bac37885f7007e1c2c8d180cd192e17cc69b40418de21bac0668c970be617b405a804109dd034637886eb007e1c2c43b86ed195e0d8c2c886e10d8d02d637586f107a60f342f9815b14c203fc60a85f707a200dc07789e518ea2d8405a81fd00ce2f6a067cc750dd61bc42fb83d107a600dc07789e50be60f340ad8cbf00562982066c6eb0de221dc3768caf06c616443778cad0dc2192c36340b58dd61bc42fb83d107a600dc07789e50be60f3465c802b02b62982059c35d182900fe37586f103ca00dc3778cad0bee17cc1e983d10e8e00fc53085270626052c0a48027020203bc64b89e5005631d420b804187d2468a01fc5f307a60f340ab885f006e1bac37786f1195a1b842fb83d307a2035c650851b007e27940778803008a2f141888d051a9619fc0c880ce807f1bac37786f1195a035c65080cd182a03440208311007e2f12020c6eb0de2033460a80d719421ecc0f286ed0dd61bc465783630dc2217c3778cad0a3603441da88190be60f4c1e683c702b602cc009804105be192434040b3a3520f3437586ef0de232b428d86e1078e02cc0078abb023e0b64324867c81671bac37786f1195a146c3768caf0b22079437085f70bca02cc5b585b50716177460184832346321c05a842508f102ce37886eb0bca0f4c091807906fa) (ReplayFast.packedGroup 6 0x16048c740418072025c37686eb0dde32c401b83d30bee17cc2f683c700b2017c0d68b0703ca035c300860318f62f2c20a8049004e08ac02589e914c6123c189852701b61cb4421874b029a040407f830d193630641f481fd0081035e37686eb0bda00e402c83c707a6017c0d680d7160d066e16c8dc7058230620bec1231c3e365437686eb079a0f1c11d40398dda1bac1e985f70be617b41e883cd078e066c07689e90072056c0d78a63160e06fc0808c9b02fa00e437586ed0bee0f441e9819b01da27a43778cb1006e31ec3008d2719ba032c68241bf99d632fc0658d10807300e437686eb07a617941df81bf16de077c0ee831105550c26225805d011906fe37686eb06122c1c03285f707a20f4c0cd80ed13d21bbc65880370be617941e6815b14c60c441d383dd07c231ec2548029179606fc688809b191244c423c44a983361bac37685f707a20f4c07689e91976026404d8c070c6e32221f0c527091e0a140f486010056037420387310f7a1f421d3c6eb0dda0f4c1e685f302b6298c09185f70bda103c2778c7b193600ac0808cbe8623048c00c8017024e37f2184c0390dda1bac188892d001e021c042830917b90c4637686eb062231ec2fb83d107a6066c07689e90072001c09186ed0dd60f4c2f985ed0bca0f341e3815b0356298c15580f902e600ac274850b1952336464d84a919490c46434819b80721bb437586ef196200dc1e985f70be617b42f283c7077e009c6fc86010c0631ec5e5822b081a012c024804314c627a40f383130a4e123c18880dd0f521cbc398872d10421ef442187b910461d2c0a5810f03be2dbc0898ca50a16066c0df81ab038303e411341bf82461bb437583cd078e2c1c08080ff193630641f482df03fa02520cdc6ed0dd617941df83d3021e077c5b786e10bda0f1c67381af037e070458383b503361772188c6eb0dda00dc3778cb11bf2180463d8603179601244f4804b14c608ac01383d30bda0f1c0328311074e06bc583806701fe2f740fe8c18874f00dc24786ed0dd61bbc6588a630a4e0c4c0f386e1029a1d3441088450c7d0c4601b86eb0dda1bbc6588df90c062f2c1e883cd04650c3609186ed0dd60f4c2f683cd078e06bc16f8b0701fe3062184c6ed0de20934312423b9a960b7c1618c18845700dc37686eb05060a145e5804913d1049e09186ed0dd61bbc65885f30bda0f341e382df09de30643278c9a807300dc37686eb0dde32c411585f70be6105401b86eb0dda08ec4f4848f050a07a43778cb10dc20f4c2f985e5077e009c010803b0072077c5e58a6316de180c18885270c822104421874b024e052a17bc6eb0de2345c31d42ef90421cba11dc3d30bee0f4487d41c5850a123c06c41278226144465241238dda1bac3778cb1006e0f4c2f985ed079a0f1c09181ab035e016c09381c502b6298c11d8c7b0c02352c66e802b028627a46b1807b107908ee2f981c50bee10520e2c127078e17b41e98123035e06ac02d86ed0dd6004400780f900ea03c407b81c516dd049e37686eb0dde32c401b8127045731ec3008df8824f049c37686eb0dde32c401b803b07c1049e37586ed0455048e11d86ed0dd61bbc65881232352298c189800b00122c1c32480370dc20f4c2f283bf004e008400f81df16de0bbc63d8601061a352c6b18d2707ba040408981b3024e326c6528d7b09620612177c5f70be613d4206423b8dd61bb4091822b8bee17cc115841518f508ae37586ed2352298c11583dd0dde32c41898649006e1b841e985f707a218041868d4b0056050c4f489e71ac508ae37686eb0bee071e2f98417171a31ea091c1230dd61bb43778cb1006e17dc2f98df90c02103463d41278dda1bac2f985ed09ce08ac64d41238dd61bb417b8c19160e079432486ef196200dc37083d30be60f341ee82ef0a1a31ec24586010a46352c709823b004e0c3420383a7075e0c2418883130f921f3c3e58c3f1796298c442882110c601140ab876510ce1cac4f4810f024e048c33d80dd194a2dbc0c884f7038d08ee01b86ed0dd61bbc65886011c26352c1e985f70be617b42f283d1079a056c66e8a63005e00ac0a18bcb13d2358c11d8c3701de03b40ff8991229a112c0788e0b0aea35ec2a58ca88a1b1bac3768b070bee17cc20a84f58dda1bac3778cb109ea0c441898bcb0096298a27ac02705de192437686eb0dde32c401b86e10be617942868a630a4e13d43018bcb009227a4142848f0a3619f42848ca50aa631fc1f48c9b020235022a9c1e50b1e01a406e87310e5a1ef442188230e96177427e814a8a3700dc24782850dda1bac3778cb10a4e0794430886710c62084395874d01ba0534034810118fe0fa464d44f58dda1bac3778cb10a1a298c293802705de079432480370dc217cc2f28d4b1c261a04080886110ce326c431882107d2206c3a68c7f0296121c2c7810f09ea142c652450d8dda1bac3778cb1006e012c1f0cbcb0c0637e2186c48b0c02148c43242f7856e154a115cd4b1bc2132470941c58dda1bac3778cb10be617941e683bf0a1a0bec65280790cda045c6b3419f8b220d8c363819f038721fc090c8210ec502d605a8b01159e059453f40b5816a2d040b08c54823f0f5c1f040d79a0a35ec0c88d4a819f033c199832d1ba10346389876a819f36141978d70819b00dc37786eb18b6)) (q (ReplayFast.packedGroup 6 0x180c6224179804605e2395c4cb0cee3232393cc9d17711c2e6fa84fb1abd00e601c91471b4d1bf63958d5716ba0bac6ce4641806e1902336c0370de21bbc33686930d36315c3038c428cdb1bc437786ed0df900de37786eb006e2db4336860518f11a96301860517e51a5e5ff8b770c0e2fc2122c56d098105e607881cd027d01ee3c986a50f5e21ca01fc6f10dda1bac5f58be90d22448c5f3403980720fb437886eb1a4211d431d843104ca00fc34b807b0ada1c2c194817f1b4e17cc2f285091c0a3804308824505c20bb40bc8d5e848b1bc437682110ef221b43c5914b04891bee37886ef0e4e30e46148603185505e6011813e80f70fb423a8431007e1a5c37d8be50de21bac31d8265079a0f1c1df834b056a0b8417f8023001e369c1e383bf069601ec7028d7706661a6c10b821d1b1e004c66a407b9c4635ec3088333217500fe1f6847508620f1c1df8347007e01ec6d38df9077e0f3417c872b02f238141978dbe807f0efc1e682f9078e0d1c37886eb0c7609942f685e50aee033c01f81790e5a369a0bcc3ed0de21bbc1e883cd1842308c30186011702306c5f28239007605e402480be8e5b0fb4395802301ea003c5f286fb0d36085c10e872d05d236240098cce8e5b366c0098ce08e572d7417482ed1ab100fe6d9803f0df2371a393c6f10dde2e245c5860117051c8e1f685f70be6103420a801500851c561f683d1079a08cc11c81ff00851c4e890820e8d1f004c021407b804601ea20ecc33170e180c61a403980721072336c6ef0dd62db45e4407b87da073405f80f107da17b41e3800f030601ec0d544118dde1bac208866d0cd619a45f0466d8dd61bbc20880790cda2fea33fc023039a031a320c3cd077e0be401f80788b5330846118603170100e66f785a90c6e099485a851b0c261a3c01c824b0cfe1e3201cc0390c261902347c613216a36e471487230e26374438a868e8e4736e47148613216a17b42f2857301f21c4c6e8870b0e2b0ca4864470b87da0f4c2f683cd078e0efc15a82ff00460734007870b017d1c4e30982e923311c3641785fe8b5316a46f7470ba1c2060a2d4c6f10dd618ec23190b50c2616a237eccab1786181c63946fb87da17dc2f9840d082a1b8600f913e80731a7c34c80388d1f0fb41e683bf01ee0ad40c681cd05fd19fe42b88290c2617fa20ec41d0bda17942bc83c7077e0d2c85a867f1c2235e43478333219119fe85a86f10dda184c8c8861e8cfb00641fa441d84ca1bc4375863b08c642d42f685e50af20f1c1df834b0dda187430f8433049a107433f8e110d1e19f233fc61321dd107637886ed04ca1bac31d861d0866118c85a82410bfe20b440a87d7083a38441998d788c870f5c86043ed87da025c37886ed0a36190c17b467b84d62fb2320c6f10dda43d430e43ed8de21bb41f686410cf601846d591470c3e19ec03085ed078e093402f83ed0c8235e42f283bf069615e4708868f066619f6124878d10ae20a4878467b87da190437886ed1a46190e212861c8c83118c30983d90b531bc4376861d0866190a1f6c6f10dda16a417b861f00c2017c1268d79001a1bc437585ed0bca0f1c1df863b1b5638341329147069615e4708868f0666092c1f6878b1b8621b415a877921c916a637886ed0c3e093430986f10dd618ec13286fc8aa726bc4e8809f1311147e04d809d1645146e2fb85e508f20bda286cb1f1385015e0d980a500021bec391405580ae000c02a450b83ca0404187814c89eb00ac13e80670f5112a61b981aa88270a44075441197c643cc5fc43ed85d20cbc10883e1a17209121d3c4a3053203b2188c4110be2104a186c49122f508ee24c85950bf508ae25080ea838f09ec31f41bf8cbe167436941ab83da06ba0cdc0fb098105f61b186c482e314b42e284930bf5049e2ee8c310395048e0f2835f00ce068a071c2bf05863dca06bc001229e059a055c3130a4e1774612814880eb14c40ab4043804226f2020c01f01c608b4028403980820c4401c8059012e1bb4375803707a617b41e38043004e007c06f800f13d202ac0f48285091e036c5838727035605c403a8173110a057462e8b6f19521d941c085af0391010602081230dda1bac1e883c70086035c0098263024e2f746cc824f1a11035e2f685f70082468c230803900c2010c00f86ed0dd6003c6948b070157010409186ed0dd617cc2f683cd078e13bc64d80ab020a040460c8a6315760b62055c6ed0dd6048c2f980410bda13bc64d86ef19620f341e38d4f1a7a193c2638c190156351a021c6eb0dda17dc0e380418072025c09186ed0dd61bbc658803707a617dc2f985ed079a0f1c02080d71936147c0be86010c0631ec5e5841500760124021804b004e08ac00789e914c607a424780db06261cb4421874b029a040c0808c19160e0b6407b81aa82fb352c37586ed01ae326c3778cb10246387c3278c19008200e42fb85f3079a0f1c265817d05b2384c00d83f701f6003c00f841481af010401c86ed0dd6035c0cd817d1a96006c007801f004646a466e8d630286298a0cdcd4b0246387c37686eb0be617b41e683c709d203ec0cd40d7808200e404b81230dda1bac3778cb1006e17dc2f985ed0c02180c63d8bcb082a0fa41f6803b0092009c1158c7f001e27a424381e901b61cc43de882309d212cc25a8ca51952) (ReplayFast.packedGroup 6 0x7940cf4763940e28a23aec0630ed5142e290850a838f1ba40e3417d8dca05f21aec6e706b91d660f28bde8eaf0c748af43e787ae0f9a340c6e70d0106860f281a0833b07940ce41a383ca068a36ac6e30da91b5e37186d687cb0f5c1f243e387ae0f8a360c6e50d8103760f480dc81b307a406c414d83ce05320a4c1e70291052e0f3814a8d871b9436146c78dca1b1a35fc6e50d7d1b1637286c48c7f1ba431f475590421fb23a1c8210f9d00063d780008e771ebc3d147398f5e1d6239bc7af0e851cc63d7873a8e331ebc38c4727902a1d5a392c8150e711c7e40a871e8e47210c3f5471d90861f8238ac8430f2d1c2e43188088e0f218c400470390c61f2a37ec87910251bee43c87dc8de321e43d646ef910a2042376c83910991bae41c87548dbf20e439b46d390ae1c72294c86d0a511a9643688308d3721ac42445ff905a17fa2eec8230bb91a3e40e85dc8d17206c2ee468990321772343c8170bb914a64078528876b1ee41da44af8f6e0ed2000c707000112ae1ed84aa89530f6c25741c983c6072206dc1e901b5072e0f181ca810b0214254430d8b7e0c320dfc6ed037d104e0f88412845707c4115430980320c2203ac1ef00e91a1600d83f68083004c02041c583d2071233fc6e90f0519b6299918c82f707ac0bd40ef83e203ba074c1f101d1039e0f880e681db07c407640eb83e203aa0d4c1ed0351069e0f681a6835b07b40d641df83d6077a0edc1eb03b51906309841e8bef1ba4858415b83de056a0aac1ef02a9055e0f781568be71bbc34545ed8dde1a222f2c6ef0d0d16a6377868483b307ac0ec41dd83d6077228dc6eb0dbd107637686d2874f07c41d344118b32461a1f6c37322e10f4e153824504910f461da85dd22ea1eea1e6c5ff0e6220921e3c7b107690efe1da87bd0f750bde153824b048b456c3cf41af839a02fa0bac05901be023a097c0f1039a4692067c5ff105a205438183d9000101e61ec90dc80ef017c33f403f886205fc063403b802a105201cc8150e4900de01d812f006e0f1c1df834700ee00e404b85f30bca00fc28d851100f2033c07c8244806f00dc03b80f50e1501e61df83cd05f21bbc2f985e50dfa144403c8c1d0cd2308a01dc07701f600dc01c809707da17cc2f685e507a20f343858233047214448628013098212f4007803b09de0fd418682f6825f01dc37686eb078e0efc35886af0ade0d1201bc0371bf103361708329056900de01b80cd007f0f441df8039012e09c437886eb0c76146c6db8dcd0e461d941358e29065e00fa066c07701f6033401b83d1077e00e404b827100ee17cc2f2851b1b6e091413585110d4a1042066c039012e146c3b28174806f04bc1df83cd006e0be41e88039012e09c403b85f30bca146c3b280cd019e09142b685110d4a1904208868f1b4d033601c80970a361d9401b8723025e0efc1e682f907a209c437780cd035e1a9420886fb0d361c9c335866d0c0a31120d7c0cd077e0f3417c86ef0be6179437e8511184619a420e412f877e0f3401b82f900ee1bc437786ed0dd60f1c07a80f90dfa0d1435880cf0b5100de01c80970a361d9403b80fb07a20efc01c809704e20fb42f985ed0bca0f1c0ba82450ada144421786a508221c9c01b8131026606140078087035500de03b80fb0bca17cc12285110d4a00dc2b686f10dda0ac437d866b0bee04bc3b1861e825f0fb403b856d085e03ec12283d30bda0f1c021800f171a04bc22581af030917de37786ed18ee1a44638417580ee03ec1e883bf0072025c13883ed07a617dc1e683c702ea0d2c15a82ff0d4a1044393871501da1de4021472784d636e238ac4110dde19b438a86010c0a1c9a38ac66d006e1bbc37687150eb91d8e10087628ef30f4c2fb83d101da004407547158e2a180c3498ba48edb19dc339476b8ada10c23b2c0770dda1bac2b586ae8d1f1bc437786ed0df6082c174866b178e2f0434786911ba11cb641c88588e5720e44374727961e02644cf4697813a027c4c644118dde1a5a03bc077077e0f3417c85f30bca142401c80970dda1bac1e882710a360bdc39186b11c0a369c1358411007e0cbc6e6441d8de21bbc20e47238dda1bac1e383bf068e0d142b886ae8e2b1bbc396869a8e170fb41e883cd046608e400991288d4b0fb42fb85f3081a105400a912880ef01dc70046978d2e1a945bc860116e51a3e5df8601174101de1e883bf0072025c13885f30bca142437686eb0bda146c17b84630e1603cc391807705c21a3c6d3826b04221dfc3bc881510da1c943c580a503621d948628715056613a439586b10e4e0812395c3d30be60f34001801302b604da393c03904d60fb41268201048e010c1fb861119c62e34711821d16e51c5619482a904860934101468f87da0f441e682330d1e08e203bc72301e60f441df8039012e09c420882b10e2a1cac37d872700ed1cae1358db28e1717cc2f28509079a0efc17f83d1077e00e404b827108221c2c3b590c504d617cc2f684e90dde0f441e683c7077e36cc6d68db50e5634d23b5c039012e146c3b2c6f10dda187c3b1c6f10dda0f441e3826308a218723aecb4d17e602644e647278dde00dc335866f0e4d01de37786eb0eba00dc03b8ba68ebb19ac3378c6c8e9b07ec2ff91af0ed91cc6435876d03ed1cbe85b87c08d2f1bc437786968e5b)))) (q (q (ReplayFast.packedGroup 6 0x418a6bcc0fb1af20ad46b8d157072a07742838d709af303ec1cd81311aef07746b8c5c3098135b62a684ac8cfb112c33e425b84ba095c1a6425584aa096c1a641bf86e206fa6b3c7c51069359623a842c80631c5c0184d638e621f1a6b0c01708a2097c0474d5f8746173c0ee40b1851602c40754d598a7214d43424d57872e146a6a8c01b07f210bc5e485330b7e164c249834e847716f411d4d4f8b4606aa6a5c59f0355351e104831d04093506009822f040934f62568c89104134be009822f040d34ae1ff83e29a53002c01184c1097e349e29585108e731ce43ec4d238b360d3a690c20506da081a68dc7190f8d345e0a18032809714ec0254d138ad6130211dc52d047534461b4817723111e9618b8d0882630e6c09885c903bd0b163d282c49a130a3c1b3834c99e733cc1f34d0588660f9a681c6ff095533ce89684ac99df0fec02a4ceb868e060a508c1f103d607bc526896701362842673c01b06e218540df83f899c7187c31083710b421072155c021055533862958cdf8b8a0d3a66ec56b085d05fe1ca85c302fe076a66cc3d9084133561738bec999f016406f801102ea0234666c373231132fe29785f299770c942f64cb981fe14740a4430586fa0c1485f4cb18b2207d45cb86c5066606820e1c1c30d8909fe13f863e995f171c1ce851a995b11242164cab8a7a0c9c0ad4ca9853203ba09ec53d02ad04e609c800b0279329e2b5842f001a12fa651c45d0cf92d0e2ca859b097d2c3e049808d052203b201bc037161d215e01b885690d700dc4354811806e204211dc037047505c601b81708eaf00dc5a145fb806e1d5a1eac03723090d3e01b85fa869b00dc1ea42dd869a0edc1a742db85ba0f0416d4ca186de0b6407b9188993b018c1a24c9b8dea0f9257fcaff16cd2b360b08acc992f1f144274c8d8cae12b4644c7f9109d321e3e784ac98ff2c6c1f24c7b8426081a63cc3d721b931de1c786d698eb16ec1c783d094d729d408889fa93e329ac08989f098e32b845a8815f18912c6607c856f03092c565338b1902c62c52636c21d04193176199824a98b70d641e840798c2601e25d4cb0d1752026c4ce4c5985ce0a8a62bc7090491210e86a8842835f017c0d74aff98a6057c57f4c55865e0bda622c721014530fe307854f183505d600881749877152c2564c39a20243f41514c37836209940634c35803e465a619c0390ee530c6031856d085d30ae87183e696831a445a04c2986c20f42612c69b0d79308e10b820c98430b0c0fc4bff97fe0a9260ec21703ee45441064c1b87b243a260cc2e1056e0ac260ac21315752226444863e98131dd41f1407b80f6092a3dfc7bf07c9301e0fa8688980710cc26187b28e5b19c4396910097130f6c5c44bffa23612b25fdc1f717f344243b74bf3904e1a943064beda196083a444c0af11112fae07b834697d3184c3df4be580ba114421643cd849e0f325f1c31b0be52f860f4868f0d161c3c09580db075e05325efc59f17bb0da40d64bdb8b2615e25e9c061001d2f2600d83f4978f0e7c0ee404b80960c8c0ad4bc18ade03e425f4bbf818e2ee605f8ba7851603ba5ccc31505f52e363bf820c9717358c6b083d4971313ec40d4b81827e04d4298815a96f307d485f4b778986150425f4b6f85d2083a5b6c2ed041d2dae27884c309792d862b780f909812096126882496bb0f0c1e482d8969b0bac1534169a2821bac0b44b1383b6031a587c36d050e0f52583c65f0d692c1617482a28ca719dc3294b01898e3db240bc2cb102d2b3e29b815695770adc10343d385d22634196879d07a642dc1268825041d29fe174820f10b3084c42c820694c7084c170820e94c30b1c17f484989f62122514d1690dad281e18e823893d30b3c15849e789923d924f2c2d1040d274624e8412905b20b44dec7910f421f0204ac0fb0569024604a8005012126de1ec854121d126be86a81f693470c6c2f6499f81f60aca4c8c3e31bca07da180c249048b091415242fd86020ee417e498d865a440a496c541097e130c1f34885843a083a43cc4c3227921de26f83f890df0bb41748ef890db1f34347486390c612fa435c5590ac617ea434c4db097d219e26f8865897a218e00383f890c31bd41f14859856e0a8a039c71f00e5215e0c281ed034a17ea426c4c309592126176811a908708540fb484184d620fe17682108f471e8c42d483d84d6084241cd12f048d20c615f82a2905f08545ca47b78f6e1b5a416c01b0ff243b42a58641095a20a621984c307f12096109820490470ffc73448218cee195240ec7a30bfd206e0a181190d3a450240cc7050f420a8a40bc3390565204619d8810902b0b041514813893a03b2408c34107a9203e2d283770355202619482489007195434d879a88b7116c1fc48018736077a3f6c4fb1f511fae26483e68fc308940fb47dda1ce44ec86390bd0faf09240fd877986521de23e7c7f90ee51e4e26487928f97016c88a47c1865a0a9412482b70f7b093410447bb8cee209c42a86728f73131c25547b7903e222a3dac2cf0f591ece00d83f88f6319dc26586548f5f0f6c00047ad868603dc15947a38ff212aa3cfc01b04111e5e02f80f121b11e4e255878da25a0f9a3c1c0f305691de615b82b28ed7152c25447658c7e02bc347403f80c600fa27ac48d09e902ae0f380aa833f) (q (ReplayFast.packedGroup 6 0x7ac0f68afc9563356c0f581ed183e2ca40b08ab09b8707ac0f78003000e04da6dfc05d085d36e62fa85e70a1133662318cd89b6f11d42184db5850a18fa6d9c0af0c7d35a60f58b3901360264625863717cd1d96142848f0ec9356e0f581ed030e35d25b4c05d08a210ba5a0c26501791a665a086990d262da25a0cb41167131de3a78aaf1ad12d962dd8c76838b2d94247828507a20ed40ca819905de32640e281b302912d961428b6481570a14293831306c602ac5b2c1bd037606dc1da82ef19322d92055c3630b22123c142852706260f442ee81b9036a2abc0e281910155149664c82ef0a4a36b2094c30f050200a41da812905de356a6d7c5f5079617ca6d6c02b091a35a60a68d5b83220372094c029050204a40a64d55804e1052345c68b0e161402699c1f103d626141428b3a959707ac0f68b3d02c22b2a566c1eb03da2b32673c1f103d626142478483167618b459a4a0983d607b40f789f302c228225b2c1c50322052257ecafd02be2d92509c1eb03da07bc509815f13f92cfe0f581ed0d222b365668b3e99c30ad4159839d19b70c5417f4cc98b32462237fc6ff09590cde07b83370565331e1ed83d71d11331612781f699830f6c1eb9072997b0c7c65bc53702b532d665a8cdb042e332265ac215044a36ba64dc599035902260448d4e8cbb0c8432e85ec97d30a440774b8b89c2138c1a74b7f889210ba521c413092e128c31d4a2d86ea0a1c13149cf885e124421849cd888630c24e4c6c90d690fce00a83f28edf1a943b749b584be031422e862119ce188a4c8d1410dbe43f40868163054920ae0038005233d1f562e7851a8f4b131c410475b859e199a22dc01908b51d661c882090f4a081a379c4911686130467084be8d871324256465f849e44440fd86df0ee1194600890ce8bb70f5c3ea45d5995a16fc21744c587b620aa210c0f723410ea6003808c846707c40f68017011907261678206838713ec88e41a18a1204e20cec19d1be5034e2fa81f10bf207bc20680d300a906762b68d74820b08544c840d387960f3c11940a78bea07c40f581ed0bde07bc0028003000e1bcc68080170022034c4b98961130e041408080ff138a26d4277865d0cbe19244e689cf0626149c1b18591033a029c0c289c902c206846b98cc51ad21d7c5c19173044a1a020cec1f103d6261c0f7896103da25cc1e583c5079e0ef409b89c7022635546608d5b17162e0a094c12b025104161e58d01078a0ef41e780171a66004465e86f31a76070c10a8d3481a734040088105197a034c01483c50796005c1e783bd1a661bcc0ce8d3a83870f141e583cf077a34cc0cec3d703e207b489d8861217a10cc6d681f681a71bcc08281ed03de27d40ce858b01a5067669d83d71935034e68081050de634ec069815d03de07ac50581ed13ea05840af8a39033a290c00b81c303921aac2628a4710fe04843ac41c983de07b44fa81eb1416034c0ae815f14720f141de834a83870f2c1e285ef03de192426382df1a8a28b42b58651083a291a0cec1ef148607b44fa85e70bde15e434686ab148e1d641b181c281a707bc0f689f5020a1bcc003800503d634b40c280d30ada350c0e4858b0339072669d83d717d20f920cec1eb03da001c0028d01020a34b40c280d30ade005c1e583c50bde07bc0ce864905be10745168651148d067608281ef03da27d40ce87610e1e1d7c383875b182e034c2538d2d03d6282c3798d3b07ae001c00284d30baa176c21081c907520362210c1eb03da06142b78d530ada350c307854103de282c04d842081a7001400381ed03d604146968183030a07bc4fa86f31a7617d42f385ef1a8a139c51f858b098e0674090887f098a034c2b944c58d1a1aac52383630d85034e08281ef03da27d43798d010bea17bc2738a3f0b1606745cb8d451a761314002800703d634b40c18329030a15045058cb5002232f40f085711aa618445bf809901a601ec2dd868896ff07ac0028105000607c4687823188ea02fa082cd010de608c400b801116fe07bc0f689f5117232dc0828c9a971708945c54cb783de22e489d8717217a32dc6d98cc71b0e364e10e8d929b6744ec85e81f103da21840fd84331b5b09340484cb7806607e46634b7f83de22e46688d8b22761c5c01982151b3d08c63798dd5000a000c0038d01002e004411883d703e207b4000913b10c21f1c85e843307ca0244081824d03f508c61e581ed079e331c0148cb7198e050c6aa802907960f3c07f8b7f03de07ac09a83cb03da0f141e782d5055208c40c18b8f1616057c6b44cf58e020a9a63fd0e3217a0f9408181f89707040407f8c7e814f17d42f780a6937307c40f78b83145e00a44dc4cb784622a12379c015003232dc1de83cf07960f1400d8cf50de6085467c46f3802a006465b8ce90de6050c6d64b7f84622dfa6d6c003000e07bc0f5801919da04d4170801500360f2c1e78cf90462240c5f646f3802a006465b81ef11721bca6d5c3ff19a502c624b80b09b4f133c6b34d9d87ae1c126b3c3ff0cee0f946b3860c818b005c12f82088187030c00480c49b37017c0e6812f01e236660c185990355365618a82069b1f014c026852d09420d3a3d3c3130a4e052c289c7a701b5143e28985e10a1d362629685089b0b0c5c14482389b03173c0ef4d7f804204fa6bdc3d707b2) (ReplayFast.packedGroup 6 0x68c35981b9038a06f406d41c583de07b44fe81f112f6236c0158ad710c20fa46f341bd832e07b40558ac715fe0d6437281eb14ee0e040f789fd0bea0f2c0f0872905de07d41da86c1062619241ad41b9815607b40f58a7703e225ec04d8ae701322a946ad81a3016a065c0948ac70c622d944448afa834707b40f580ab14ee07c44bd81b915ce068c04c86391549068e05581ed15fe05242c48aed03d6356c2c68c71158e0d64372812914ee0e040f789fd03e225ec0f081a2837307b40558aff0292162457681eb1ab616346388ac706b21b940948a77070207bc4fe81f112f6078404d81a39b5e2bf418984af0e1e036c013802b0cda2b5a0cbc1ed01562b1c1998d5a82932bfc0a4815f8d1a179c1de81eb03da356c57f80ab158e1a4c28d80b4829307b40558ac706b21b940f58a77070207bc4fe81e10d8a22040de83be825307b40558ac703e225ec6ad848f09062bec3148ae681b318b405a40ab9ab602ac0948149065603620a4c1f103d6356c055815f131e07b437486e515f62d9c30a861716a202440348cb2825307c40f58d5b0156057c4c7828515f609e43158b2281b3356c0558a130e92356c0558a13037a0362091c3c50bde196c090c6b7083903660f881eb1ab602ac0af898f06ae284c2fa81e103da17e425783bf217e0ed438a871d015e22045cb8c990a4a2d24090812901b2048c1e8858f032a162c638814d02922d62091cd5b0156057c0f581f1131e0d5c2e9863f15f6048c57f86c50d3218b4317851f16a9048e0f881eb1ab602ac0af898f06ae284c0f686170c2a2c545a8806704a6048c5c1843e81b307840558357217e048425780af0e1e07c40f58d5b02be263c0f680d900ce01a458a8c710c3236d457d412183e207ac6ad80ab02be263c1ab81ed0912123c6388afb0c2a186457f8b1500ce32c2055cd5b03e207ac0f081ed03de2ce451d89c1032e14846d78afd0dce149c05589c9183e02d41c781c5189e04843148c4a824307846ad81eb167207c44e081ef147636bc57e86e70a4e14840cb81ed0156272460f80b5071e071462785bb0242120c04d81a304fa2f5430b8aff0b22207c43f86c6834712bc1e8870f03320362055c1ef147636bc57e85270dce14840cb81f1138207ac59c8d5b03c202ac6278285091e07140dc81b507160e1c3d38be71562009c0148d85172502ae0f58b391ab607b4055838f071602d43178be6815736bc57e86e70a4204840cb81f1138207840f681a3077e02ac4408bd500ce341c048861515fe19362c886c6834707bc51d8daf15fa149c3738121032e07c44e081eb1672356c0f081ed04fa09e45ea8be7034618643178aff189202d42c886c7091216ec603452183de28ec0dec31309e904860f78a3b0bea1924090830706262ac44d18afc82430f142f786490c9a314c20e81f1138214845ea806704fa065c0f78a3b03d62ce46ad85f5079607840908195020203fc6268c0f09d20b7c59481f315fa1adc12986e70a4e1e5485f86350c4e06f41c5876517f904860f78a3b02421d2629384f59b5e2bf2090c1f1138214845ea806704fa07bc51d8d5b0bea07ac0f685f909ea310409085d90b1e162c3d48c71189a05260138d36824307c44e081ef147614845ea806704fa19240cb81eb1672356c2fa81e102461c443af8121005204ac5c98149197606d457e86e7076919363b08afd0c9631343268c0f03de28ec189874903e227042908bd500ce09f432481971ab617d41e583c50bde0b7c27781f307d2094c62085250f311d8632485f5079617b23a4c6490bea0f2c624835b03e22704244852117aa019c13e86490bea0f2c1e285ef0c9a192c6078c4d05be13bc0f983dd22d5148632481f1138217d41e583c503462bfc0558281172617b457e864d1c2e303a055c1a315fe07c44e081eb167202ac62786191892122403485210e1e036404c809b17ce18c4625452183e227040d18aff0156313c30c8c4900d21b940cb81ef14760f2c0f083c50ec21d2460782df03fa097c5c9830f0c5633e4257826917cd02ae37281f1138207bc51d81eb1672356c2fa83cb03c202ac1adc5ed15f9068e0cb81f1138207bc51d83c50bde185c30d841d189e3124142848f00d2163c1ad876103460404626852101fe303a290c5ef0bea13a40f889c103de28ec1e583c505be0b640fe8b930d6e2ca407d80291ad22bf4670810f0f4d0d6e0f889c1091e0a146d941979ab60eac1d6835f032e0d6c0c9836317aa303c6298617189e33a40f889c1091e07bc51d85f50f5214842938c4d0cba2bf2674cbd5181e07c44e081ef14760f2c1e78027005245e45c94c518d8e12246034a6983da07c44bd8ac71ab609f41428a970c2e2bea402c615167d10f624480690d121bec21e40d59ab629a450489c90c9207c40f581e103da25c45368c1f0b5e02d43718c510cb2196c5618aab0afe148418581031aa6153c2a68d4309a62da440287ff19d21d3c34480d5029931460f581ed14da0e3c2d78acd167e160c62886be94d327243248d5b03d607b40b18165183e02d434f85ad070629a453e83590d82314643a8a7391061b5a534c1eb03de07b44f586590cb629cc5348b638206354a57dc1eb03da2bec0af8b62983f179c1de851a95fb356c57e8c5096530f2c2fa83c505b2268c04a4aff9ab607ac0f68afe95fb))) (q (q (ReplayFast.packedGroup 6 0x58c0f581ef03da05944f583130a4e07c44b586e703c20d6436283bf10fe0a1413e881f14f22c54244861914dd048e06a8d5b015603640b181eb03de07b40b289eb0626149c0f8896b0dce078434f85ad0706048c53e858306b21b1443f8881103e0efc244848f04fa29bc53c86191629048e06c8383015616b434f80d51ab6058c0f581ef03da05944f5831303e225ac37381e10246160453786150c3629e458a828506aa28a2091cd5b015603640b1816502420e0c2d6869f01aa07ac0f781ed13d6149c37381e10f6d04860f681f103d625ac244848f14de185453c40d981aa1b9c0558d5b03e207ac0f081ed1412149c18980d90c92272409081610b0a261460f80b50b5a048c015848d02de04a440f83ad04fa21fc3638b150c2e2b32091c0ab03d607b46ad80d9139204840b08c1f016a16b40f889850b0a035450485270dce0784091843d0a9e380a091c0ab1ab604840b081eb166207b406c89c9183e02d42d685850c92035450485f50bf22ccc091814907ba1032094c1eb03e226140f08b3b1a66123c094414983d607b46ad80d9139202ac0908161183e02d40f889850b0a192406a8a090626149c1e583c5079e0ef40a48b3707d2379c2a78b3f1bb6186c5b48b1500ce33fa0a4c101029a13543ff8746824707ac5998b3111d607c44c285270bea17e401380290e0a2184091841710be0fa43ff8b3702021352091c8350626149c37381e10d021d94305412183da07c44b88d5b015628240908029037a2a0a090c1eb03da356c06c89c9183e02d40558a6d0b5e07c44b8864901aa282418985270dce0784090815f1592048c1d6827d1526186430b8abf18a22b32091c1ed03c228240f8897103d629b42d7815f15920e3c0a484890246201455f415f850a123c0a4412183da356c06c89c90156234c2c0857f0a86151455f8e0f089244f46f340d983da02ac6ad812102c228240af85810afe2b0c0cb8d5b0156057c090816103da160455f857f158607c44b880d91592123c14280d514120c4c29381a30366052c6d9874a832f07b40cb8abe834707c40f68971091e0a142fa85ef01b60bbc422867f0c0213bc1f48abc832f07c40f689710bea17e4013802b1a6e2af20afc1f103da02ac6ad812102c225c406c8ac90b5e035450485270dce057a06cc1f103da02ac6ad812102c225c42d780d514120c4c29386e703d607840dc80d91506065c2ee868f103e2abc38e887f038a2a4c13e81b5157e18540d18acd15321a441e880b5071618bc54d41c5837207b41e583c50c2e2b341ae8e17155506d60f881ed12e217d42fc827d00d6037421f802700560f7420b8abc834706e40f686190c2a2a643628acc832f02ac6ad812102c207b40f8897101aa282418986e703d612242418abf15821864549862d04fa02d41c78197024503666ad80ab02c206e40f881ed12e216bc06a8a090626149c37381eb03c2068c2448483157e2b0430a8acd036a1a4406c41b582c207b40f8897103c228242d781b90346122455f8615159a186454c80290502048c36281b510f604ac0a541b983da160c2c08acd0c2a2afa0d1c029050205260a485dd155e036a091c1f103da25c40f085d909122afc30c861515322b341df88810d8904860f581f1130a356c0f681231a6609f413c8b15163a186459984890c5e0482091c0ab03d607b4536858503e2261406a8d5b14120c4c37381e1024602d40cb81210912123c2418b3316762cd430c86150c622c545668b1d06be1b141c68b788243356c05581eb03da02d40cb85ad14da161406a8a090a4e1b9c0f083c50bde207c43f817d02422b320cbc3c50bde1a3420e8b3e82df00ac246812998ee1772091c0ab03d607b4536858501aa356c50483130a4e1b9c09481eb03da29b40f889850bea07842fc8ce70bba2abc3a78c771b5a048a0afc1e10ec904a60f58d5b0156282406a85d70b562cd43168b3b03d607b453681f1130a0c4c29385f50bf236d442288470a4a31dc091cd551661035606a8d5b0156058c0b081eb1b5e2cf206ac0ab1ab603540f581ed1596059453d40d5815617d41e580d50bd902ae2fa83cb015617cc57e40ab8156048c0f68129075e07ac53b81ef13fa0f2c1de852702be068c0a5415f8156048c5348aff03da07c44bd827d152e356c563828515f61864570858d075a1d1c0fa815f0d8905260d981bb185a052a094c1ed03e225ec14081c4824707ac0f680ab14ee07bc4fe81f112f62b1c6ad83cb079e052409481b30132026c5528ae70c7205bc1d5835506a62a5c556812315fa149c0cb814b004e00a48bc8a8c832f07b4055812903d629dc0f8897b01322a9404d8ae70c722b1c6ad80b5032e06ec1c08a730e8905be0f581ed1ab602ac0948a7703e225ec04c8aa501362b9c31c80b50dc606cc563838103de27f40f081b909ea149c189816e8373065c0f680ab03d629dc0f8897b025202645528d5b03760524563838103de27f40f08029151a06e457e86e706260f1c44186d70c6a02d2094c1ef03da02ac4fe81f112f604a401481c5951a06f601383cb079e08e20dcc1ef03da02ac4fe85f51976272432d8659155a2d8c576412989ea07b40f880ab12f604a40f58a7703de27f41e583bd0f4e068e087811105fe2ae20a4c12903da02ac6ad81eb03e225ec57f81490b1a16246388aed032e) (ReplayFast.packedGroup 6 0x15f45bc4c2d89f6340a60fc4c907ae003421fc0010ff610fa3c6c4c9085a10c421985410f193056219913c95630cb45584c0f8d92199a558c2e915613036865883c97fb14d42f9478d8f1a1b0a5fcc24d0485216687e885919a92f9e0a1811897ab0ba41eb800716b31c143bf87a116b12e5e2a089c8958f1d4c87e8ac69727001c006825f01aa01240474159864605621e3c6b90c450d261de85ef078a0d241e34b838e760cbc1524b798a6a139a1d5c4c90755261600580071309046e0d9811b22812b060d98ac122811ede37187b6875700341d54b59841e3054582469d8ae213ec21784330f25046e34e811a8f47131c3d1471989f61c645a6488d89922d62068d1550396034444647f59ada1f063fa87c10ff52d9e0a182b702152d8e1ff821d0346346c68b4b5985821a4a5a8d12116a12d56169820896a30b9c61c8c15041d2d261908cbe967f430c38687c1a18e1cec3e04b3d8d720adc333430ba18e0c2a59dc2e721bd2ce607980f71f452cde59b80f101ea3fda59bcfa301f23f1a59ac2c120312cce3cd869b10412cc626481a30f5e1f1a594cfb301f63f42593c2c107ae196a592c2e710312c8e1968b1d85ce33d20d3c369034d2c561ff835c8ecb115c3b247a9886a1ea257fc4cf03452bf6267911095f7050c0854aed81f23fd2266c3ff1a2d0ff61fe84cd07c92b9e2b88b6895c310cc5664a6994d20a9a56bc26b18452b362b8842e95973d4c07b8f7295930f5c89e4ac782da045c1534ac18dd605b2349c79307ce1f1c398873b0d251e8e27d82eb0f461db255fc7f910b52ae600687c50ff20e3e1f3838f09592ac613586f894132ac407d8a0895633ebc07a9040955b132c2564aa59f6603d48294a9b872a076a54ccfe701f2416a4d7c217135d263e54c80f3131d2a667d780f11fc52a5e7dc80f3207d2a4e7d380f11fb106f632e9157037a1ada546c1fb047e0a923d4c7a922212a0e267913c8baf133c2eb4a7d849e434a53dc5cd03b529de10b8cc494e7093c8c9417382e606a2423c7330f351e1e3a78880845308a43c3884691b7132c888443f8f8e10fc36144eb89d6443c46d4a6982da28ee39387a094571e8415246c585821b12509cbf9138128260798fba93fb15c421849c1857a07e236ccbf903f1029636c80a493471e8436249919fe60cb4822498f81ee3e8246dc21711b5261606f804c8117037c045497b80021fec3614971865a092246dc2e7041d222615b81f890c30504064804e90bf043c67b485782fe031a41ac21718412076160810a87e7102c1f94813800226443fd84ac8f9f1f3c6104805a26e30823eac54b0dfd1efe26586fe832f065c02847a99ac60f9a3d3c79500991e6626384c91f151bd637a81a2873f0e7c0ed479582a6055c29d80508eeb14ac273476b8116023c2d191888ecb117c1a74761992e19523afc08b1026024a2f6c3210bd91d260f681f101151d1e29584ee870f078c1c347298c221af238ec3d70f7d1c6688d84aa8e2b1dd41f344118822024a072c45701ca023a36bcc050ed911161c8834c887b111421e4681999a023a1aac68106a91b1e355836b08391b1619682a48d3310c44e78cde8d270a8c08a810a8d23177c2f084ee8d0317ac2f884ee8cff30345938113145519762e181d88cb71c0415246598632055a317c4bd0c5e130231ac28b01d9182e3058ef5057a3c62317c59309dd098613082590699182e15f82c31dd917763098f128baf42f4871869b03f20f9430386548bab152c1968bfe8ba7152c20f45838a96184c262457f81f60ac221fc541087d15f62c9859b085d15ee00087fb0ed5150e2a08b688a4f0f5c00045258e3220da290c56b19ba147e379843089eb085c1eb84f521ba08f44d744f5a196308a276c541033513ae15f8c58895f13b42f484ea819f184c067444f8a92183c262443f9a0a10ba21ec44f069d0f1e2bb80aa876b322432a43af885a10c4219854119e50eb62b58b68875713142ed838f8a8210cc21743878dc631d21c0c3db10390d761eb886086b707a43b2407b8c2201ea1aac05b10ad0c161a9830486573544216430b87ae439a177c3d716490596248816485570c5c6ca42818892175213ec011055509e61858cb8833f1b940cf4237891e36d211ac237079208d2129c05d1ac105f62c8817c81130dcc04441e18a6a19720e2c3a30fa906f61d18d808373128c65441b581f612f209ec327027902162cf808483470ffc1f241978646055a0b7c2d30405059624983f482bf137c0a4c4bd0253001c1fb412381e60ac2090c57d0bbe15ea06cc4cb0989035600b825f040902d622083f5092610b2055c1eb03da356c09180b5015603640b28163024203542d5863314e104863468c1e81ab356c06c832b03d607b46ad80d5015603640b181ef02ca27ac29381f112d61b9c094884702922c541aa827d024217642c1858114fa29bc30a863f14f1048644081eb03c207b42ee86c5024229f20a4c1ed03e207ac4b581e102921774244848f14de186453c414983d607b40af412981aa356c05580d902c607ac0f781ed02ca27ac18981f112d61b9c0f08149162a04a40afc5830b0229f430d8a6e8253356c0f681eb015603640b281e101aa1b9c0b181f112d607bc4f5831302922c54293812914fa185c3b28a7882930d5413e83be825303546ad80ab01b2)) (q (ReplayFast.packedGroup 6 0x9ac10640d384be034a286cdab1bed041658f8105135a027c4c3410583e207ac28640d3820a10cc22880d28c87150419480aa820b093421986130c86092419489b70155034e1ee824d01a6335c6c88da9020a0ffc7044c978346325c4104db3851e08e25e9c01f17a536be29b815498bb03ec1ca8c5c82af35a40ab4dad803632cc68482089b2b066c658852b0b8a14426c2c061018d32fe2f98cbf0a6a12f26c0c59d0d5d35b618f857e9ad314c429b84bc9ac700541fc4d61852a03ba0fec1fd0ccd356e295859d069d35561cd813b03b135461b8841c98e331c46a1c1db03ba34de011813a97330aa45cc4d33804204d237ec49108c2168430f45558d121bf42aa4d2380ba003a202c6050bee21143a184049a370dcc1314d17893a1182681c29104c531061e18270810302046204c1f8946307a67fc0f909791d66167875899ef167c2744cf586de352a61ec4dd097d25c618c8c3c888b0c542224245865a09144b84ce987b61c12671c64719c5338636489c90d6217042c98574899b221410e919b0999336e10e8da696cf084c5f6481b81f6206c8a082e10dbe2d9c1584ccd81f613043a38cb09967006c1034cb181f612fa58dc57d1635080e1678202991332f409c4c7f812a336c4cf4b019602409c81484cb1ec52c0663f8b011ed131fe26784c9207131c607b80f303b531761cd82b494f702f453d80c098a716940d64c518b3e4622620c5a3035930b61e19188983f0a640754bf98016000c16782b10eb31d6415947178e2e085463f803297ab002c25e800315c12e5e29c85a89673199c3308539064217ca593c6210c3a0dd42ce841c9647137c25e451f8a3e10ba58dc52b0d312b8657083f6883f10d420f46838d0614f409d813707360be2570c3f9047612fa566c3f707ea14ac6914acb96360f8a563c2b5040a0ca45fc40b98172063255cc0871a9d27f61eb857a8fef0f6c3fb435b8dd20d6a072c01101c901fe308807e90bf184462e47f980c62b323d1c06313f91cee194818c8e3309ac59d457ba1ba2c741208b3a83870d9c1a2411b87ae15ec08d90810386421427d82eb0f46420c1968719098633822eac6c90d5d15ee196854b0af6439c563914082372c8c1eb903509f60bac08d85d4838731c484290870662070a349c2e71881175642f80611e150e3e3fd87c7071d12ae26484c71f290eae34984ab15961a4c2558cb109561a4c40985d509921fe465c83ab05d2314439d9103102a184c1948ab9172e13123fcc7f90d2612ac565cb3919992ae67e580f11ff51fe63fc84c915721dfc006878d0d2612ac4098475196632c4546c2e91079204e7e680f11ff91fe634984ab0ba91f0682380f31f891a4e25586930f8213243fc881301e6160c7e2481389561a4c3e084c90ff2160c8234411800e003420847f989561a4c60f87c19ee603cc7a34693865a2a34409869309920eac00383d70f822cfc309902d164e263484187a10d921f143fc83e70d8610cc2a0861d0c4e1aba3e0ca8d10261a4c0039085111a152c3e086c290272a3440983d7019e404a546cc1f0d25204e34982bd09920f5c40947018e022632444c6131f2d1a7635c869c8d271a4c7b2479b8ff61f1c263838e8d273e343498bd51eb51a4e1968f8d07ae1a4c7c28613222e3d9234ec24d0c451a4e7b28f8d075626343d0879b157242f426184c71f161b247c48667042e2222255c4ab07ae1a4c34e8acb18a63fd407b90468d3b1a4c63c869d10b12236309908490b3184c816469d90b21a7426483d7185a322480d48598d3a31e415e8d9d0f271dcc3d08a8c8d3b31e434986131f091a4e25583d70d262b2c264869d01ee30b47fe469d89562b2c1d5800d1fca1a7482746938756043c00684a707ba0a745708859099203f42b8842f086622343498793056e13ec5bc909690b33d6c7c682eb10b23d92570cae11eca13d47c44ae1853a0eac087800d094e132415e80fd15c21a4a673d05717ca3b3a670c6c9180912ae25583d71eca13246169034980b199c33082b70cea0a8c602867290bf40d419684fb05d6070c08d85410a963c2c6db902c895712ac26384c9098605741d58f891f1613d47ad885f0d921d6a66fc77f11091f565f284510d92197e314861c8a871b2431144ab87ae00043fd8ac9086600343ea84ab095a13ec2a0842f21090eae2a1897b07563ffc0788fce875725ec32f83ab20a1197e4bd865f203a322481b465f92f63e3c32f9036999b3f940788fb09977132422743e1840e0824109824d07c2083265ccfc501e23fd2659cefd01e23c0a658cfad01e23f7a32fc2e707ae0af440c45d59ea603c47a3454392f60eac8288f8f0992150c80e800707ae2cfc60f8c748a870cb415e85d50cbe2ffc84385431dc932a615b810c99130b9c42c4c7788ea1e3259ed0fd0e560a9459e86a283870bac0e143ab87563e3c4bdc61118f10eae63b80f707ae3ffc1d58ff50a9225ea1d5c0f718ee3ffc30883aa98ef132460f8c71098a31d63088613210d10fe26483d7087d31c62a6854b210d3166364861c98a70004628c4c907ae1fec3e3870d0d86106c1f3441196d2114412f84110189313e14a80ec989b0b3c0624b798d922de25fec6631a5e2ff2625c4c32221312626788209883031406a82b70426443242cc3d7000e21648a04b2387ae2c8a5bcc6670cc6) (ReplayFast.packedGroup 6 0xf1e4b783c710e7274c55043c7882e0f1c119c87103e207b454f823319e235cc6c1809107ae184487c423383e207b44398cfd1bce017404882330c220934538824490e7380c4c981f103da0c2c12680911b3a1e845a68d0a90e307c40f68dbb1b9e33ec6b78091049a0c2a1e3c3c5077a0d1c0558541078e36ec6e78d6f07ae0ccc6e643c793262a7c1e38d7307ae2c746b543c7953e02ac2a08a491bce18445368871078e1a8a438c87110e61c9c384816b049201b4498870494db093403f87911a761c9c8954a4981560f5c524824d06162b12524c3d7153e02ac2a086230d722b1430886a31b3a21c24b7c00d078a0ef41a380ab096a03e41d4800b0a8204140f881eb14da25bc67d8cf11a1a0cb43088b3d19ae1e3c6728b41049525be0068dc7085a29b41e283bd068e02ac25b80f9132607ac0f681ef12de34e46e78d6f03220ccc524496f815612d407c8541153e2b143088b3d0f1e0924126896e958b2a7c2a08d83172a354a54fc32d065e360a4dfc1f103da26fc0348ac294db0f5c6ea4a4993e629b40898ac494332cf48804a118da601ba4d4c0f91351275e0c8889093a707ac0f680631bca06124d4c1eb03da26a24dcc4490f6503fe0f681ef18222b7c07f8a48936701846b249a98ada018c0c24993820a35721e8c0f7232906561848aa0832706540c983d08aa708540fc4271a1960832118c3ab1b8902360f881ed002202320fecd75033b34fc0c88d00820b2a8408283cb079e376c0ce80f30aa600240018021085e08e411881c916fe17d42fc841507960f3c11c843303d607b40c283bd04e237644c989a903fa367c10e8cd083fb07f410249a99bbe35245418e1c846317d42a985f90042376c0ce8009020a0ef40f581ed01e6061420a83cb079e08e41388b7f1bb2334c4c982311a1e36c24c9c1eb03da2c2c5428ba11326058468a499383e207ac5b98b0b0132265a4b7c6290c411a5e5b98993005628622a9c105015606740f581ef01e604d41708ddb0652347c6d18dcb107a17f4865442996f62eb404f8b10846308546c9419d820a02ac0f581ed078a0ef41a28c9d1b5504160f881eb154208c455089b901e60f141de8105094e15b42b5834b056a0b840ce8d1f1c060ccc2a941059b4604146f984291a3d154e70186111b9510a60f781eb09e204e4170883d034333a43bf41058bea179c08285091b8504161e783bd137209c455080f30bea179c0f881eb03da17e40f781a108520174184808d001e010c06984230266367c68e8cd1081e28441358105005626ca214c3cf077a09c42a0855308521fdc6924429954226e407985f50bce07ac0f7842912de00242168cad03fa3752214c1ef0bea179c0f589b901e606845508429001e010c0998dea8aa707bc2fa85e703d626e407981a1079e0ef41388aa103e207b454f8d1919f2154c2118429001e010c0998ccb019625e44d4806d13a5154e07981f103d6154c213800f008604cc6658bd101961a5c4eb4a9f83de17d42f381eb137203cc0d08def12df142409b455383e207ac0f6896f0aa62d3c5e68067153d2d3e04c809d169d37be1e783bd04e204cc6f78d1e97a307c40f68aa31366019c5e84def83e207b41358aa313662f440338d009b97368c6e591529bd707c46d18d0119a609ac06589b29bcb15b42b883488e9307ac0f683c5077a016c0c183470ae22a82069c1f103da1d24069808c937326e46de4dcd9a722e56895875321cd26e64dc80211b992c661e283bd0ad602ac1a28c9d163126e614e83cb077a0be44dc83fb172a368c6f28cd303d607bc09c8def096234fc6f582a3057a36343428dd89bdf07bc0558329054e37ae3ce87a1216e083c01788b50e0926e66d18de519a62a846f585f5079617e41e78415047226e26f5cb951b9a368c6f280f5094e04cc6898e030982067419882a70f3a42dc4428df69b9b2e5407a829d1b9937961748dfe9bc30ba440a4ddb83e207ac118c02300c208c264ec3c5077a32726c5c44907e933ae10a90d6972b17d42f381eb03de068414e83cb077a0be2538cd3b057a362a37fc3db0dfd0d261a481eb03da0f141de8ceb068e269e03181828693179c1a449a584d62e524b7c1f103d6269c538896f00da260c04f89a492df07c40f581ed12de027c4b54a7183d607b4035809b00d2299a4d3c9a700d229c24d3c1f103da269c0368974984f07ac0f78b47145e282c08b8a40968f2d1c613811316552d1e08a8111168d37662868dd49ba3184c1234dcd879607ac1de81ef05f204d26e5d0b91079371e20b8b1919d536d62a087f69b5703c40c24aa19bd634d40674a7183d607b4550809914e1105e2f383c50bde0ef420b4ceb8bce0f142f783bd068e15cc0554b1983d607b41e283bd01f22c646754417869615e405543a983e207b400683a8814f17d42fc84170a1a029a6d4cd9d0ee536461358c1c9b0f0f6c1ec8e069a6b0f646f54a8387ae2a0a687c225043a361a676c6330d5d0c2e185807e99af33ec6768cf1065a2b0243cc02f12c907f621981fd06b904160f881eb020907f628683dd01a60f141e7861b04c60f5c2198cd710f207c40f78d0f03fa0152687c5f50bf2103266bc0d308660f3c1e2826319ae0f5c89e84cf1bf5335e00983d7079607c41e283cf077a07bc69a835d0e0a0fec3bf804f00aa007c1098d0f136f))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4a0eecd5503b91a662ae842e8cff1e44393816a81bb00b406e46438c3a0a4c1314285850a036a2fdc83f03661dea0b4c19102d1023629b808c8bf3008c0e681368beb170c2e4819a80f70ccc03d45a58b4a0ddc8c445ef89be148629084bc8bcf003400580c08ae708746b3405780ae1d622a5c05717f1148602b8ae08a3f015c566450d80ae356a272c057163512d602b8698888b015c5ea443d80ae147a210c0570889107602b8dac882f015c3b243cf80ae14821e5c0570879098602b8260878b015c5c5425580ae095212dc05704b50ef602b8d8e8477015c11d434f80ae1bca1a6c0571a110cae02b832a806f015c01b434980ae21aa185c057102105c602b81708613015c3ab423380ae17ea118c057069d089e02b834c83fb001421641f1909230dc41f41ef80c236da0f6c08317d107ae12b8297040906760308280832b004411340d38a96306a046c31902b5015e069805700c62a8202bc0d303d607b402b8541030a03dc07c81870652264c0468d870e0a1e840ce408d84622a840ca80d300c61fe4046419d9b7a2d346ff41958a82015a046c0d303d607b41e283bd011a061a02bc19d01a6015c0f881eb03da000487387fb218e07bc0ca8dbd01ee2a8418480631a02060c21083291c06184425682490986093c4dc8d8c832b0674000819483df034c0ae830b15410676069815d07b60c2c69a41958ff60674278819503de37cc1a4899283df33fc06941959a7e07bc69a91410dbe065402b84c3103a12b46fd84df1be507be0ce899301a605741a4830a832b015c0f881ed032a06744c9811301a6057402b83c5079e3404550830b07b600043fd81ef04c6112442687b283df015c2248232833b034c0ae8aa10fee0c2a069c19d01a6105a082ca6b156d034e02b81ed03e20c2406985f5020a179c288899303d607b40f781fd1152232c08988d881a7015c0f681f10612439c86383cb01a601840ce85f5020a179c28880570bde11245bf88670aed0f2e0ce8e031aea015c1e285ef083a1124311824d00fd0f1e2248cad000a0fd20cecd751bfe17d408285e70a222a840ce83c700c2264c6f984fb1be6015c3fb854116fd0f1e68980fb1631067602b81ed03e22a84184899303d6347c0d983c7033a232a1e3caa100ae07b40f8830901a50ea6689856b001a10c21aec2b70f3d034e6ba81fd01a6347a118c44900ad059e004804e81ff001c25a83f880af2a8407f815d1baa0f5c02b8433227a34fc264830a81ff03fc550805708a235d46ea843302ce334c58a8df682cf37541eb85f503e217e40f78013081a013c00f8d1f033a034a07fcd8d1baa2a8402b8451086607c40f780ff0426368c1ae821519de334a07fcdd51a0236a466240ab87ae3052046cbeb0309015e4c980ff011a2a843fc8d73075234740558cfd00ba33742168ddd08c60f6c11880568157264c04680ff15421fe46b983a91a3a06cc0b3854101560ca41e38d3b1bba06441ed80d682cf264c04680ff15421fe46b983a91a3a06cc0f5816707b623dc2b58ddc82cf02341d48d1d01fe2a843fc81671ae50ea64d98aa082cf034c0c88d3a81a7264c8a086eb02cd02361eb80ff13260f141de8aa10ff2023406983a9078e0f2c1a280ab0a8205a40c889931a72046c6a243cb9542034c0468993075206cc11983c7079e0f140328263132604142fa83cb03e217e41de81ef1b72103417f8c270a1a01540099165009e002c15843c781fe041458c856b1b2a10aa1d4c0ff15421fe46ba40d39542034c0308d1e81a703fc5508cdd01a626cc69240d39326034c1a4c4fb1bfd034e5508db5085d02360468d00814f00a4050408d95420174069808d014d08ce1a4823282cf06cc0b3864302d10d260f881eb03da0d24537806713110d260f881eb03da01b4035896a868f13ec3fb423383e207ac0f68b1714ce01a44c1423184d6367a07fcdd5154203fc11983d704624322119c23304d6368a185cdf3135235d2119c9b31a3d08c63088e02820710d432040ff820603fa0b4c1b302d1040e1948103020a0ef463f41038156179c0f581ed0bde15dc2b980f7134d03fe2fa83cb078a17bc1de8347069203fc16c84ef046208cc18581ed03de2a7c1d48d7d1a9a064456189f302062aaa1d4ca9f075225bc69643a983da25ec6a98191099e2b0a185c1ed1bc635cc69d82c1153e06445554233846208cc20b4231846221ca07fcdbb0692372411883c5077a0d1c05585f5079617bc16c84ef1a72133c07f830b13a61d246e0843519f50c2e1a485f50bde13bc1e283cb05b234e46dd8dc9099e03fc6e783bd068e35bc4388333137d08c61a483c5077a0d1c05583cb000e0ea411880f9096e12d416c83c7061637246e78cfb1ade34e42678333137e311a185c99303d607bc54f84e50cfe35346968d53057e0c2c3de8d3089cb02ac2a0899303d607bc54f867f05820af46be8e251a0e365c89586110e4e26f21e3c3c5079608c416c83bd068e02ac25b80f9132607ac0f78dbb1bc634ec54f82c10cfd08c61e283bd068e17d41e585ef09ca08c416c8a191bc6379c6ee8d3b065e132c1e34a198756385470d8d45065e25be26783c78582302a1a4c3c5077a0d1c1e38349046217bc2fa84e7015615044b78de71bba0cbc30883db143125be055854107ae0eac70d832f0c222862118c2311b75) (q (ReplayFast.packedGroup 6 0x129c37943619cc23eac7eb8a131f81037636480dd179a1ac206ecc0f06ca1b24330861f0642037419f8b5e860f145429c83b2854316542df916681bb150c60786c90cc2187c5b285951a221ab41b2832901ba13c419082b70d1a0b5418385150a7a14e46ac86470c52089c210830b072a04e41b0821307663eb436a820f0efa43f41508fb08dab3f341748fb08a0319bc28084f881a31b543a2897b140627bc33780d08dab16d44418c170daa072c04f8aa887670ecc08b8115141a282c4f5838714290ece4f883b30b6a044c50b8a2f146228d437184cd88fe260a1d9cb2d16562cbc1c3c5b108fe1b944c1436189e208140038013097a3f1c8329049205e422474984cd0de50c1e36483b281bb1b243308c0f064217cc364861f181e03741b286270d61037660786c90cc2187c5b286c90cc214bc29c853d0a2a150c2ca861f181e0c84324868d179a1ac468880dd044e18a4210884d072a0d846478c9117ae2fdc6318a5115d632046178b5706c609d42c8830686c3283c3fe85b715ee2be456a89fb152a2a8c5728ab714ea0d8413a830788fe0c1c1c345b783ca04045208a5d14b6293437186bf0b6e21fa06ec273052e0a3414c858f141e03746378bd914b62eec4f08af7061e00bc033835f02021c4206ec6e50d7e21ec43e88810e0e1c3c26980dd13f62a545458aa303ce0d8418783bf071a2be206ec101148228944b38a2100ce123406e458f991e163c6488bd717622fdc5288aeb0dca0d84187838d137d2d9619085d513920e5c1b28b5f8c8e089a507c58b0b122bda3fec2f109a516ee5fb8a0f191e2d5c6488bb114a22f5c13b83610b760c3c4ef42f18ffa0bc4441887f0d7e2d7c5b28ca4979b1b245d0c6270c3d2e760178a291d16085c73d42cd8b7a14442f4857885930b241668226972715bc5e087ad06862c1a5c7c5c318e11a762b5842a8cff11248c08d8a80ff01fc199867e88af115c34e8c8723252b3e18f8ace935701741844411994611745c9425380ba005c06a84111356094a5c5c01f00b2037c53d4b87983207e2266c2e709992df600b82d496f71b2430f439f817e0e7c0604b71801a00142f74a37842a08947b54a17946e045c50b4b4f969e3d347df84c91fa92d3e5a78f49099e3eea3a4c74917392d3e26584c71e890f7e2c383de89f319bc27c4af388a203aa578c48d0d11295e23f84649467295c528866f14652ad655a8aeb0cde2bca571cf831f363dec7a7811b1ead2b7e215842d00c615da507c1e303ce283a0b3c00502cd163e0f481e512ed0f7e24283de8b1b16342c785890b162b8a2c7c58d15be164463e458d8b0e16342c78af087bf0f7c21d4b4184de031a599ca291ce60ffc80b4a299ce2403c10e90028eb339343ac8e42943b38b471982171c5d277e3718a28871316c42d98bae864f14f419385f2870b2dc41c4838516f926ee0bc85e71a8521e64c588791389262e0168029147d25964ef898b12ca26ec1c6811101a126565c78a1d0056265258ecf751ef2131c7b844f9871213e2280c8870a012ae61b78ab8900b0b0c4108217100a2142049c00d01aa031412f831d1942024a398c73110a1110622082308db3085c36c4b1b8a6a07845f182b096330f6c35e4b1789be12fa0cec19d00c20f142378cac962b01841e74b11984a208222bc4cb058632321b4c25f08ae150a0d5c46f0859054607a850502a204ea097c82b025e0da40d54b0d842632ca225c05d08952c2e011914c9613166c118485d856e048a39bc73710b91696048862323161692582c0fb00ad2bee5f2845104be094c23a83a70c411bc61dd8238824317c48b640bb8b860d4c2bb812100c202ec2ca842c86a7170c5e3430586a60a7c18286f1066910861b2842095c31a1c40384fe959b16fc24882309597171428f4ac58722082410383170699211e1608b3316091966151884715f5055e0ab85370cb235b21dbc3b718812aae0c6818506d2353a550c0630ada10f20b2cb6917ca16fc22880191b1605941fc853322fa08c254fc67717e529c61278dd094df0ba44424a6d80c610ba533c44913652926135821d21d6454a443c70b110d28667fa805d1d81208e4118ff8809b014c02684a10819077e0c281df03151dbe3b7860c8ec31d841f34a1387fe089456543e387c628161ff8e9293e715ac25f49d383361394658496b874625aa36ac5b30da904761b28391023926fe1df888102f921a62968d890a2203d42ac886893731b8c1a9869f145108a62fb802d0c0a08a2068c5bb013e03424d4c33f0d6e0e7415a49a7851603aa083c2c1054a211c083499389b6218a4c4c61d145a1882289c2e914250ece333866105a217ca01dc3f900760fc202bc05713d10ec65f083b107660536289814c903f0c94113464d86c619322dbc5b708fe207a4c1c1e50b22301c0be44078c0a101a4bdc111060e052a4b7c1e30906026c2dc812683bf0e540ef496b8b9e076a415c82b0f2d21ce2cd849904611b5633786d490e321c44398a21022e286a439c11102262e1a438cb0d140a0454584486b890e18fa142c48f050921361b28393044d0c266568b7f0612362a408c4d70461112e225832a888b137c22247bd892608c23bdce5f1caa085c72b47659eb208747af4759842e39123abd04b07fe40f23a4cfb71f920ffc72d46f39efa3e1c7a38f730236) (ReplayFast.packedGroup 6 0x1ce364861d01ba303c044875b0cc22d240da829d02ee0c8406880370be614542f085f10bd22ce4193843306da093415b86490d1a1ad41308451223e15c413191651a0609cc02a811f02d21afc0958b3300e6064450e802f005a0962039ccb500e609644fb89fb13f212342d88685140101ce01781fb143a01cc3b9412b815e27d44b98ad915a22b5456d8ad3153a2af40f3830f0dd2123c2d8858906fe316a057c12b0dca1934057835b12c104ae523810118d102be43d887d025602bc11b8a4518ca00a42854169851a05a44cb8ba5173e2e8c5cd8591050d05a60b482a1091a1b94326898310fa02bc11b8bb70b622eaa0b4c99d13320e1c4d0411f80aa08a408f819f132e208c0b4411f8d7e047c080825903ea208c2648c091fb9047e43c8e671cc6208c08f422980aa0a3411483350d821a0c1ac8ac2866b280419a8ada845321d443e87ab015e08a411b85f712e508a64ff8229066b208c5ce428d950e2a144b68a8915162a3c2d8847f03d214f2130c089036a0a7401b836d0d1a15d40ae91a7073a08cc130822708c2340c13982ff07ba0154087828d02d207a40cf8a87150a2a245458347151d067e150819f06c6193443a887d0f5602bc19a82370202288a19acb9116ea0dfc19a42a197662eec5d68bc30b160a1a0b4c96d12ba266c4d0810102d10a3635f828d03ce0a841ab86e906b625d44b9897f12ee25e41bdc5b10eb10d6e08089d913aa27744e285b109990d5e4be810113b50a86187802902961d143a587ab0f9a02bc11b8229091a100a114cc4317e208a456c428d84b207d60fa898b005a291c5208a45147a1624143c5b106b509664b3895912c625841c3896883eb096452c8a5f13fe294c5278a450dca16240be85b103ea135212cc48f0c7e20ec42287ab0e86101c51c8a2713ea08a61bf83570669070e60780dd06da1b2433083210cb616ec12f82d482ef18cc068c6c90cc2303c19085f30be217a459c8b490c3a037435885d504b2163c06884230542057c23040d1981e1b24330832101ba18745a485f30bd2178435885d5167209642c781770a820ca428a832708660adc324868d051a0dec1dd827304ae0a1c1478291038601540da82a9171e15d409c80c3223e109c2db83b304521c440688385071204040c08f010f1a3bea1c4c8791cba33cc72c4385870a2e143378bb4870b0e2408085170cde286a068cab50eca1d8c1c28a8712da2a0453289ed005603423b2cab30cde2b723b1c60514f22ba458181e30b721d6623f86848e233304379cfa5172a3afa114c6f3095227ec5458aa312f22adc57a8ad5061e08a2379c055176221e46318c8b0c0a397a2dbc515060e041443886f3141e16dc38846f38de628ca388c7f71eba3e641128e4a86f7303c364866106420dec358436185d63012146cc0f0d92198419080dd0c3a2d242f985e90bc21ac42ea8b3904b205dc1938433051a0d841bdc84d0c750d8615b83bb04ae0a3c14881c300aa06d41548b8f0aea04e488f836084b3175436486b1181e03741b68661064215c41a1830b0cb609642dd417782ee0fb2146c6c90d621754087817f0cc2303c19085f30bc217c42f48b3916920c9c30e843301ba0db438883bb04b2095c143828f05222e6402a8105051a15c41a1865b08c10a3606182b7038606d42ba911f051a0dea388c6c90d621754087817f0be2303c06e836d0cc20c84113830b08420cfc082865b0b1e098c2dd871104020ea40f680eb01fa2f4a388c6c90d62303c3308321109a17540bf80c301ba0db4113833f08420c2c2dd83a915c60a361468eb103223c1228bcbbd17962ebc5e28a910a2e1b9424089828de72d5c0888c2e8dc73c7c1d58f34851b0604080828c8d7f1d6451b87648d0b145c29e46838b121afa29ec6e50b1214f22ddc5e90be211822c7c36d04be098419f82d48a7b1a240fa86be89ab07a428c8af0806f0e8401b4229841608a224dc6c905260c2c11384198dba1ac21a3c6e50b121afc2d8847f180d0a662ca85bd0461037660786c90cc20c8406e85f2851b0a3414c8b5301322fd214cc09b013a2c82146c9d512ca26c20c0c76312c6256c04f895e820b04144f88117022a27aa0b4c58909aa304c35f40dd979a175460786c90d620d9406e84a70c3e1984190853d0a5e05a415681810c8e10841138395027203f20b4c6c90cc214bc29c853d0a2a17842a18bcd0baa16542a086b10652037425383db0c3e10cc60782b70c921a340b482a90eb60d0c19f8d431a220a842ba82c902721144224842704e60a5c146829900aa0d1c1d9878d1f422e5475d43b39e7e3d2c7a28a131c810d1e02a83b3020a163c50785b7068e0dee7278f831f3a284c7b041698d92198429785390a7a14542a18bcd0baa165460786b106ca037430f849b06420adc324868d02d2000c5be8ab90cb6118420c85710846043c0bf86470c56108411383b306f6041436a82d503fe12a42dd465b8d0a0b5220cc52f06520f6c341865b1f6105a629785390bc216542a083650652129c1ed861f06420adc34683f71a220b5410282130c520a5c210830b044e08e42ba83951afe2f4c20c845102d21b8c7cf8f43172a3ae2371c3db0cb505a629785390a7a145418386d502d244745ff8a6b0953283c2db416987b612a47f48ce702d23c6a254c4a90fe642dc5b690208dab))) (q (q (ReplayFast.packedGroup 6 0x14f428b847520ce197478e81b311e623bc47d88ed0b0e0f7c33b87df0e0e134228bc5e11af6162429e83d707b641942958cb1085e018428b458987ae0f6c83281eb1af514f61eb83db20ca14142118d9508ea145e1eb8feb07b641942828fb720d640f41758f1d03b206cc17e88e88a172da41eb843108560014004806100c610a4221844901c614b4298804f0352142c7698feb1e3a3df406589d68a170f5c742450189be00a226ac01b1589134e22c84db0ab2218a266c2310692141c26044a98c42096c1cc839d0c75128e31e862089370f64606448f8b36139a246c2b506ca0ac2240c72f1a550b562b082d488531134221823088332644199832f1fc5101e2648ac8880b085451443ed84d631b21f3c061089219fc5bf83f922fa067427443bd87ce1c543e182b7218e20244cf43b58b721192147c28f103d0ece03089b303de11d42ca807706f607542bb43b181f62c521d1c5f515350e8626383b50f710e5615b82e10afd0e4e10b89a487131ee455f876c8317001c00283430f5a1fe42b88ab9031503368a980cd10790e1e65880f9133e33d40c5438580c603e41e740118022348a1bfc24f10850df6298829886f7008c0634045808a34ca041c08313a10db62d8851915c10c5e18b831d0afd0d8e24e80e886b7199c31184c31a090c861dd832086b311444d9427184d609c21abc6770e590d1e00580070e3e1c94038886102110d162398230866b0f6c3df432788e208c2190c29514f50c3e30790dc819f0f6c06742f185d20bc2183c21721aa27020d0c1a118450c163e78aac85f30ba410b82f1a21620c216ac55704610afe15f8272855b198c333853517c50aa617082b08543146420141e583ca162c343428d8462139c22982878c8a1872141c2b3158a0ac2139c22503f1098607a843c84b33384014417782ee15fa08fc649023d024e00b8092847716cc28042378bbe21a2119c3d70de908a6299878483f716c452b41f587721bc20f5c0f915410546010815083d3137c43141e781e217e20e1c01b03d5067e2ca8acc830314cc439417d8b2e1b1a024c4a10092313a0bbc021004606d46bc8c8882d30fec651414d891618142fb86bb0801034636480d0825708ec24f8620824f14b4250823081c708c429880e2823f2c7426584cf2081038e07580e9052a0ef201bc037209a038c804411b88ea1e8a082c37d060903767d6903509f640ba057c4c3005100de01b82bd057e3e2a01bcb351eb500be1c983b7068900a60148629181e037401482930d921984190836d044e04142108395067e00dc01784a3064e46cc2c782d517d203ac100801f00a500de3648b38805f0374014861907e2303c1b686c90cc20c841498227020a0e5c2ea80d109361924346802f018617cc1938b49236617a428a887100aa04e401b87490b1e344414680af0d2e046c77e8ba9085202741bd899682372e6c4cc802b143d0416364841881a30e841c986b0805f0374014861907e2303c1b686c90cc20c8414982270936192434686dd0d621754194833f0be60c9c5a485e90a2a04e42c78d110b1a00bc43c8105060e034417884a90daa134a082c10502360f5c7db411b8a823eb410e86f2820b3d2c10e8f40805f084c36486610052303c06e836d06420a4c11386dd064e015424d85f30bd217545a486b10c320fc42c78d110272150419f83290d1a04140068cbf198e00bc7308e411cb2397405784c91569041606e8c0f06da1b24330832100520a4c11386dd0d620cfc24d85f30bd217545a48213064e015430c83f11a2204e42a083290d1a10b46bd8e5b005f084c330832700aa030c183802f1c7e0d8471c402f842601540c08ac1168e00bc4118e66805f00bc5a340d19a220412044c48d091e120c63040738d6a1704358403783c607a44c040298d92187460780dd06da198419086490d1a17cc1938b49167217c42f0851501a200dc0bb80730cb6070c22883a90f460fb4044802922ca05a2057ce531c560644720402987da084c02a8029015e079c017811b023e04ac09385b108fe14f40a689e2824f2ba40938c84829b079c2d8853d160630042c58101013a0ec2095caf5193e049e285878702f9047e4ed8aef192a322c641848d0dca047a08dc02f061e18142fb8ea31cd63a0c7458845023632640a540af84b2123405789f914a629545288a4b0dd2047e2d88982815f12340f480af14be29640958a4e815f00b4246840480530fb40148259147e291c5208a45147a07a40cf4089852207b40758227003e01841d180c68053079c1f6808900520e8c4b58d5f05f226ea014c02918ca27146318c5f18d22fbc5a286e90b2202ba014c58b020200a44e58c6b18e631845f88b4b0dca02be1c5811312dd00a63748029135a270c4c384810716027c4e381e70b62044c093402985060c3c0148b1f091e0532044c97315b22b4456a8adb033e2b4a039c177181e1b24330832101ba034401b85f30a2a178459c8b49064e18741b686490d1a06d43ad808900e60e5c35682a9055a0d0c2c782331a86340c02a81690d7e047c05789f512e62b645688ad515b62b4c0f3819f891e04ae2d88684823f04e408f802f025604143bd412b805e04040cf86050256322c73b87ed1ce9067e71981911cd504ae302821719262d6c0b08e64823f030c12c8181005a38dc71e82171c69) (ReplayFast.packedGroup 6 0xf647fa8f851db606a40c888ca80eb01d426d869d0f7a0fd2080c39f01de2e9c1dd8b1280eb111c2204067842e144a025c04b00ce01a4486404b91aa01ac466403382020f641eb83db0066419483f84490a1200ee2de85c5085500ce1eb80330076012c221811100ea3c72092c931113a01a4469411180c206aa03ac3d7006600ec02589cd1fd6110c03a833320da11b434e40758066012c2f185eb00ea11b42854075806600ec1eb804b0a8215ac83684430bfa01d43c7872b0d461ae4143407587ae17f48a99024809700cc01d810107ae0b545b4804b089a10a425a85c50b8e1724283875d001a01847db8feb1e3a06cc47b88fd00ea0444194869f0d6e41b2088c3d71fd606cc76988eb17be232c0c88f7c80eb0f5c65889f305ba1064475404b8066040416a842f085600342e28231097e167432f403b8202112401d82d5085617144c98230807711242f585e3007612c4272850b000a05c46c5403b87e20fe424981fc806704041ec83d720c600cc01d847b08a60464748897100ea0fc41fc87b302aa124c250804b000a000c00c9013024a420405f8edb044a3ca4065889480eb0f6474881411bd237b41eb9063098612c426f8daf197a32dc8418f85195604942bf8303064642148238cb3103a0b0480986df0e4a249448f88ff11ce249c4918771109e0b9410f85af0cf216048c98c290cad00ee01983d707b2418c08084f1007612cc26d84df046242142838157024e411a01dc3d907ae418c080803b00660f5c1ec9063020213c422c837d046232c48428507208e01d409e831f0cca049a019c3d91f0a044401983d707b2418c0a384450a02137c0b18453023207a474884b702863f140958caf038a04d2095c3d907ae418c22983f121021ecc809849f0bd605c431d812b04ca093460e902c82c70f641eb906309be04040b3414782220f5c1ec90630202420c0a3816302cf08c422c803a82c70f5c1ec906308a604641f887b31d220fec8099081044a0b0c139814da10a19dc3b7414787b2044401983d720c6040426d84b1046211ec22981191d22051c84283d9210637a46f6810107ae420433b85a912a6251c2c0843b0fc61bec42286890b5a16ac4ab894d0c7218b448e81c712a9046622984092285044601983d707b2418c08084f10bc616f484285071f8a046425984df21063e140a18e91024e411c08883d707b2418c00a8f850986420458d86770eda24ac429869b0caa0adc16182b3158a404a093c3d91f0a420c7e282eb010a420208cc3d707b2418c658904705d63e1484080852106140425f836101f200ec1ec9087208e3fd41988f8507ae418c22e8edb101e0b7407fc19111a5021636b881480670f647c283d707b2418c08084f101fe19d4019845908a608c484285071f8a0214088c2ed2059021608c87370ce500ce07f867507ae0f64831808507e20fe43d983fb002a404c7489081044a18342928032810b22ec07f867507b237a46f683d720c6040426d8111117a05c42e2819907ea328c11880851151044623e83d907ae0f6c27884c30966136c25888c10b0216ac21d87db0df61f94377868908ce154404b815d022204244548735035205a4294411182ba05840b188ab1ae222da07fc3d91bd237b41eb9063118a03fc841811109b612c446081271176059c0cc814d117906661eb83d920c604040b885c5194608c476d849700d2223a0b3c8bb0962230426d81011152053445e81710b8a0fd46518231010b021440784950c4905362c083d907ae16ac23e843b0df61a2433c9084824f231407f81110962230426183d921060f5c8318de91bda13c41f7845307d2147c56588b90b4e171c8428507117a148c46486771f8a11fc335840102321f3439e868f0e661614084411187b2420c1eb9063117e192c32788c7116604442d0845d1aa23b6c4078bc1115206447fa411186e20fe43d9800705b60b7c658831502fa0ad207fc3d707b2418c222850109be1984367811107e2218c07f88bb0b7a15e43e581271db6203c4478069115104461eb83d920c6040422e84531db6203c14c88a9162e0644576410187b20f5c1ed85f10a2a14b4297852b0a6204041fb8ca307e200542248edb1d223e1483f85051f8a42140a188b90222198430a861b101e230c45788a9029a019c4568d61111d044646283d9210619dc84041018a6214ac297852d0a2a17842f483d907ae0f6c2788d7b20ca14147db906b0b123fac1ef850b0a8215ac0b3809700c210b483385170a7a06dc0808945127e24f433b846b20d21f9c3f286610ffe20ec30a861b09a2250c48585d904fd04061eb8feb036e10cc6bd8be51da6375c1ec81010cee23144a8894d022211ac23f86730fd21f9442d870303ca1c7c201802b00e104061eb8d7b17ca3b4c7f58dd71ba60f6483486610c2a1b4464d81010c02122c4a8894d11be11a43f281e482030f5c46e894b129e230c0cc810108fe45ba29ec3d711f623b433b860120d223e430a86608a2f0f5c7f58fb707b641940d881db18ba409481e841905da29a20b3c5e11af617a41ef850b0b120f5c1ed90650a0a19747f58fb71e3a06cc29688ed0a5e23ec5f2906b0a6214ac83386770c02181c83488f911c619843328647183e1854503816708590f7e1eb85891fd60f6c832906b0a0a3edc6bd852b0a5e14b428a85e107b2)) (q (ReplayFast.packedGroup 6 0x146c0b14089803e2f940dc40878182030c0118c5d03b5020e1eb813c810311241eb8f1d010e00b4019819903d21d746bc819b0ac206d40c080fb07b602244a488f1127a16d40f1838b01321464451849d01060b544878d690a6a09d445e894d02261b9c18984ff101a0efc1a8835f0102235a044c087005a00cc0cc81e90eba35e40cd8561036a060404b809f093a23d447682d50a6a23ec04488f917ca307a044c47f0a320f641eb860103f60a642004087805a00cc0cc81e90eba35e40cd8561036a060407d802b08920f5c1ed89171232239448985b50a3211fc043809b1132127416a8d690a6a22c448e8113062613fc406880b0e9e1f340a58401004e18041d3891a810f0f5c78e402d8056066401981e907521d7422483d7010e00b420c82dd0111025e04f809d112502261eb88eb122224cc04f8f1c805b021c0cc803303d20ea43ae844907ae00b416e841901ea043c6af808912520e6c6bb408987b624ec49989350cde16c427c88870a0500b60438033033207a43ae802b075211241eb81d903ae455c01685e3077610644888933013a2bcc44e40878056066401981e907521d74224809700c2021c06080c3004600b2043c0610056066401981e907521d7422483d7093a021c1bd80c70006007c7f5906d1d0a40f47db81ed204a0cc417382a70f3a42dc1078213042a08148064087812e00ac0cc803303d20ea43ae8449005a043c0ea81690a2a0b741ec83d707b6106449989350b6213fc405872308d500b61ec83d712d60b7420c8911127624cc49a838d0b6211ac3aa888b22aa13e4334892912720e6c18d82fa8057066401981e907521d7422483d701123fac836802b00c200b424e8ba7015a02a403e80b3207a0cc404381bb126a23ac08b800f01ea3eda016c02b08920f5c0cc803303d20ea4836875d1fd600b405b811d05c209941eb885f0f1642dc1089024823b03ec04a848d22b102de1eb906d1fd640f419881bb05c240941738fb701ea34da016c02d0056025c2248199006607a41d483d720da1d747f5808907b2023481e8087066224cc49a85b10906119c3f4870b037640941ed82e905ce140a046c0fb036a32f404682b0810f0ea43ae82dc805b11240cc803303d20ea41eb906d0eba3fac04382dd089207a401981990eba0f5c7f583a920da021c01680fb033635a42b08428810f0ccc44e402d83321124015806100662294447802d03d20ea43ae8087021e0e8c16e408780560664224806100662294447802d016e147445185b103d20ea43ae83d707b63edc27f80f502762034007811d0e9e226c13c88910b46021c5ee402d87ae02fc449802302263eda015c449033200cc0f483a907ae41b43ae8feb0112099478e823b00561264336840f036a12e429d903d06a60cc40e38139111e00b437c9024827300cc0cc8089047611241eb8f1d03d21d74015866d09720d4c0e38feb075241b40da903d06621264207853b04e606ec016c3d705c2045409c8fb68057022411d844907ae3a140cc803303d20ea4836875d1fd6375c6e983db035617842b0819b038a0b744998937126a24bc44e84830a8a00b4015836d120222dc08781588357022411d844907ae3c747428033033207a43ae8bc7038e087c1e58ed30356032c28c889e843f06640f4875d178e022411d821e84e722ac04d88bc8477127431a421f833214545f281ab8066066422483d71e3a071c0448e8503d21d747f583d907b63b4c065889f1146224c2d881b309fe202c39181fa8113022424c8199006607a410f85e90a6612e45f281aa843f066401981e905aa10c40fec00d098102260138033033207a43ae83d907ae110c0fe81690a2a02244a4894108fe100c3e487e508d20ed404b8bc711e902263158088837709942fe82f682d30b540b44089804e00cc0cc83d70892110c0fe81e9075241b43ae8feb037602220fec5e103f906ee1eb826507b607bc2a082d5204a145442f807b0f1642dc108906b05da08ea044c033033207a43ae802708920f5c7f5808908862f944d3408987b20f5c1398089037616c423287e90fde1c0c557821f12860a1404b8bc704fd09ce1ec83d7113e228c23f827303f50a6638187e884ff0f641eb8089037616c404d846511da09ce3f48703054106ee1eb83db129224f44a588a30a32100c3e487d1100e2abc1428097178e23c40dd81b309fd087e23f82a083fb11240cc803303d20ea41eb906d0eba3fac6eb8dd308520b542d3819b038a0b744978933126e24d428c847f0806151443641ab8892066401981e907521d7424c856105aa060429c83d7036a06ac81e41e988920f5c1ed906483cb135c16a41c7914a252404d88f4838b0714196833320a107167f2832f1ffd06de26f84b8833311c4212842300660f5c1ed844920ca11442268429033210f20d5c3d71efa41ac8368ed31fd606a40c8833102c6355c469419987ae3b4c1ed9065033640f407c8f7d03523fac0c888d909720f5c1ed90651efa03e47f5819101ea3edc21984c3030214dc26c88a920d2050c08a88151d0a0d1c3d041698462166c25c4167825212ea0b1c8d911c219a446f413d827a419a095c7730e3e04aa0abcd9b1fd5055626d845a828f0bf445a413d827a25544a28605120d04f609e89030c02241209ec6070c06250a095d0d11f0d049e20482308223) (ReplayFast.packedGroup 6 0xb5435184950d721872059c3d71efa3fac76981a901fd02a61eb906d005a3fac42f878f066600cc2fe81b5207a02a425c8541167902a61eb906d005a217c3c790fd036a40f483486c51ef9025e0158c310066026443380b305ba071404b87b305b600dc4904097813200ac61880330166025c0e282dd10ce0f6426d84d7164e02a40f2823116fe2da421589370b9a06a405888eb024a234c0b08a188167219c0da819b03ca02b659380a9892a127c1e34097805a0b740e28910810f137c433817107e1020e237834480e314cc20a404b80962284448806d112d00b61ec83d7005a418c016802b07ae26cc78e826b204900b601580710106021c0168096810f00ac04380970132135c59380810c8a001420a83f4813f00644d5409d8bbe17842744087805626cc1ed84df010d026e2ab8992813300ac0198cdd001a344a041c0710056025c041809908120b542158993064d02660159142812f00ac4d983db010d023626d82d5046210bc01d81fc810f40bc1358f2a8107135c1f94081885a10bc23682d480e300ac1ec83db20fe01c400a88772102021c26184d709b6020c8098bc907f6102411885a7011a084c6598d2103c20adc13b83d91f0a420c6f68de907b641fc0159085205a19dc410821b0416251c425884f12561a9442a8725062a18243b686710216043416c848709e20e3428e819301023fd2046c02b17920fec1ec83db20fe005443b90832102421481686770c1a20dc41987810dda2dbc1078b6d1042411c170885d1f89020e1ec83db20fe021c7c284c30056005443b908321020b0c04183d9042e40b2043c02b1ac501c61ec802b1d2201c45e4901321020fc411283d907b641fc26184df1f0a420c161808398421dc43768821210901c601983d91d2201c420a83db20fe00ac43383d92106127c24984a108f642040159085172e19dc4a38955114e253413d809d08d21f9441d886a80e30f641ed907f0056135c3d9901300e20fec2968867036a42048419047044a053415f407187b20f6c83f84d700560fc2023c02b005b00cc432402b80560f641ed907f006600b407c84c1006600b407c84bd005a1594041845300e100b601583d90066020c046802d1f0a021c0239083036e165418685790b860262023c02b07b200cc041804707d206d48238ff5010e421c19882c1054a1e8439380970a8212e204bc08300560f64895809a810f020c02383e9011a00cc01583d9005a3ca403e84b90ac612f4090840b0a7603d47488fc503b2050c0434047811a00cc1ec802b1fea00b4794808302be420c7c280970336411c0b384c3013e01c484384c101ea3f140d980470b9e455c35b404787b23f148418f85208e0b047fa88f511ce2d7456788ab008e0cb421088ea813f0b04041802b07b20cc415287a10e4a444404dc45d1db5025e0418033011a00ac04b85c3005a0c342ca80830133117401583d91f0a3fd40168f291db606a4088819111ae026c04f8891134e233a04bc59500e204a48c1408d87b200ac04184551db6127424885e30bd63fd40168f291f0a06a40c888d71122026c04e8111178e233a043c02d117a22ac139809f111e08ec4584047822a044c474402d87b20f5c0159063005a1244019804708ee01c40da8087097a00ac1ec9047005a1244023847700e203d40948f851f8a102c29d8e91210a050c1758146810f00b4248847708b208c2038c59b1021011e015803d87b20f6c83f402d80560f641ed907f005600b40418071008e11741ec904709be420c7c282c109863b6c1ec8fc5208e4214175865905463a443d0803d0e4a44447fa40478066020c023814880fb0d2425c404787b200ac041803300fa420c59180f91fea06dc2ca8f85088a2dc41f5849900e23f1422e80291db606a404385790322170c46c88cb017e044c02388a880fb00ac1ec808307d61264016904700e200cc03e845d08b2021c205919707b23fd476d864921023e140d48191058223442f688df0cee4212043c4150bc2465c25e800d020101f600584bc80e301f42f1807080fb020c01980f5010e114c03e4089804606ba043c5950b3612ea03ec0f50462135c25e4071805a020c01983d9005603d45919083208e008c2fe85df0bc207542668137027e421c0a082e100e20dec1328c5480e30f64823805f00b23fd476d81c51f0a0644083402d80560f641eb9063005a114c07d8b4300660202016c07100fa02cc86d801f00660234016407188a6016403880fb168600ac1ec85fd0066066c0da854109ae08c41a48ff51db63e142fa908703220ccc061816b04ca1bac3c7824a80e300ac21983d901921274041808700be0164019819b036a150426b83491fea3b6c7c2908703220ccc0b5875100e1021e24e80fb1686020c03e80b321b6007c019808d010200b2041c02b1af502060cd81b50aca204203ec3ef006606d201ec015186900b61ec802b1d223f147fa8d7b01f62d0c7c2845d02863b6c0d48191115100ae019819903d21d74015802d033606d421385610102021c24e82d50a6a00cc0cc81e9005a066c2b081b503020204224875d0056109c043849d01f60224041803d17a62f946b0403d852a127403e803d01dd02260cc81e900661d74015802d0336109c2b08081010e11241eb8feb01f62d0c1d48f7d0112031c0078c5d00fa3b4c0d4819120d6)))) (q (q (ReplayFast.packedGroup 6 0x1b34364826307920b7c15980b500e1038e07182939d5e00dc76f40e381c63c74025906681c733a400087730f360e3c53b80e2850b09ac09c879102fa1de4121419d80c2129c7698b7f07ce3adc2a080151c6208541828ee1033a00a2114c4c300521e62095c0150611038e0579090816f0d6404f80b71e3a078c10b9066816f00bc05b83ab16d211445f2865f0c521aac31082b3049a0adc0c040b786b201c43ea80b580fa3cb479882f91e5d01f667487a1006e26348494071a09600dc7884053849e0662027d05b1d96012c78a402f805e013c76e80532112012c4d98f2a80a700bc0278edd086604ac844404f805e017484484510d3210b4027823500a6419433e9135003202d40384053a112085c1ee8a05062211d431b8f2b04d62dca027c15d199e3cac01bc21703c500be05b80370ad600bc0068431007718cc2ea402f8ad6057458a8d1313e614ac035802f085100de1d6856b007600345bf803b001a337401b856b139e10c407a800b000e0a140f7847100a601f425c85e90a5a14c4071804f02fa04f450e81e08077344c4f9852b00d6112401d406b8ad61a7404b86331b0100ee68989f316861d1a017c03b08e21b6c35b86af0c2a00bc31d40538866130c2be822900d614dc1778213042e08540298e94850b419c81e906909d63eda03ec06b0a2201f205bc56b033632c429580fb050a02dc04b842905231b6c2ea4285850a0a2e2b5819b196214ac277856b196203ec5a1859d19da1a72142c56b033632c429589d3000a112401d807480230084008412b94ee093c095427f85e60ac211dc23b056909ee12787d684f3184c10b814902b242dc85e8b87223102160428b6b108d09de07a84cc84eb184c1278435077905b6127816c84e709341328dd084e30adc015424b85860782123c265006508ee1708116845711541fa421f827228aa10dd12502c5082e09c877e83fb00043e3402b80562c420fdc02b079907b6015839283d300ac39441e580560c1a0f1c02b04e1078601590d683bb00ac1ab41db805620ba0ecc02b06fd075601587ba838f00ac54f41c5805620620dfc02b172906ee0158bec837300ac40d41af80561c020d6c02b167506ae0158b24835300ac38c41a380562cfa0ccc02b0cf5065e0158b50832700ac4d741818056434a0bec02b14f905c60158cd482db00ac3ee416b80561bda0b4c02b2275059e01590e682c700ac8a0416180561c320afc02b2201056601586bc829b00ac861414b805617fa0a4c02b104d00060158000828f00ac3a640d78056035a0a1c02b21fd04f60158cea827300ac382413780f23fd2094c43518362ddc2ed4127898615046584125886a2b22090c02b0af5047627d82ed17ce1d045b641118056044208bc02b0e2504560158b66822700ac10a88270d7a42dc85e820f1832154a088c2e916b1042e0158c38820f068c3978c6c82031a445ed40ff8afe2b144cf40c780560c3a05fd0c70f02033205bc559187902ce2058126815314dc299804e80d712445844069832e013a025c24f1b21011e6cc818c807b077409b403380564322016d0dd00570f5c1ec803320c6012c1ec8033007a011c26f908309864214015806907f600b412690810cee208442586a509461822016c04b07b200cc01e804709be420c2619085005a17f412387890d362084840406987b200cc01e804709be420c7c2802d005617f45e48ca320263b6c127883914e5012e1ec8033007a011c26f90831f0a0adc16082c3208e404c07d857f09aa0aca023c047007b00f4019c03307ae0f6c832804b223e18ac034404b80660f6c03586c90d96012c03480a907ae41940158a2d00361ecc33f84e880d7012c01983d707b641940358ff700d202a4016802b0bfa423c516833300361ecc0df83e1205d01ae015803307ae0f6c83280a9009601a4031861706562622025c03307b602a476e806b0096203c0158622809700ac02540b186ee314a035c069015200cc1eb83db20ca0a2c0358061134e0464073406b80660f6c03480a901620f5c656906480d300ac016891500660f6c0548edd07ae4194035911f0c4202cc216880f119e01a444c8291092e2fa4075801507cd02ce05b803307ae0f6c832802b00d6188488f8375005a24540548edd00c6314c68180b2816f00cc1eb83db20ca00ac0358621223e0dd4016891501523b745e487b30656095c2ce806300c208ac0d680b3913201a4467406b80660f5c1ed9065005600b448a80a91dba02cc5e487b30656070c030822b113201a403588cf12120dcc6a540b380660f6c0548edd202a093c01983db005600b448a80a91dba242414989b3183e22640348d1b119d02a601983d707b6059483240999cfe3a8c10b8e74812f10ac03dc46d064d00ce1eb8097013241b40158c311fd60ccc05b8931006624d405990690152130c016885f0f1e1cac87e87890d361e4439387251bae374c1ed85fd1efa1b1481e80fb0336267c3178541056e1454299807b02da05ac3518655021624bc2d985910cd2044c242868a816f00b41eb8097013241b40158c311fd600cc16e819b0a8202cc0be885f0f221c9c1998f7d22563b4c5f2802b0cbd02ce04c802b1862025c05483d720da00b47f5885f0f1e1cac3c88727066600cc26e84d91efa02dc76980b3225613b416e40b7805617f45b48be50a82) (q (ReplayFast.packedGroup 6 0x7b2029c28500a6184c01b807d1dbe1944089407d8c2601f483382770227044c74a4279816e412414f80b704f242220fbc1f71d910a7e05b802f02fa0a7c0299046850f1b2414340b780f202da0d0c4c51052306a05bc29f034202dc0c942bf80f2411a154c0d31052160a151c079054600bc82342a380a601e414f42a1842a3a5214fc02f21010a4e02f86e0850b014c7e4427b8c2607ea13ac02f1f0907e626184cb005241c20fbc6511d0107b6825821703f5076e0ed80fb01e63f1a0edd04901ea3ec20becaa501e62ca208fcb1d023e132482e415f961604be415859f025d052e15e813c828304e43c9412782722e32083d1110dbe057a051c0290d92130c055861c80fb09d40938613083e1f4c3ec90bd0e1209ea01bc02f006e01f2038c13902f900de01b804d04d604e43bf8c23212501361058a8c806f00bc08380371e2e085c2ee81fb0296056475687c5217a07e40fb82b7049a182c364854306b611747874037820e01c40178037026e0504309826b03b605240268e83216e3b3413e80a2820f01c40178037026e469c17087ad056e1b640838f2c80e300bc038802f006e04dc8d382e10f5a0adc36c9080820f00dc0178137234e0b8424d40bf8ade2e4c3d691a706861ad418a86cd05bd01c60838f12806f01c4149802f006e03d405f81ed042e05c477e41ed9de60af41318f3a817f02fc0f6403780e20a4c07a80fb050a03ec01b904a852700bc038807903da3ca40b5873f0f8206cc83f88492109041e09c877f020d09de00a811909a6148426b8276850b3c6c78b8ef9042e06b61058b6c80e301e4038802f1e5101c60d680bf00e107b60b590b703c2085c5b781e51f2d07867c98285214506b6038802f02d642dc1358ab11846428a051cfb510824182038c02f035a04e40518070835b411c02990808283184c0f6410795ae4152029c1390efe014a05fc32d0c260296135803280a7085c02940a38c26033204cc215013101f603c8f2880a7083c027cc1903c1013630980528097096436485430672190a017c04b075a012c2b581ef009a012c017804f01f23f6a027c04d00960f3c031802f1fb5013605f804b009a00bc2b590091962135c26d8449012d0136017900d005e012c2b58ec31e12402480b826b13a6066c65880050012130c29581071ce63d6c0c8816303c61b7c109810902820132025c02f00fa4052018c03102d100be017811b009500be025823d005e01f47fb404b80960eb403e802f00962b9c7fb404b80fa012c02787f90ae21e8c0528f2b0f461fe42b880a501463b72027c7f90ae204b43d1804f014b03e41a7404b805e012a04fc3a90d3a1414283842880fb01f4573809f1fb601f41ac809f1e0609ac0b590b718463fe203ec07d02360a4a03ec07d03520a4a03ec07d05261e8c2b8812d0ff24024231809f00c63c2413580a5035a06c455583ab15250a4e03e809f1fb5062e10a8bfa80fb01f4533818a817303dc05c418b8526046c03e40b98ae21e8c030818b068602e41e84293813e3b0403e809f1ea63fe453b87730f8a26cc21987eb1fd504b603185710f4603dc09682928147093c09c826b0efe1e441088243053e060203ec07d014606a622487f88147027c025407d814601f41508f1d03523eda150c2a300fa028c4fe83ab0f46118c03185711dfa0a8475e42a3813e3fac03e80a3013e27f47d1407d814601f43d1857100c60a8c81e829381ee0a4a151c7a308c6018c2b883ab05263c4476482a1849e0a82149c3430526172c35b42a1827209ac052879103621cec1214293a34e0d0c400818c80fb027c7f5809f075601f47f240a3813e028c7f587f90ae21e8c231806301e23c7405281b11555028e04f82a301460a4c3d187f90ae2118c21983ab155606c40528eaf049e029477884c9057a1c52052c26b014a059a149c09f0525028e04f82a101460aa40318fea8553043c4c78feb025a40f2051c09f05460eac04f804b0f4604b42318e811e223b2410a80cb04d6331461980a2825b15c40c591a70686003e007812d03190a8604f82a10547018c025cec11e06012c7fc42a18042027c15082a280fb3b0403e8f028547043c4c7800f1fd6062c81e42a18756003c04f8293031610fc7b9429380021e6c1c784c3099200a47aa409f894e027c01781af203502fe0178f091562406a04fc09f017e00bc533900c817f00bc80a802f00c211d43c68f5a813f0a4c017809f202902be0a680bf02c1027e01780af013e4032057c05d00021e6c057901885270a840179017201240340178f091d863d6c0b1813903c61b7c3bf821d107a39cc095844905c2005400683f905260ac2150c02f202a00bc1d5901720123c242938d9d04d621443bf8791107a0b8415a82b106520cfc15b8243203609343d290190592191c5bd40cd8efe1e4406642998e2e05a2076cb0f185a03b2149c2b7189502be057838e850b0af4131c2e9038908f62b581ee833b159c04b417d8efe2dba071cc23016f08f401640b5886626ca03ec24f050900be05a80b700c20a4c0178061001a093c03e81931e5901f603e813902fa01c43bf82b7055220f205ac02f016e02d4071819d08ea0ebc26184c700523b82071c0e304c611d46564263a0ce08a6127819281c711d411483ae816b00bc05b80e3061232b42248b7f000e18a432f86210d56) (ReplayFast.packedGroup 6 0x924044c2c1102a087c170832902f204d46cd85310111092683880cf20e906de16f80f9036e092413980ad068909ce0db82df00360d12124c1b704e502261e0815a80ef11d44d981ef011201da0dbc1b7003603e412480ad889219fc6c583f9015a1052124c1b702721dfc0ed8249005906de16f81390f421dfc0168611048241f209dcfc11f7e37847a240f982760a1c07c802909c2138c280802909861b2482487af0ff612b42a08291051903e6143801b05ce021c26f85ef10ee0fdc07c845908a610542f0852d0af206da173c287027600043ec87fb003641448248f73209e184417e81991f623c441f38797208e0d747f242878276071616f903c82770b7c1cf813b0052138400d800102221fec3ec81c50892362c1438414838b00a427084e30a02130c364828d0bc61b6c20a85d507ea150421984ad0c82428209dc13b022241aa09dc029000a000c00382e7079e15f45bc8775056e32f40e2821f03560b84194832d02762c1c2b88fa085cf0e9c09c877f07520b9c1d6c88520cd0ea609c877f20d601340d78a6f1fda3c8c03e8fbc874f1b2401483930a86316410086630a6a139c2c986270ba90cae224832a873f0b7c09c81e1005a1dfc3d08241073e41f400d80870892362c33f83f9082a138c2f1849315bd0e7e30990a6871b3adc7708aff1dbd0db60028007079d0b7e1b68e81071a0db4723839f074e3a4c74c804d05be38ea1d3c385074739a40d78e98873f01e4748436d871a0db47b982bf02d642dc1cf90491662412a1cfc56b03de412c1f68f1086db0e341cf836d02721e843bf802d04823e34598909286c30d8484b436d82721dfc1d3856b03de0e8c10e8a6f06d90e9e3bf908d14de0e8e84483851ff206bc849439f82721dfc0168613210a29bc84043938b76123a1c6c38d06410236135808c871b05ac09c90b70f4200b4308824121350ba60f08f8e83d307a42678c2a84830ba4881824104210e2e36f91108707089c0018005039e011c2108b8086ff18447e1437d958a0aca175c2eb21310dee30887f486ef0adc63d81e2820710d4496810285af008416b4375951a078c851821d1d410db60f18f3086c30134797435fa0ee2a34790435d8ba6300c61d41c388ba097c06a8d470c42070c11c435b83323caa1abc1991e210d56013840482bf03c40af410f81e2043a044c5f1011102de2f580b685ef01e417b408585d2021204cc09919990d4e0f0908e86a301e4831419d833a02ca1a3cef71d662bf479e434583c24112198c06306110c9e3088ed081db03b43408b0e8647153c895432183c24142024c0490b490c7e84783ab20d905863088160834f31243988afc80630894065803083070b043d8415f839a060a087cb61178215bc0e6807d0a0e14140af835481c303843b540b18162069c08786b486371504085407380521b2403983c483f3130c01484ab03f10c6684a8d2b1d3505b6308816c862b28ec895431398ea00b2187c7fb0f3212b20c6c25b0c4106160c683d503090c1e2bb80610bc611cc5df430398a232c217ec2ed17110bee07b82d68593153c20f8739225501de1648076833f03d40cf42f99962349c0cd419f80c24362044c49d033e0222046c0cb188a05aa03ac44919ba329c04680050bc601d2041c061010610c216dcb8302c1026e003800d05b5021e2248b710136021a17bc02d20264014017861120390bae293879a85cb112400a8119011a0fe216fc06118ed021e0438cac85b70f9c18442c9974e022215dc061010610a421642a389960a8a0fcc1f91efd0ae626485da85470b04015429f90060a9214cc24f02721dcc3f04285843a06b213ccc5702c109de09c8cde84eb12044424273805a094e309861120b109263098611214d091e1169144843310d461f41f780262c120f6c56d00c6274a0f0c611005904c615a8131030d04060cd81010369075619980a4822f084c08b417182e207540d541df840e36cc10441db84c62dbc0eac2b7161906660cc882503c5069615582fe832714ec01e41738f421e441978249054a09341ae411381f6044a03ac4d700e9023626b808c81c70e0c07140998bbe026208fc3dd023d01ae0358ca682870b0c2eb412f85120c8205bc5df016d04b622486228137111c04d412984a62bea087c59902e502e605c812c806f07cc01b410b8996115a071c5ad1371026607d855b013232c205bc5970a1a32c204cc59f03bd019602d80f90bbe06942ad81de80970ba4085814303aa077408b82bb05720e0c2d9821913bd00de017804b00f2078401b40538272268a025c04b00f209d2025c1e5006f012c151800b000e0034029810f016e00dc017806515323ddc82a815d027205a43b9877f0f221c6c04c8213042a3a0c0718ecd049e29cc0c88a7121a2417c037826508660324364865f0bcd038e06f87a707720f0453d82730ed502665b6906080cb064c09c877f01c5012e09c877f0096038c0c9404b80960a8c029802f01ee04e43bf80fb0016001c08780b7006e4274775861300ca084c04c898501be1e5418c831f07720abc5c58329048d01965b690aa80970a8c01780f7026e05a438d81390ee603ec05b80650452093c7cc919321a242a4219804a8227184c094407d8ade04bc5e04053816e076c14f827900a600dc7d8807d1d9207dc58587571ee60a6481e407d8c26))) (q (q (ReplayFast.packedGroup 6 0x39a47f5808f1ff62c144f4836d05c23fd421a82751ff1023e7a98feb099e3fe42b98ffc811300cc0478089012a011407d800102721f643e3877f012203ec770909102060fb484183b11e5d025607d8e97012327a416786c905590226019808f01f602440448f891f1a08741ff8573038e130c30989f31f09022632480450002133c0b187c704661b7c1c6812515fa420415b80888123023c32480451c62391c048861305163a42048c4cf01f604e409280cd1d220ec471d408f9d0a04e43bf906707da3c741d8835081130db407f4033806607847ff4033811203ec0198e9b213227a409c82e10efe221484a403381f60244019808f1f1500ce1998611053a07cc09c8163006609e43bf86df04d209ac1268095032206fc12880d70a82151c0cd8cb109e2130c0dc8109021a072c0a282c50ecd025602280fb1dc227a45318202812303ec74b808f93d20b3c4cf839106960f0c1e08367047205ba044c08903c23a6c7c784cf04664252032c1e1213101160948017160a03ec06780990ca2011402d819504fa019466685410ade0354062825f042608b411780350596089c047833d08660254170820f0efe1e04876864102c2421a022c0fb013219440678017160a0354062825f042608b411782b70596089c07c8045067e025436e82e105ea1ac435c8091107a1ddc85b869b0292184c44690830ca64202048cf31035a3bf2022c0fb0ca235e408080f10a0e141417a8045082e024204cc0cf002e2c1406d8111234e016c0e08bc10ade2d8409986911a52026209acf031ff22924734411181f6036c40b8111019e005c58280d5018a097c18b8a07052e0a2407086210c3e117c666830d02431a9c31d411b84160842088c0db067e0254170811501a9043e83590671f6e0a1474240f999920c0a078c0f1059a0402078ccb10d220be2070c059002e0954070822681b7005c58280ff01aa097c6718a06819f005c07d852101fe135c16582c7136a029c04689a902aa158c1a480b30455029e00b81c2811b089c12a8246810b0104190406f88920fe2026c14d0ea60c8a020c04b008202340378075024206a4009867f065611246c583e7013600240ce85df22fa08dc365842b223e04b4316825d0d6645740bd813f1f46013477e406f805a048430980410096004c01380851fea0cb40268053035e058c0b382b71dd243f436990c70f3e0a9c12682e30486099c7cb81bf0322434406b806f0912036c38785af0ed2072a042c04b008200b4090815d0c2632e4149810e80fb018c195404d826a078a020c08d00823b4c7be807d0c26418c835804d1e3a046c0f78feb0a820cb418a898c80fb0104046804b002601f40d18fea80fb004c0cc8f1d02423edc042824d014e366c03e8341056e081c697834c814f017c19d80ce810b017c0098d41228a0824116830b1b360dbc0af407d82423edc0cc8301048a3c741948156808302340258013010a048475e80410c263b6c771804d1d5e2f4c0cf83ab1db9010675b81211d7a004c0cc81a31d5e3b04078807d00be073476e84c90702131438e84f10a820fec0f381790082053c0c24085811a012c053802d0026048407c810f070a021408881e31ffa04d6109832d1576087a042c56b1dfa3bc47968f3101ea027c042834f0c5231641b0410f8c2622340268f2881f3004c00f9197047a184c4468ff521023e147e2898d032203d43d080850e4a420c3648029098632a45fe40a7814e012a078c3ab166d033e1b9815e814f04e43bf816321fa004c09080a7065a00b4120888d1f9a204c16b8ffc814f058c87e8013043e440c15b82070412084c12681e304f23cc4009888d17a60eac846408d8096004c0f08111213502260f0906c80970224740808d01120b7c06780a70a0201d40258e491d3e0b041318ea0809705c400d85010c26066407880f907a61a346618e6b009639b207cc1a31cdd03c609c877f03b6398403e8e3e814f029c1b680791d0d033e046808905be3a1406780f11d2206a41d140f182e2006c309882d0332396c73487971c75033e0b590b703b63a92053c16b027242dc3d08a7f1d19023604482df011a04e43bf81db1d5618440b9408d9d1e0cbc09c87a122063a32044c0f9036e023400d808900ea029a044c089057d02360e2808981f206dc16f8089011a01d400d80a7889219fc6c583f909d217ac20a408d811a0b7c07c81b7011204e43bf81db00f20dd479b408d85be03e40db8089011a04e43bf81db111200b2046c01b011a04e43bf87a103b6033c80089bd0c264292046c01b0f2e04e40b8877f03b601e47e940898112043c046813501e20b047be408d870a1e8c8348463014e3ad40468eee814f04e43bf82c1043e0ca4053835e821f043c08d8f51035e3e0a087c11b026a0b04078c21f04c60cb47f84089811204e43d090691efa1b147f590690582087c19480a720ca2f042b78b610d6a1b2c3a340a78582098c0b5872102d21ccc19a84cb0a822074086818f030e06c4792826b014e078a044c089026a043c07841359fde06bc83d410f82721e84067c6c5026d02260678121011203c603c8f7e811304e43d0813b02721e840788023039a022409c87a10efe29fc83d40cf819e043c5e08b610d22349a067c1351efe033c7c04135826a092416081ab1f72033c7dd4135800e000c09c87a1039a) (ReplayFast.packedGroup 6 0x205c048833f01861b744d482b50a1e1ac417083990d96460c2df863b0c2e04548a24009804a03dc0078095011202444d485690686469c1ce86b10732004c04c8025001e03dc04a80890122469c1ce80c307320b8402f804700120454047409981aa097c02d804501ca11e431d86150b4a00d40ca408f8026451452187a6809b150437f400f807e013406a8213018a0b1c16582b704be005c0128a070776191c14a86210866023c00780e10ed6003404c81e31e51026630980d30476184c1948134801f03dc8d3834300b645dc17082ff031e083c3bf872521da003c0fc810d1efe39247c98f95192e3e5a007c6410a82003a047c02504be03540628a070c8e188421983bb04260b1c16580170066023c070809920de428474e909f213a369c7c840998066184c1ad408fa34e0b84107877f0f8a42241f19064809b009401f8033011e0014001800701ae013404c807903f202ba026c03f004a023c0038817000a469c3d6804705c20bcc10081ff0706191c30f86210d96345c026829a8133205c061809901370b1c13f4099844e096c323861f0c421b2c2dd8d170dfa11840ad85e30a1200f413680c0811f026c012803f013201e40fc8ff5015e33a407980c3109e205c067822704b6077c323861f056e1ae432b808e8133026c012803f01ee469c06782e1013207e405780c304b6033204cc025234e0b8407b80cf0c260264309802501ee033c2f291a700be0d0c01f8311006612bc2878153034a14fc1dd86dd135207d407386b10a82157c2b482050462186c30b8cd90949026e01f803300f241bc8508e9d213e427466d8f908133030c12d8098807f0094019801b007e112404d80bd019e45f436589a904b604b201fc0b7004a006c01980b301ee104405880db067e1b7435b86b122fa15d404e85bf07f2186c30a91450c76084c01f40b781ae0a7405b802d0c2622343e08f8505fa3a4205bc0d70036033c06f801b03be0adc05381690e6600b43098ff5016e3e1206fc025234e0b840168613210209dc748405f8686205c6cd805f008d036e04a809104b60ce416586cd06f102ce04a801b102e024419f86dd13520ad4358917d073202cc2ba809d0b7e0fe430a863a816745f408c82930ad211e4059863b0c2a0fd206bc03300f241fa067c2c705560ac2023c817234e1eb41a18047058e0e6c17f40cd822a0812061c33f05ea1e0a05bcedb11b6420a04cc117040900fe1328126804b0c4c0948313004a152c16781e101320014009800713d20acc1c882e1055a05ac1b590b7069620f401f8f32813302640f080b7004a015c0e480f30756084c7e181ad20f900fe03b81ef136611d401f817f08862ee204cc025062600cc028c01b0136015a012c2e90186078405b802506260264009816902c60004871912520da1b0c26485411e66078c109840707ca0e3c8a2843307f60024215805108da104a04cc1ef0a82086c04c40c3862600940f080131b1611241fd83f9164e18f40008837212a426c30486772131009601280b70626078400d800505d641b205dc07703de26cc1d9859501760c1a056c00102721fec3bf80990a8207bc2178433080e02968358f1d10823eda04cc6c3155a41a2012c0ad03c200cc18f8283015a078415b81690e6604e43c8816b216e0b1c16583130066029411380250132030c13581e3107a084c1708ac681873c9c1a38f06804b0cf401240bd87ea06241fc4099862212bc16385e50596018486d81ef136611d40a9850f0b2a14fc05284430576170c04c40ad815a0c4a012c06305f6011c0e881cf004902de0198352808b016406f801f04de011204ac2c71a5d011605e81d10ed500ce0228033011202dc07d8343178215bc5b083871a96025205bc03303da0c4a057d0631f0a3a447e28b632101025602f813081130b2c19b4033808a00cc00d80ff056e03ec29084c3160a0334019801b012a01d407f82b701f6148426180891fea184c0614089808a00cc00d809500ea03fc15b80fb0a42130c05780891f0a184c05b40af9db6184c05740958066006c07f82b701f614842618b05008a0254066cffb1f16022477040958066006c07f82b701f6148426180951ffe1844061cff900563ff204ac03300362c1404a8033003603fc15b80fb0a42130c0228c75015e041c05bcf8900563e32057cedf00563b8a052c25719c5026611380ef04de030a04ac01b05ca02b2047cf951dce02261c58162809b099408d4033806607dc00980fb009a023c7fa8bd31e06025407d80891ffd023e7f581f71ff63d4c2678045024a3b02044c611015d013601981f70026011407d804d20d23e2c77080892132023c04a9082811f07dc02281131dc1022630883330592420c5e980a51e5d013601981f701f60134044808f013202547c24099808a044c75b408f809a07dc03c80990026023a04cc04505163b6a044c033009a011400980fb01123adc7c7861104323e145e981d51de10226019804d008a004c07d8089011e3b9476d861106662f4c0528eae8113133c009809901121ea204cc613008a03fc77182711dbd013602281f701f63b4c026906d00f2418c04ac56b1a26333405b8b430cbe1a72026c0130c220ccc026906317a6029478e404d866618440268f7c8123089c12d8246811f058c36f8afd01130adc07f40338066011407d80891d82)) (q (ReplayFast.packedGroup 6 0x3f7c21a80632059012e1be8122809340c41888e7d07fe319a01fc67707560e241d082e1056e0b04158902080730004812402b805600e401ad00d20ca419c7be803520d100e60158039007e0bdc01b84cf0092050c40281590c22426a024c2c3099e3b7c0b186df15920604036810c808f07848564041899e2014846403fa1164064848803707563b8484c909700ce05b482640399f163e1c7ad8f891f1a085c01b83ab05e23adc7c7816d1ee500d616180370996085c4028c21060a41f43b890bd0dda2c6434a8656805700d4580902f200a4094818903520663d9416186771a7a00ac3b08541083610cc536902c806b40147ef9025206240d48198f651d8a0b0c0d34021a0423f7c8129031206a40cc7b28ec50582069a00fd033005240da00ecf65021640ca008c04f0375003e76b8eb5106a3b52005c0010039002609e83950375000600581290001001e07a80108003001c0208001000e012c007800b006a0f74004802901a2007c2b5855d09ce00e42f883bb0026008405480eb08ea074c6c2403980020024014800b000e012c007801f0ad600d41ee855d09ce14dc29985f1002615c41dd80fd17a603ac02a821303c606ec4378f1a803f17541cb89c8801f004c007801e806b00d400080090052130c36480070016012c009800f17fa0b4c04886dd0baa15042ae8567051a19fc37f9040806b001c0058001010e40f2019c1911422059a005c00b00f2001c82380c5056e0004019908718ea0b6a019c0330d9200a406280d504be00d401c86230b360b4c168822d09ce02342f086dd0baa1ac4185857480731b24014825f06d2187c26c86270692175201ac6c9018a035412f861f05a2191c11c402583c63cca00fc25b16aa0242007c22f13c900060078129000e01047b98007001e04a4020804b0026009400f811f209a412c82790490cee0eac5e98f110002078c42882131576195200fc0130252001c764904d209640f48278d8b089219fc1f383310cee2e5c1fc80bd003e33dc7f2917d0b3a09ac0c8842b0c3a18c45534025801e04a400380411ee6001c0078129009601041728025002600d41c2856b03de413c764904d20963f947888377034d00d6003800f0252012c0208013209a414430881e9016a0d5a012c0072086129c1a2816b0ad642dc0f78f0f108220f45048faf05c20f3c04f8151084a01aa00fc9b31e21003e0058017000e01e401a80c501aa097c15b8b5d04260c7416c836f004a0edc01f80470d26003c257801f1e5209ac106877d21fa0a94196823f1fea2f3c13e8b4e803f066463c8f1e801f009412f8007018a2d7406a8213063a0b641b7803f002e0adc023837106ca007c7fa832d054a1e7485b80390c22003c4db8f38808f1d7c029805b1fe900fe00381e31e250096062800701aa0c7416c836f16ba097c00b8025140d00e600b8197034606647fa827d1dfd00d60058033802e035412f80a708ba328c0ba8048804b0164045400f84be003a00fc1c1006a45da007cba10d61002e00380790082411a004c085000f00cc0128007059e00240288b79000a003402b4009859e1b243318029189a1ed412c833f067200241c98543051e0e9c0e4400999660c9420e4007801204a4003800b004a025400783ab102e02444d4854100020c3a007c033004a003c346813900021dfc42d87c71f0e37c47e390891dba4234845867707fa0bb441f8a830ce619c41348437087213f43db400b800e002401f803320ca0094007813902d61dfc39f8fb7014a41ac0308475003e07c2003c007001200fc02f800b004a030c022825b01e6205c11386470c3e00e422180470f060b8409c81bb0efe084c1088265053603a40f784750241011e01286470c3e1aac02381ef0c6e10941b1800105361e6c10981e31e5d017e01f800700be1e0c17081390efe0eb4742405f807e002400380250186011412d80f3102e089c323861f00721aac02381ef0c6e0d8c14d821303c63c72005c025018601140798817007210cc019800b20c9011e35586a9086218ec002828904090116079809a8073089c323818c801700043e383e32111001e01f8039000e0eac0874007804a00cc01f84af00120c442878039008e002c003800d0089011e003800d07720eec19f86dd0bca054c11c86b70d6214fc102855d0c3601ec2164045806604e43bf81a5008e0b1c10382af0426078c022820c808f009405c803304b6077c1028213140e078c0978f2a80730024019850f004a00fc18880b9095e205c034805f008e00e40678005021e0004056879b1f1501a61dc833f135217940a982b50ace157429f8429046201ec32284a8808f011c02fc2b314c20ad2023c009007e00cc01280b902721dfc40b850f062212bc01c82c7019e0ac4002800305c2084441e804584ca3cac0f7847510ad00e62f28153044e096c29f86470c3e188436586ab0d5210a403d808303ae1742007c09501e6030c40b80908013003c01f8009012a004c0128033053a011c06280d504be0b2c1098091008a0cfc06186dd037a1adc35885410d9606ec17082b5074a003404982650ed610cc10680c90efe00e487686411fea1b8c05081b302fa0eac54b4047804a004c0198047001a002c07980b101b60eec19f86dd0d6e1ac436585750bc617842e185bf081a01a45a080ea808f009404a8033095e) (ReplayFast.packedGroup 6 0xb4309801b000600040038005205e01d407d80192049001e00280388007000400280031f5a408409c87a1000e3f7c1968b4d2069001e0188005805600dc00286111f1d001601580110016001400382150011002e0a58006800b00dc01a4001a05a000400f8858800700143098003205900160018001002631d4001c00d0076001c001805d001a018400282f7001618447b78ec71e1a3f8412780cb0065002e001806105ee003400a4003801a001c01380210006008c4d9835901761124020800b033d000e00880030886007416a80f50a0a12f40028011003a1584001845108860b54282800d000e009c00b831106c603d4010853709b200f4020800106aa0bdc11a8029001e05da00ec2610021000e0038027001a00840028011002e020428280f5085a11c4012803d0082000411a831105ee0854001842f0aae11b407680e9005206d40bb84d9001f0b84107801d0eee42f4127800e80530b7420c8994804b004404080f51ad1005e07a844905020c2404080030a0a064c00b4021804226cc00680250052000400a82f6805300fc21f86111edd009601089b3004a0204282842f0aae03d4216846d08e2001c002802701da000c6b4803c804b003401280f5094e000400c402585ee001c3088ee503b240da010c433001a07f400380270c220c62006c021001a004468985070a0a10a40354021804203d40084021879e004200ec18b000d00163098025005200140179007003a0082017c029005e00dc17b402f98ea0096017802900860bdc3089037002b001c10a861100490016002801503da004200ac005002a00d2021c007004e0d6403b4015802a02e4810400580520bdc014804318ea00dc01480bf0009010e1298045006e010a022c6132015010e309902280831844815403f8c2240ea01dc0010073184481b4029800200a4018c611206e00be1c280108053000442c40218c263d9a00bc44909ae0fc200ac001005d001e00a8007000200bc009c0370c26404a003c015000218440088c750026005c01082e5000e4042010ce8f010e3aa2003c61105ca41f40f590791fe608a476c835917ca001c793846306fe09ac2fd4017802a005c01c4013802a000400982f7002f184427a8016802731d40088611002a00040108e791ca2004c12540218c220b94836401d857a050200ac8590c22005400d801d1fbe0e14817401da07607ac7f04015802a006e2538010802b00540088e7d05ca409200ac0150033184481b902f13e6344c261852b015601aa00ac3dd02ba18440069037205e337407d856b089a1144010843100f613640144013842e08547534011800a000401f8005002200c400d4011800a000417b8005000200bc00e8013000a059400c801500220f9c0954011800200bc0068217005a00440f28229064d00d63089050803b078484a40198082001400c801d003500c601b8312803b007401d8031023a144c01b81e120a200d47e74031806e3a440638e9a803b085c150401b8072001200cc00500020bdc0098165000a0004017802d0c22005c1148ee4800b004c002816500f240b2002c0130082006c0218005206a40148188da11b4a1a347628019205a007408c8613049e09ec15481a1028e09e4111822106520414071807303ba40ca00ed031200a0a6473e40198026010400d8043000a401481880451b160f9c73e83fb00623c2a002d005000a006400a8e7d008e11246568b7f0c52150462c801c808f40c48028225205a184c0fd8ec48087078481b401b802601e481680430082006c2248d8b0cfe1ecc20a84c30bd6013404b4043802601e481680410036010c7ef8047206e0124810837b098601ba024c44b1d8a3d940c8854d0c2201fc06c824d20660b3c3cf4047802601e4816801b008b11246c5867f033a1574365865f0855010e03c902d00fa004a020d02f008a010201ac0f30021004e01a801303c20004806803720d900d600980350086011601b8352808700d400980418002405201ac0350026000480d803b806e078484d4035802600e401b83ab005a184400b821700e20044828402b8002184c3089013005e407200fcc75006e404a00bc001202e00dc84a4013a05e004c81280171fbe00ac81b80350a8215c442c801e806b40dc7b29025007600d4816403b8992184c2ed84330baa189c62c403580761e8a015c611003e15042a4902d00c610bc21982b91ec9005e8179025002e18442a6801e802f40bc8128013206e005c2a085d50c4e028a00fc9e70989005e324801f098612b429387fa8027004c00b802b006a000401fcf5b006e0ba201ac001006a00fc80f803703c242ba01fc4c9007e000480c9083006e113c84c403f800200bc0324035806a00e401b8047006e425465d908108a20c6c5b44035800200d417b403980020bda01ac4cf006e01041618217100a0bbc182909b086615042a48dbf210900ae0098017000200d200bcb01204a40bc818903520663d9401f80dd002e1fc40ac84ad0a82184c5b4902c802f0eac34d81431042060c80282b72042005c0254013805600047b2802b000240cc0158001205e00ac01c8001160212bc1d58da51b4240c481a8ec50cee00fc06e84f309ee004c810802105820a8c14f815d1a7a1d843508439086e10d42aa4013800240c481a8677008a179402480130086012c15b81a70ec2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29025 : (runProg 6 (evenMask 217) (s29025,get4 s29025 0) p29025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h57 h74 h85 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s29025 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3710,(R Z7486 u123 123),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z926,Z4919,Z926,Z926⟩,⟨(R Z1839 u35 35),Z5582,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2645,(R (R (R Z6596 u35 35) u99 99) u123 123),Z2645,Z2645⟩⟩,⟨⟨Z288,Z3879,(R (R (R Z7770 u35 35) u99 99) u116 116),Z288⟩,⟨(R u32 Z1218 32),Z5076,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5817,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3078,(R (R Z6830 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨Z472,Z4271,Z472,Z472⟩,⟨(R (R Z1412 u83 83) u123 123),Z5186,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2212,(R (R Z6066 u35 35) u99 99),Z2212,Z2212⟩,⟨Z3324,Z7061,Z3324,Z3324⟩⟩,⟨⟨Z663,Z4768,Z663,Z663⟩,⟨(R u32 Z1575 32),Z5352,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6344 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3506,(R Z7250 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R (R Z7579 u35 35) u83 83) u99 99),(R u65 Z116 65)⟩,⟨Z1002,Z4946,Z1002,Z1002⟩,⟨(R Z1897 u5 5),Z5659,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6668 u116 116) u123 123),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4015,(R Z7801 u123 123),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5107,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),Z5859,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3125,(R Z6861 u123 123),Z3125,Z3125⟩⟩,⟨⟨Z542,Z4427,Z542,Z542⟩,⟨(R u96 Z1452 96),Z5228,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R (R Z6136 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3384,Z7130,Z3384,Z3384⟩⟩,⟨⟨Z695,Z4797,Z695,Z695⟩,⟨(R u96 Z1607 96),Z5377,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z6413 u35 35) u83 83) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3560,Z7297,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z182,Z3829,Z7690,Z182⟩,⟨(R u21 Z1057 21),Z5015,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1951,Z5712,Z1951,Z1951⟩,⟨(R Z2865 u55 55),(R Z6748 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z349,Z4103,Z349,Z349⟩,⟨Z1317,Z5140,Z1317,Z1317⟩,⟨(R (R Z2135 u97 97) u121 121),Z5966,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3180 u54 54),(R (R Z6937 u35 35) u99 99),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z565,Z4567,Z565,Z565⟩,⟨Z1508,Z5267,Z1508,Z1508⟩,⟨Z2295,(R (R (R Z6200 u35 35) u74 74) u99 99),Z2295,Z2295⟩,⟨Z3427,(R (R Z7175 u74 74) u83 83),Z3427,Z3427⟩⟩,⟨⟨Z742,Z4854,Z742,Z742⟩,⟨(R u96 Z1648 96),Z5412,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z6502,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3633,(R Z7360 u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R (R Z7721 u116 116) u123 123),(R u65 Z233 65)⟩,⟨(R u118 Z1141 118),Z5053,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1972,Z5764,Z1972,Z1972⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6777 u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z382,Z4187,Z382,Z382⟩,⟨Z1360,Z5160,Z1360,Z1360⟩,⟨Z2176,(R Z6024 u123 123),Z2176,Z2176⟩,⟨Z3264,(R (R Z7006 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z622,Z4741,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5302,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z6270 u116 116),Z2332,Z2332⟩,⟨Z3455,(R (R Z7213 u74 74) u123 123),Z3455,Z3455⟩⟩,⟨⟨Z777,Z4892,Z777,Z777⟩,⟨(R Z1733 u50 50),Z5526,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2473 112),(R Z6548 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3675,(R Z7422 u83 83),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7513 u35 35) u99 99),(R u65 Z24 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4926,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1857,Z5597,Z1857,Z1857⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6606 u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z293,Z3884,(R (R (R Z7776 u35 35) u99 99) u116 116),Z293⟩,⟨(R u96 Z1232 96),Z5081,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z5837,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3101 u123 123),Z6841,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4315,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5196,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6092,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3328,(R (R Z7086 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z668,Z4775,Z668,Z668⟩,⟨(R u32 Z1579 32),Z5359,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6360,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3517,(R (R (R (R Z7259 u35 35) u74 74) u99 99) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3769,(R Z7594 u83 83),Z158⟩,⟨Z1014,Z4971,Z1014,Z1014⟩,⟨Z1912,Z5668,Z1912,Z1912⟩,⟨(R u119 (R u115 Z2819 115) 119),(R Z6712 u123 123),(R u119 (R u115 Z2819 115) 119),(R u119 (R u115 Z2819 115) 119)⟩⟩,⟨⟨Z332,Z4051,(R Z7820 u116 116),Z332⟩,⟨Z1281,Z5114,Z1281,Z1281⟩,⟨Z2084,Z5868,Z2084,Z2084⟩,⟨Z3135,Z6882,Z3135,Z3135⟩⟩,⟨⟨Z550,Z4471,Z550,Z550⟩,⟨Z1466,Z5247,Z1466,Z1466⟩,⟨Z2266,Z6160,Z2266,Z2266⟩,⟨Z3393,(R (R Z7137 u35 35) u99 99),Z3393,Z3393⟩⟩,⟨⟨(R Z719 u74 74),Z4807,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1629 32),Z5391,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z6418 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3579,(R (R Z7311 u35 35) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z186,Z3842,(R (R Z7698 u35 35) u99 99),Z186⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5022,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u118 Z1956 118),Z5720,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2946,(R Z6756 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,⟨Z1337,Z5144,Z1337,Z1337⟩,⟨Z2145,(R Z5977 u83 83),Z2145,Z2145⟩,⟨(R u118 Z3189 118),(R (R Z6983 u35 35) u99 99),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z588,Z4627,Z588,Z588⟩,⟨Z1515,Z5272,Z1515,Z1515⟩,⟨Z2312,(R (R Z6210 u74 74) u116 116),Z2312,Z2312⟩,⟨Z3434,(R Z7181 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z748,Z4863,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5416,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z6522,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3652,(R (R (R Z7364 u35 35) u99 99) u116 116),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z262,Z3864,(R (R Z7738 u35 35) u99 99),Z262⟩,⟨(R u21 Z1159 21),Z5060,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2000 u35 35) u55 55),Z5772,(R (R Z2000 u35 35) u55 55),(R (R Z2000 u35 35) u55 55)⟩,⟨Z3005,(R (R Z6784 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨Z401,Z4207,Z401,Z401⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨(R Z2185 u74 74),(R Z6034 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7014 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4749,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5306,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,Z6294,Z2337,Z2337⟩,⟨Z3464,(R (R Z7220 u74 74) u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4903,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R (R Z6569 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3683,(R Z7442 u123 123),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3733,Z7530,(R u65 Z62 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4931,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5618,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6628,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z297,Z3979,(R (R (R Z7784 u35 35) u99 99) u116 116),Z297⟩,⟨(R u96 Z1241 96),Z5087,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5842,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3108,(R (R Z6848 u35 35) u99 99),Z3108,Z3108⟩⟩,⟨⟨Z518,Z4379,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5206,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6104 u74 74),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3337,(R (R Z7119 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z676,Z4783,Z676,Z676⟩,⟨(R u96 Z1599 96),Z5366,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6370,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3524,(R Z7265 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3794,(R (R (R (R Z7599 u35 35) u83 83) u99 99) u116 116),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1036 u83 83),Z4994,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5692,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u119 Z2823 119),(R (R Z6722 u35 35) u99 99),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z336,Z4067,Z336,Z336⟩,⟨(R (R Z1304 u81 81) u121 121),Z5127,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2110,Z5872,Z2110,Z2110⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6899 u123 123),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z557,Z4519,Z557,Z557⟩,⟨Z1485,Z5258,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R Z6178 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3399,(R (R (R Z7143 u35 35) u99 99) u123 123),Z3399,Z3399⟩⟩,⟨⟨Z724,Z4819,Z724,Z724⟩,⟨(R u32 Z1638 32),Z5397,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2406 48),(R (R Z6426 u83 83) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3614,(R (R Z7344 u35 35) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z190,Z3849,(R (R Z7704 u35 35) u99 99),Z190⟩,⟨(R u21 Z1103 21),Z5036,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u118 Z1960 118),Z5744,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2965,(R Z6763 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z359,Z4139,Z359,Z359⟩,⟨Z1348,Z5149,Z1348,Z1348⟩,⟨Z2157,Z5990,Z2157,Z2157⟩,⟨(R u118 Z3202 118),Z6991,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z600,Z4663,Z600,Z600⟩,⟨Z1519,Z5280,Z1519,Z1519⟩,⟨Z2317,(R (R Z6228 u74 74) u123 123),Z2317,Z2317⟩,⟨Z3441,(R Z7192 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z764,Z4868,Z764,Z764⟩,⟨(R u96 Z1656 96),Z5425,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,Z6532,Z2453,Z2453⟩,⟨Z3660,Z7370,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3871,Z7745,(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5065,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u119 Z2017 119),Z5780,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6796,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4223,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z5176,Z1385,Z1385⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7044 u35 35) u74 74) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z650,Z4757,Z650,Z650⟩,⟨(R u96 Z1558 96),Z5328,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6308,Z2341,Z2341⟩,⟨Z3493,(R Z7238 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4909,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5547,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z6573 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3697,(R Z7451 u123 123),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3759,(R (R Z7536 u35 35) u99 99),(R u65 Z68 65)⟩,⟨Z996,Z4938,Z996,Z996⟩,⟨Z1871,Z5652,Z1871,Z1871⟩,⟨(R u118 Z2776 118),(R Z6648 u123 123),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z308,Z3995,(R (R Z7795 u35 35) u99 99),Z308⟩,⟨(R u96 Z1247 96),Z5100,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z5851,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3115,(R (R (R Z6854 u35 35) u99 99) u123 123),Z3115,Z3115⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4399,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5217,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z6118 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩,⟨⟨Z680,Z4791,Z680,Z680⟩,⟨(R u96 Z1603 96),Z5372,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z6392,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3533,(R (R Z7272 u74 74) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z176,Z3823,(R Z7615 u83 83),Z176⟩,⟨(R (R Z1040 u83 83) u116 116),Z5002,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1942,Z5702,Z1942,Z1942⟩,⟨(R u119 Z2833 119),Z6737,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z344,Z4083,Z344,Z344⟩,⟨Z1311,Z5133,Z1311,Z1311⟩,⟨(R (R Z2130 u97 97) u121 121),Z5956,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3158,Z6921,Z3158,Z3158⟩⟩,⟨⟨Z561,Z4543,Z561,Z561⟩,⟨Z1499,Z5263,Z1499,Z1499⟩,⟨(R u112 Z2285 112),(R Z6190 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3418,Z7151,Z3418,Z3418⟩⟩,⟨⟨Z738,Z4839,Z738,Z738⟩,⟨(R u96 Z1644 96),Z5405,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z6448 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3618,Z7354,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3855,Z7711,(R u65 Z221 65)⟩,⟨(R u118 Z1137 118),Z5043,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1967 118),Z5749,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2984,Z6769,Z2984,Z2984⟩⟩,⟨⟨Z377,Z4167,Z377,Z377⟩,⟨(R Z1356 u74 74),Z5153,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2165,Z6004,Z2165,Z2165⟩,⟨(R Z3236 u55 55),Z7000,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z616,Z4733,Z616,Z616⟩,⟨(R u32 Z1523 32),Z5293,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6252,Z2327,Z2327⟩,⟨Z3449,(R (R Z7202 u74 74) u83 83),Z3449,Z3449⟩⟩,⟨⟨Z772,Z4883,Z772,Z772⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2462 48),(R (R Z6536 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3670,Z7401,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z283,Z3875,(R Z7758 u116 116),Z283⟩,⟨(R u32 Z1209 32),Z5069,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u99 99),Z5787,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3055,Z6805,Z3055,Z3055⟩⟩,⟨⟨(R u65 Z450 65),Z4239,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1408 u83 83) u123 123),Z5182,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2202,(R Z6050 u83 83),Z2202,Z2202⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩,⟨⟨Z657,Z4762,Z657,Z657⟩,⟨Z1570,Z5337,Z1570,Z1570⟩,⟨Z2345,Z6320,Z2345,Z2345⟩,⟨Z3500,(R Z7245 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4914,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5574,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R (R (R Z6580 u35 35) u99 99) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3704,(R (R (R Z7455 u35 35) u99 99) u116 116),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z7491 u83 83),(R u65 Z19 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4920,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1840 u35 35),Z5583,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2646,(R (R Z6598 u35 35) u99 99),Z2646,Z2646⟩⟩,⟨⟨Z289,Z3880,(R (R Z7773 u35 35) u99 99),Z289⟩,⟨(R u32 Z1219 32),Z5077,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5819,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3094,(R Z6833 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z475,Z4275,Z475,Z475⟩,⟨Z1413,Z5188,Z1413,Z1413⟩,⟨(R Z2215 u35 35),Z6076,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3325,(R (R Z7073 u35 35) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z665,Z4769,Z665,Z665⟩,⟨(R u32 Z1576 32),Z5353,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z6346,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3510,(R (R Z7255 u74 74) u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R Z7580 u83 83),(R u65 Z125 65)⟩,⟨Z1004,Z4948,Z1004,Z1004⟩,⟨Z1899,Z5660,Z1899,Z1899⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6672 u116 116),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4019,(R (R Z7806 u116 116) u123 123),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5109,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5861,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3130 u57 57),(R Z6863 u116 116),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z544,Z4435,Z544,Z544⟩,⟨(R u96 Z1456 96),Z5230,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z6140,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,(R Z7131 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z697,Z4798,Z697,Z697⟩,⟨(R u96 Z1608 96),Z5378,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6414 u35 35) u83 83) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3561,(R (R Z7298 u35 35) u99 99),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z183,Z3830,(R Z7695 u123 123),Z183⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5016,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u118 Z1953 118),Z5713,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2866 u54 54),(R Z6750 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z350,Z4107,Z350,Z350⟩,⟨Z1327,Z5141,Z1327,Z1327⟩,⟨Z2136,Z5969,Z2136,Z2136⟩,⟨Z3181,(R (R Z6950 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z567,Z4575,Z567,Z567⟩,⟨Z1511,Z5269,Z1511,Z1511⟩,⟨Z2304,(R Z6202 u74 74),Z2304,Z2304⟩,⟨Z3430,(R Z7177 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z745,Z4860,Z745,Z745⟩,⟨(R u96 Z1649 96),Z5413,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z6504,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3635,Z7361,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R (R Z7733 u35 35) u99 99),(R u65 Z238 65)⟩,⟨(R Z1142 u85 85),Z5056,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,Z5768,Z1977,Z1977⟩,⟨(R (R Z2994 u114 114) u121 121),Z6779,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z385,Z4191,Z385,Z385⟩,⟨Z1371,Z5163,Z1371,Z1371⟩,⟨Z2179,Z6028,Z2179,Z2179⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7007 u35 35) u99 99) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z628,Z4743,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5303,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,(R Z6272 u116 116),Z2333,Z2333⟩,⟨Z3456,(R (R Z7217 u74 74) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4899,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5529,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),Z6558,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3677,Z7434,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,Z7514,(R u65 Z25 65)⟩,⟨Z941,Z4927,Z941,Z941⟩,⟨Z1859,Z5601,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6608 u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z294,Z3885,(R (R Z7779 u35 35) u99 99),Z294⟩,⟨(R u96 Z1235 96),Z5082,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5839,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z6842 u116 116),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4331,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5198,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2237 u99 99),(R Z6094 u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3331,(R (R (R Z7098 u35 35) u83 83) u99 99),Z3331,Z3331⟩⟩,⟨⟨Z669,Z4777,Z669,Z669⟩,⟨(R u32 Z1580 32),Z5360,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6362,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3519,(R (R (R Z7262 u35 35) u74 74) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3771,(R Z7596 u83 83),Z159⟩,⟨Z1015,Z4980,Z1015,Z1015⟩,⟨(R (R Z1918 u97 97) u117 117),Z5669,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 (R u115 Z2820 115) 119),Z6715,(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩⟩,⟨⟨Z333,Z4055,(R (R Z7821 u116 116) u123 123),Z333⟩,⟨Z1283,Z5116,Z1283,Z1283⟩,⟨(R (R Z2107 u9 9) u57 57),Z5869,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3141,(R Z6883 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z551,Z4503,Z551,Z551⟩,⟨(R u21 Z1480 21),Z5248,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3394,(R (R Z7138 u35 35) u99 99),Z3394,Z3394⟩⟩,⟨⟨(R Z720 u74 74),Z4812,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1632 32),Z5393,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R Z6420 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3589,(R Z7318 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z187,Z3843,(R (R (R Z7699 u35 35) u99 99) u116 116),Z187⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5029,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,⟨Z2958,(R Z6757 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z354,Z4123,Z354,Z354⟩,⟨Z1338,Z5145,Z1338,Z1338⟩,⟨Z2146,(R Z5978 u83 83),Z2146,Z2146⟩,⟨(R u118 Z3192 118),Z6985,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z590,Z4635,Z590,Z590⟩,⟨(R Z1516 u85 85),Z5273,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2313,(R (R Z6212 u74 74) u116 116),Z2313,Z2313⟩,⟨Z3436,(R (R Z7182 u74 74) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z749,Z4864,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5417,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6524,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3654,(R (R Z7367 u35 35) u99 99),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z263,Z3866,(R (R (R Z7739 u35 35) u99 99) u123 123),Z263⟩,⟨(R u21 Z1160 21),Z5061,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2003 u35 35) u55 55),Z5775,(R (R Z2003 u35 35) u55 55),(R (R Z2003 u35 35) u55 55)⟩,⟨Z3006,(R Z6787 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4211,Z403,Z403⟩,⟨Z1376,Z5172,Z1376,Z1376⟩,⟨(R Z2186 u74 74),(R Z6036 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7016 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4751,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5309,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z6298 u83 83),Z2338,Z2338⟩,⟨Z3467,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4904,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1751,Z5541,Z1751,Z1751⟩,⟨(R u112 Z2478 112),(R (R Z6570 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3684,(R (R Z7444 u35 35) u99 99),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3735,(R (R Z7531 u35 35) u99 99),(R u65 Z64 65)⟩,⟨Z989,Z4932,Z989,Z989⟩,⟨(R (R Z1868 u99 99) u116 116),Z5637,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u49 (R u21 Z2700 21) 49),(R Z6632 u116 116),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩⟩,⟨⟨Z298,Z3983,(R (R (R (R Z7785 u35 35) u99 99) u116 116) u123 123),Z298⟩,⟨(R u96 Z1242 96),Z5091,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5843,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3109,(R (R Z6849 u35 35) u99 99),Z3109,Z3109⟩⟩,⟨⟨Z519,Z4383,Z519,Z519⟩,⟨(R u32 Z1432 32),Z5207,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6108,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3339,Z7120,Z3339,Z3339⟩⟩,⟨⟨Z677,Z4785,Z677,Z677⟩,⟨(R u96 Z1600 96),Z5368,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R Z6378 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3525,(R (R Z7266 u74 74) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3797,(R (R (R Z7602 u35 35) u83 83) u99 99),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1037 u83 83) u116 116),Z4995,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1924,Z5694,Z1924,Z1924⟩,⟨(R u119 (R u115 Z2830 115) 119),(R Z6725 u116 116),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩⟩,⟨⟨Z340,Z4071,Z340,Z340⟩,⟨(R (R Z1305 u81 81) u121 121),Z5128,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2113,Z5879,Z2113,Z2113⟩,⟨(R Z3155 u117 117),Z6900,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z558,Z4523,Z558,Z558⟩,⟨(R u21 Z1486 21),Z5259,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2279 112),(R Z6180 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,(R (R Z7144 u35 35) u99 99),Z3412,Z3412⟩⟩,⟨⟨Z735,Z4820,Z735,Z735⟩,⟨(R u32 Z1640 32),Z5401,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2407 48),(R (R Z6428 u83 83) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3615,Z7345,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z191,Z3850,Z7705,Z191⟩,⟨(R Z1121 u54 54),Z5038,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1962 118),Z5745,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6764,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z360,Z4147,Z360,Z360⟩,⟨Z1351,Z5150,Z1351,Z1351⟩,⟨Z2159,(R (R Z5994 u35 35) u99 99),Z2159,Z2159⟩,⟨Z3207,(R (R Z6992 u35 35) u99 99),Z3207,Z3207⟩⟩,⟨⟨(R Z612 u74 74),Z4699,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1520 32),Z5285,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R Z6230 u74 74),Z2318,Z2318⟩,⟨Z3445,(R (R (R Z7193 u35 35) u74 74) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z767,Z4870,Z767,Z767⟩,⟨(R u96 Z1657 96),Z5430,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R (R Z6533 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3661,(R Z7375 u123 123),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3872,(R Z7748 u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨Z2018,Z5784,Z2018,Z2018⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6797 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z446 65),Z4227,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5177,Z1389,Z1389⟩,⟨Z2192,Z6044,Z2192,Z2192⟩,⟨Z3317,(R (R Z7047 u74 74) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z651,Z4758,Z651,Z651⟩,⟨(R u96 Z1559 96),Z5330,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z6310,Z2342,Z2342⟩,⟨Z3495,(R (R (R Z7239 u35 35) u74 74) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z883,Z4910,Z883,Z883⟩,⟨(R Z1760 u97 97),Z5548,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z6574 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3699,Z7452,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3760,(R (R (R Z7537 u35 35) u99 99) u123 123),(R u65 Z71 65)⟩,⟨Z998,Z4940,Z998,Z998⟩,⟨Z1879,Z5653,Z1879,Z1879⟩,⟨(R u118 Z2780 118),Z6650,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z309,Z3999,(R (R (R Z7796 u35 35) u99 99) u123 123),Z309⟩,⟨Z1250,Z5104,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z5852,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3119,(R (R Z6855 u35 35) u99 99),Z3119,Z3119⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4407,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5221,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z6120 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7126 u123 123),Z3372,Z3372⟩⟩,⟨⟨Z690,Z4792,Z690,Z690⟩,⟨(R u96 Z1604 96),Z5374,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),(R Z6396 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3553,(R (R Z7276 u74 74) u123 123),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z177,Z3826,(R Z7617 u83 83),Z177⟩,⟨(R Z1041 u116 116),Z5007,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1945 u54 54),Z5704,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z6739 u35 35) u99 99),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z346,Z4087,Z346,Z346⟩,⟨Z1314,Z5137,Z1314,Z1314⟩,⟨(R Z2131 u97 97),Z5960,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3165,Z6922,Z3165,Z3165⟩⟩,⟨⟨Z562,Z4551,Z562,Z562⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R Z6194 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3420,(R (R Z7161 u116 116) u123 123),Z3420,Z3420⟩⟩,⟨⟨Z739,Z4842,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5406,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z6494,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,Z7355,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3856,(R Z7712 u116 116),(R u65 Z225 65)⟩,⟨Z1138,Z5045,Z1138,Z1138⟩,⟨Z1968,Z5751,Z1968,Z1968⟩,⟨Z2985,(R (R Z6770 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨Z378,Z4171,Z378,Z378⟩,⟨(R Z1357 u74 74),Z5155,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2167,(R Z6005 u116 116),Z2167,Z2167⟩,⟨(R u119 Z3251 119),(R (R Z7001 u35 35) u99 99),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4734,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5294,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6254,Z2328,Z2328⟩,⟨Z3451,(R (R (R Z7206 u35 35) u74 74) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z773,Z4885,Z773,Z773⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2465 48),Z6538,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3671,(R (R Z7402 u35 35) u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z284,Z3876,(R Z7766 u123 123),Z284⟩,⟨(R u32 Z1210 32),Z5070,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z5788,Z2030,Z2030⟩,⟨Z3073,(R Z6808 u83 83),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),Z4243,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1409 u123 123),Z5183,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2205,Z6058,Z2205,Z2205⟩,⟨Z3321,Z7058,Z3321,Z3321⟩⟩,⟨⟨Z658,Z4763,Z658,Z658⟩,⟨Z1572,Z5338,Z1572,Z1572⟩,⟨Z2346,(R Z6328 u116 116),Z2346,Z2346⟩,⟨Z3501,(R (R Z7246 u74 74) u123 123),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4915,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨(R u112 Z2487 112),(R (R Z6590 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3706,(R (R Z7458 u35 35) u99 99),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R (R (R Z7492 u35 35) u83 83) u99 99),(R u65 Z20 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4921,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1843 u35 35),Z5585,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2647,(R (R Z6600 u35 35) u99 99),Z2647,Z2647⟩⟩,⟨⟨Z290,Z3881,(R (R (R Z7774 u35 35) u99 99) u123 123),Z290⟩,⟨(R u32 Z1221 32),Z5078,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z5833,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3099 u116 116) u123 123),(R (R Z6839 u35 35) u99 99),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z478,Z4299,Z478,Z478⟩,⟨(R u32 Z1414 32),Z5189,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,(R Z6080 u116 116),Z2219,Z2219⟩,⟨Z3326,(R Z7080 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z666,Z4773,Z666,Z666⟩,⟨(R u32 Z1577 32),Z5356,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z6348,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3512,(R (R (R Z7257 u35 35) u74 74) u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z139 u83 83) u99 99),Z3765,(R (R (R Z7588 u35 35) u83 83) u99 99),(R (R Z139 u83 83) u99 99)⟩,⟨Z1005,Z4960,Z1005,Z1005⟩,⟨Z1901,Z5662,Z1901,Z1901⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6706,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4027,(R Z7815 u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5110,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2079,Z5862,Z2079,Z2079⟩,⟨(R Z3131 u57 57),(R Z6867 u123 123),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨(R u96 Z1457 96),Z5234,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6142,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,(R Z7135 u123 123),Z3388,Z3388⟩⟩,⟨⟨Z706,Z4799,Z706,Z706⟩,⟨Z1624,Z5380,Z1624,Z1624⟩,⟨(R u112 Z2390 112),(R (R (R Z6415 u35 35) u83 83) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3564,(R Z7301 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z184,Z3831,Z7696,Z184⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5017,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1954,Z5714,Z1954,Z1954⟩,⟨(R u119 (R u118 Z2869 118) 119),(R (R Z6751 u74 74) u83 83),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z351,Z4111,Z351,Z351⟩,⟨Z1329,Z5142,Z1329,Z1329⟩,⟨Z2138,Z5970,Z2138,Z2138⟩,⟨(R Z3182 u54 54),(R (R (R Z6962 u35 35) u83 83) u99 99),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z579,Z4579,Z579,Z579⟩,⟨(R Z1513 u85 85),Z5270,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2305,(R Z6206 u74 74),Z2305,Z2305⟩,⟨Z3432,(R Z7178 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z746,Z4861,Z746,Z746⟩,⟨(R u96 Z1650 96),Z5414,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z6506,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3639,(R (R Z7362 u35 35) u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,Z3862,(R (R Z7734 u35 35) u99 99),Z247⟩,⟨Z1148,Z5057,Z1148,Z1148⟩,⟨(R (R Z1998 u35 35) u55 55),Z5770,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6780 u83 83),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z392,Z4199,Z392,Z392⟩,⟨Z1373,Z5166,Z1373,Z1373⟩,⟨Z2183,Z6030,Z2183,Z2183⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7008 u35 35) u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z634,Z4744,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5304,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z6284,Z2334,Z2334⟩,⟨Z3460,(R (R (R (R Z7218 u35 35) u74 74) u83 83) u99 99),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4900,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5531,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2475 112),Z6560,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3680,(R (R Z7435 u35 35) u99 99),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R (R Z7522 u35 35) u99 99),(R u65 Z28 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4929,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5602,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6624 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z295,Z3886,(R (R (R Z7780 u35 35) u99 99) u123 123),Z295⟩,⟨(R u96 Z1236 96),Z5083,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5840,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R Z6846 u123 123),Z3105,Z3105⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4335,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5202,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2238 u123 123),Z6098,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3333,(R Z7106 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z670,Z4778,Z670,Z670⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z6366 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3521,(R (R (R (R Z7263 u35 35) u74 74) u99 99) u123 123),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3773,(R (R (R Z7597 u35 35) u83 83) u99 99),Z160⟩,⟨Z1027,Z4981,Z1027,Z1027⟩,⟨(R (R Z1920 u97 97) u117 117),Z5671,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 Z2821 119),Z6717,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z334,Z4059,(R Z7822 u116 116),Z334⟩,⟨Z1286,Z5122,Z1286,Z1286⟩,⟨(R (R Z2108 u9 9) u57 57),Z5870,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3147,Z6890,Z3147,Z3147⟩⟩,⟨⟨Z555,Z4511,Z555,Z555⟩,⟨(R u21 Z1483 21),Z5250,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2273 112),(R Z6174 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3395,(R (R (R Z7139 u35 35) u99 99) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z721,Z4816,Z721,Z721⟩,⟨(R u32 Z1633 32),Z5395,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),(R Z6424 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3591,(R (R (R Z7323 u35 35) u83 83) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z188,Z3847,(R (R Z7702 u35 35) u99 99),Z188⟩,⟨Z1095,Z5030,Z1095,Z1095⟩,⟨(R u118 Z1958 118),Z5733,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2959,(R (R Z6758 u74 74) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z356,Z4131,Z356,Z356⟩,⟨Z1340,Z5146,Z1340,Z1340⟩,⟨Z2151,(R Z5980 u83 83),Z2151,Z2151⟩,⟨(R u118 Z3193 118),(R Z6986 u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z591,Z4639,Z591,Z591⟩,⟨(R Z1517 u85 85),Z5274,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2314,(R Z6222 u74 74),Z2314,Z2314⟩,⟨Z3437,(R Z7185 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z761,Z4865,Z761,Z761⟩,⟨(R u96 Z1654 96),Z5422,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z6528 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3656,(R (R (R Z7368 u35 35) u99 99) u123 123),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z267,Z3868,(R (R Z7740 u35 35) u99 99),Z267⟩,⟨(R u119 Z1184 119),Z5062,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2006 119),Z5776,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3009,Z6790,Z3009,Z3009⟩⟩,⟨⟨Z404,Z4215,Z404,Z404⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨(R Z2187 u74 74),Z6038,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7042 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4752,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5311,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z6300 u83 83),Z2339,Z2339⟩,⟨Z3488,(R (R Z7224 u74 74) u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4905,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1753,Z5543,Z1753,Z1753⟩,⟨(R u112 Z2479 112),(R (R Z6571 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3686,(R Z7447 u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3756,(R (R Z7532 u35 35) u99 99),(R u65 Z65 65)⟩,⟨Z992,Z4935,Z992,Z992⟩,⟨(R (R Z1869 u99 99) u116 116),Z5649,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u118 Z2774 118),Z6642,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z299,Z3987,(R (R (R Z7786 u35 35) u99 99) u116 116),Z299⟩,⟨(R u96 Z1244 96),Z5096,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z5848,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3113,(R (R (R Z6850 u35 35) u99 99) u116 116),Z3113,Z3113⟩⟩,⟨⟨Z522,Z4387,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5211,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3341,Z7121,Z3341,Z3341⟩⟩,⟨⟨Z678,Z4788,Z678,Z678⟩,⟨(R u96 Z1601 96),Z5369,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R Z6380 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R Z7269 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z3799,(R (R (R (R Z7603 u35 35) u83 83) u99 99) u123 123),Z173⟩,⟨(R (R Z1038 u83 83) u116 116),Z5000,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1931,Z5695,Z1931,Z1931⟩,⟨(R u119 (R u115 Z2831 115) 119),Z6734,(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩⟩,⟨⟨Z342,Z4075,Z342,Z342⟩,⟨(R (R Z1306 u81 81) u121 121),Z5131,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2116,(R Z5887 u74 74),Z2116,Z2116⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z6907 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z559,Z4531,Z559,Z559⟩,⟨Z1489,Z5260,Z1489,Z1489⟩,⟨(R u112 Z2280 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩,⟨⟨Z736,Z4828,Z736,Z736⟩,⟨(R u32 Z1642 32),Z5402,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z6440 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3616,(R Z7347 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z192,Z3852,(R Z7706 u116 116),Z192⟩,⟨Z1133,Z5040,Z1133,Z1133⟩,⟨Z1963,Z5746,Z1963,Z1963⟩,⟨(R (R Z2970 u50 50) u57 57),Z6765,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z366,Z4155,Z366,Z366⟩,⟨(R Z1354 u74 74),Z5151,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2162,(R (R Z5996 u35 35) u99 99),Z2162,Z2162⟩,⟨Z3234,(R Z6995 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z613 u74 74),Z4711,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1521 32),Z5287,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z6238,Z2319,Z2319⟩,⟨Z3446,(R Z7199 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z768,Z4876,Z768,Z768⟩,⟨(R u96 Z1658 96),Z5459,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R (R Z6534 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3665,Z7380,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z276,Z3873,Z7751,Z276⟩,⟨(R u32 Z1203 32),Z5067,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2019 119),Z5785,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3052,Z6799,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),Z4231,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z5179,Z1398,Z1398⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨Z3318,(R Z7050 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z652,Z4760,Z652,Z652⟩,⟨(R u96 Z1560 96),Z5333,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,(R (R Z6314 u35 35) u99 99),Z2343,Z2343⟩,⟨Z3496,(R Z7241 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4911,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5559,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3701,(R (R Z7453 u35 35) u99 99),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3761,(R (R Z7538 u35 35) u99 99),(R Z87 u74 74)⟩,⟨Z999,Z4941,Z999,Z999⟩,⟨(R Z1894 u5 5),Z5657,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6662 u116 116),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z310,Z4007,(R Z7797 u116 116),Z310⟩,⟨Z1254,Z5105,Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z5857,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3120,Z6856,Z3120,Z3120⟩⟩,⟨⟨Z539,Z4411,Z539,Z539⟩,⟨(R u96 Z1450 96),Z5224,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6130,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3375,(R (R Z7128 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z693,Z4793,Z693,Z693⟩,⟨(R u96 Z1605 96),Z5375,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),(R Z6408 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3555,(R (R (R Z7281 u74 74) u116 116) u123 123),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z179,Z3827,(R (R Z7688 u35 35) u99 99),Z179⟩,⟨(R u21 Z1046 21),Z5013,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1948 u54 54),Z5706,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2840,(R Z6742 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z347,Z4091,Z347,Z347⟩,⟨Z1315,Z5138,Z1315,Z1315⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z5962 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3177,(R (R Z6923 u35 35) u99 99),Z3177,Z3177⟩⟩,⟨⟨Z563,Z4559,Z563,Z563⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨(R u112 Z2287 112),(R Z6196 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3422,Z7171,Z3422,Z3422⟩⟩,⟨⟨Z740,Z4848,Z740,Z740⟩,⟨(R u96 Z1646 96),Z5407,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R (R Z6498 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3620,(R Z7356 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3857,Z7715,(R u65 Z227 65)⟩,⟨(R u118 Z1139 118),Z5046,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1969 118),Z5752,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2988,Z6772,Z2988,Z2988⟩⟩,⟨⟨Z379,Z4175,Z379,Z379⟩,⟨(R Z1358 u74 74),Z5156,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2168,(R Z6008 u116 116),Z2168,Z2168⟩,⟨(R u119 Z3252 119),(R (R Z7002 u35 35) u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z618,Z4735,Z618,Z618⟩,⟨(R u32 Z1532 32),Z5297,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R (R Z6258 u35 35) u99 99),Z2329,Z2329⟩,⟨Z3452,(R Z7208 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z774,Z4887,Z774,Z774⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6542,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,Z7404,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z286,Z3877,(R Z7768 u123 123),Z286⟩,⟨(R u32 Z1215 32),Z5071,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z5800,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3075,(R (R (R Z6809 u35 35) u83 83) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R Z455 u74 74),Z4251,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1410 u83 83) u123 123),Z5184,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2208,Z6062,Z2208,Z2208⟩,⟨Z3322,(R (R Z7059 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z659,Z4764,Z659,Z659⟩,⟨(R u32 Z1573 32),Z5339,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨Z3503,(R (R (R Z7248 u35 35) u74 74) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z920,Z4916,Z920,Z920⟩,⟨Z1832,Z5577,Z1832,Z1832⟩,⟨(R u49 Z2500 49),(R (R Z6592 u35 35) u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3707,(R (R (R Z7459 u35 35) u99 99) u123 123),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7493 u83 83),(R u65 Z21 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4923,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1844,Z5586,Z1844,Z1844⟩,⟨Z2648,Z6602,Z2648,Z2648⟩⟩,⟨⟨Z291,Z3883,(R (R Z7775 u35 35) u99 99),Z291⟩,⟨(R u96 Z1229 96),Z5080,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z5834,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3100 u116 116) u123 123),Z6840,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4303,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5192,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6090,Z2228,Z2228⟩,⟨Z3327,Z7081,Z3327,Z3327⟩⟩,⟨⟨Z667,Z4774,Z667,Z667⟩,⟨(R u32 Z1578 32),Z5357,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R Z6350 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3515,(R (R (R Z7258 u35 35) u74 74) u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7590 u83 83),Z141⟩,⟨Z1008,Z4969,Z1008,Z1008⟩,⟨Z1906,Z5666,Z1906,Z1906⟩,⟨(R u119 (R u115 Z2818 115) 119),Z6708,(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩⟩,⟨⟨Z329,Z4039,(R Z7817 u123 123),Z329⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5112,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨Z3134,(R Z6873 u116 116),Z3134,Z3134⟩⟩,⟨⟨Z548,Z4459,Z548,Z548⟩,⟨(R u96 Z1458 96),Z5236,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z6148 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,Z7136,Z3392,Z3392⟩⟩,⟨⟨(R Z718 u74 74),Z4805,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1628 32),Z5381,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,(R (R (R Z6416 u35 35) u83 83) u99 99),Z2401,Z2401⟩,⟨Z3572,Z7310,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z185,Z3832,(R (R Z7697 u35 35) u99 99),Z185⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5019,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1955,Z5718,Z1955,Z1955⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R (R Z6755 u35 35) u74 74) u99 99),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z352,Z4115,Z352,Z352⟩,⟨Z1335,Z5143,Z1335,Z1335⟩,⟨Z2144,Z5974,Z2144,Z2144⟩,⟨(R Z3184 u54 54),(R Z6970 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z580,Z4611,Z580,Z580⟩,⟨(R Z1514 u85 85),Z5271,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2311,(R Z6208 u74 74),Z2311,Z2311⟩,⟨Z3433,(R (R (R Z7179 u35 35) u74 74) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z747,Z4862,Z747,Z747⟩,⟨(R u96 Z1651 96),Z5415,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z6512 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3641,(R (R Z7363 u35 35) u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z261,Z3863,(R (R (R Z7735 u35 35) u99 99) u116 116),Z261⟩,⟨(R u21 Z1149 21),Z5058,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1999 u35 35),Z5771,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6783,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z400,Z4203,Z400,Z400⟩,⟨Z1374,Z5167,Z1374,Z1374⟩,⟨(R Z2184 u74 74),Z6032,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7013,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4745,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5305,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6288 u123 123),Z2335,Z2335⟩,⟨Z3462,(R (R Z7219 u74 74) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4902,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5537,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2476 112),Z6566,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3682,(R Z7438 u116 116),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3726,(R Z7525 u116 116),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4930,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1866 u99 99),Z5603,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u49 Z2698 49),Z6626,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z296,Z3975,(R (R Z7781 u35 35) u99 99),Z296⟩,⟨(R u96 Z1238 96),Z5086,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5841,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3107,Z6847,Z3107,Z3107⟩⟩,⟨⟨Z512,Z4339,Z512,Z512⟩,⟨(R u32 Z1430 32),Z5205,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6102 u74 74),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3335,Z7118,Z3335,Z3335⟩⟩,⟨⟨Z671,Z4779,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5363,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R (R Z6368 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3522,(R (R (R Z7264 u35 35) u74 74) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,Z3774,(R (R (R Z7598 u35 35) u83 83) u99 99),Z161⟩,⟨Z1029,Z4992,Z1029,Z1029⟩,⟨(R (R Z1922 u97 97) u117 117),Z5687,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u119 Z2822 119),(R Z6718 u83 83),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z335,Z4063,Z7831,Z335⟩,⟨(R (R Z1302 u81 81) u121 121),Z5126,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5871,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6892 u35 35) u99 99),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z556,Z4515,Z556,Z556⟩,⟨(R u21 Z1484 21),Z5256,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2274 112),(R Z6176 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3397,(R (R Z7142 u35 35) u99 99),Z3397,Z3397⟩⟩,⟨⟨(R Z723 u74 74),Z4817,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),Z5396,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R (R Z6425 u83 83) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,Z7343,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,Z3848,(R (R (R Z7703 u35 35) u99 99) u123 123),Z189⟩,⟨(R u21 Z1101 21),Z5032,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z5743,Z1959,Z1959⟩,⟨Z2962,(R (R Z6762 u74 74) u123 123),Z2962,Z2962⟩⟩,⟨⟨Z357,Z4135,Z357,Z357⟩,⟨Z1342,Z5147,Z1342,Z1342⟩,⟨Z2156,Z5988,Z2156,Z2156⟩,⟨(R u118 Z3201 118),(R Z6990 u123 123),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z599,Z4659,Z599,Z599⟩,⟨(R Z1518 u85 85),Z5277,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2315,(R Z6224 u74 74),Z2315,Z2315⟩,⟨Z3439,(R (R Z7186 u74 74) u123 123),Z3439,Z3439⟩⟩,⟨⟨Z762,Z4866,Z762,Z762⟩,⟨(R u96 Z1655 96),Z5424,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6530,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3658,(R (R Z7369 u35 35) u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3870,Z7741,(R (R Z268 u2 2) u5 5)⟩,⟨(R u119 Z1194 119),Z5064,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2007,Z5777,Z2007,Z2007⟩,⟨Z3018,(R Z6791 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z405,Z4219,Z405,Z405⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨(R Z2188 u74 74),Z6040,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7043 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z645,Z4754,Z645,Z645⟩,⟨(R u96 Z1557 96),Z5312,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6306,Z2340,Z2340⟩,⟨Z3489,(R (R Z7226 u74 74) u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4907,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1756,Z5544,Z1756,Z1756⟩,⟨(R u112 Z2480 112),(R (R Z6572 u35 35) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3688,Z7450,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3758,(R (R (R Z7533 u35 35) u99 99) u116 116),(R u65 Z67 65)⟩,⟨Z993,Z4936,Z993,Z993⟩,⟨(R Z1870 u116 116),Z5651,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u118 Z2775 118),Z6644,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z300,Z3991,(R (R (R Z7794 u35 35) u99 99) u123 123),Z300⟩,⟨(R u96 Z1245 96),Z5097,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5849,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3114,(R (R Z6853 u35 35) u99 99),Z3114,Z3114⟩⟩,⟨⟨Z531,Z4391,Z531,Z531⟩,⟨(R u96 Z1444 96),Z5213,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6112,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,(R Z7122 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4789,Z679,Z679⟩,⟨(R u96 Z1602 96),Z5370,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z6390,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3531,(R (R Z7270 u74 74) u123 123),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z174,Z3800,(R (R (R Z7604 u35 35) u83 83) u99 99),Z174⟩,⟨(R (R Z1039 u83 83) u116 116),Z5001,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨(R u119 (R u115 Z2832 115) 119),(R Z6735 u83 83),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩⟩,⟨⟨Z343,Z4079,Z343,Z343⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2122,Z5954,Z2122,Z2122⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z6908 u35 35) u74 74) u99 99),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z560,Z4535,Z560,Z560⟩,⟨Z1498,Z5261,Z1498,Z1498⟩,⟨(R u112 Z2281 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3417,(R Z7150 u123 123),Z3417,Z3417⟩⟩,⟨⟨Z737,Z4837,Z737,Z737⟩,⟨(R u96 Z1643 96),Z5404,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3617,(R (R Z7353 u35 35) u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z193,Z3854,(R Z7710 u123 123),Z193⟩,⟨(R u118 Z1134 118),Z5041,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),Z5747,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6766 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z375,Z4159,Z375,Z375⟩,⟨Z1355,Z5152,Z1355,Z1355⟩,⟨Z2164,Z5998,Z2164,Z2164⟩,⟨(R Z3235 u55 55),Z6998,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z614 u74 74),Z4727,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1522 32),Z5292,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6244 u83 83),Z2326,Z2326⟩,⟨Z3447,(R (R Z7200 u74 74) u123 123),Z3447,Z3447⟩⟩,⟨⟨Z771,Z4877,Z771,Z771⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2458 48),(R (R Z6535 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3668,(R (R Z7386 u116 116) u123 123),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z277,Z3874,(R Z7752 u123 123),Z277⟩,⟨(R u32 Z1206 32),Z5068,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2023 119),Z5786,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3054,(R Z6804 u123 123),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z449 65),Z4235,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u83 83),Z5181,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2201,Z6048,Z2201,Z2201⟩,⟨Z3319,(R Z7052 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z654,Z4761,Z654,Z654⟩,⟨(R u96 Z1561 96),Z5336,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,(R (R Z6316 u35 35) u99 99),Z2344,Z2344⟩,⟨Z3498,(R (R Z7242 u74 74) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4913,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5566,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R (R (R Z6578 u35 35) u99 99) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3703,(R (R Z7454 u35 35) u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3762,Z7549,(R u65 Z115 65)⟩,⟨Z1001,Z4944,Z1001,Z1001⟩,⟨(R Z1896 u5 5),Z5658,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6664 u116 116),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z320,Z4011,Z7800,Z320⟩,⟨Z1255,Z5106,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z5858,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,Z6860,Z3121,Z3121⟩⟩,⟨⟨Z541,Z4423,Z541,Z541⟩,⟨(R u96 Z1451 96),Z5225,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R Z6134 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,Z7129,Z3378,Z3378⟩⟩,⟨⟨Z694,Z4796,Z694,Z694⟩,⟨(R u96 Z1606 96),Z5376,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z6410 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3559,Z7296,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z181,Z3828,Z7689,Z181⟩,⟨(R u21 Z1051 21),Z5014,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1950 u54 54),Z5707,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6746 u123 123),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z348,Z4095,Z348,Z348⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z5964 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z3179 u54 54),(R Z6926 u116 116),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z564,Z4563,Z564,Z564⟩,⟨Z1505,Z5266,Z1505,Z1505⟩,⟨Z2292,(R (R (R Z6198 u35 35) u74 74) u99 99),Z2292,Z2292⟩,⟨Z3424,(R Z7174 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z741,Z4852,Z741,Z741⟩,⟨(R u96 Z1647 96),Z5409,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R (R Z6500 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3632,Z7359,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R Z7720 u116 116),(R u65 Z231 65)⟩,⟨(R u118 Z1140 118),Z5052,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),Z5761,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2991,(R Z6773 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z380,Z4179,Z380,Z380⟩,⟨(R Z1359 u74 74),Z5158,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨(R Z3260 u123 123),(R (R (R Z7003 u35 35) u99 99) u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z621,Z4737,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5301,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,(R (R Z6260 u35 35) u99 99),Z2331,Z2331⟩,⟨Z3454,(R (R Z7209 u74 74) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z775,Z4888,Z775,Z775⟩,⟨Z1723,Z5520,Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R Z6546 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3674,(R (R (R Z7414 u35 35) u83 83) u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z287,Z3878,(R (R Z7769 u35 35) u99 99),Z287⟩,⟨(R u32 Z1216 32),Z5072,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z5816,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3077,(R Z6811 u83 83),Z3077,Z3077⟩⟩,⟨⟨Z471,Z4263,Z471,Z471⟩,⟨(R (R Z1411 u83 83) u123 123),Z5185,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2211 u35 35),Z6064,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3323,Z7060,Z3323,Z3323⟩⟩,⟨⟨Z660,Z4766,Z660,Z660⟩,⟨(R u32 Z1574 32),Z5342,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z6340,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3505,(R Z7249 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z923,Z4917,Z923,Z923⟩,⟨Z1834,Z5581,Z1834,Z1834⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R Z6594 u35 35) u99 99) u123 123),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3708,(R (R Z7460 u35 35) u99 99),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29025 ok29025)
