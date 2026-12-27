import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s17993 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 725164211931660302) (lf 1155209) (lf 1155209)) (node (lf 3959873587) (lf 108856349179946) (lf 3959873587) (lf 3959873587)) (lf 8523604055) (lf 7526983229984559317008)) (node (node (lf 82209907429036952849055752) (lf 2105386) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 499769) (lf 68727060930637) (lf 6862972507520915324956)) (node (node (lf 33537051025421) (lf 8781713103371979554824) (lf 33537051025421) (lf 33537051025421)) (lf 129207314800843) (lf 15503909047) (lf 9298140884738121613342)) (node (node (lf 89464347826477860678565896) (lf 107762206408726) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1786070) (lf 3506477) (lf 9371864826031473524794))) (node (node (node (lf 39584029343753) (lf 747686058761961492) (lf 39584029343753) (lf 39584029343753)) (node (lf 3825655833) (lf 13556596778) (lf 3825655833) (lf 3825655833)) (lf 1056857) (lf 9371864802941729341456)) (node (node (lf 14295441557) (lf 1157554859894734918) (lf 14295441557) (lf 14295441557)) (lf 1450145) (lf 1135039063399415980) (lf 8043618171436002656284)) (node (node (lf 52228882915343) (lf 1071933684510441484) (lf 52228882915343) (lf 52228882915343)) (lf 130306960629963) (lf 14020102025498287898684) (lf 6862972516317008347180)) (node (node (lf 3892690987) (lf 108861986488346) (lf 3892690987) (lf 3892690987)) (lf 1761479) (lf 3424597) (lf 9372062994310682837068))) (node (node (node (lf 42334217805837) (lf 738678859909857306) (lf 42334217805837) (lf 42334217805837)) (node (lf 12752224443) (lf 1071965570347876402) (lf 12752224443) (lf 12752224443)) (lf 1917158) (lf 7379508360984463310872)) (node (node (lf 100066162573463) (lf 630578717441228808) (lf 100066162573463) (lf 100066162573463)) (lf 47834058006599) (lf 140203773485263) (lf 6862945487022662680606)) (node (node (lf 270353) (lf 90169483231246) (lf 270353) (lf 270353)) (lf 131405666967755) (lf 3416479) (lf 8043618181331607306286)) (node (node (lf 1433647) (lf 1044925280483164196) (lf 1433647) (lf 1433647)) (lf 14564368537) (lf 3408249) (lf 725157614459142152))) (node (node (node (lf 42884040736783) (lf 91270269976614) (lf 42884040736783) (lf 42884040736783)) (node (lf 12685058221) (lf 129755526299716) (lf 12685058221) (lf 12685058221)) (lf 65977744687144) (lf 7600770212876601507868)) (node (node (lf 50029859676187) (lf 74770146476040) (lf 50029859676187) (lf 50029859676187)) (lf 128106595147913) (lf 9445818464107209818288) (lf 7600896314765679738910)) (node (node (lf 3624206375) (lf 81367216242708) (lf 3624206375) (lf 3624206375)) (lf 5436448785) (lf 3490073) (lf 9372080992216517935150)) (node (node (lf 1071961176664227982) (lf 1062940778772709414) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6241820701) (lf 3441023) (lf 1157507577001721868)))) (node (node (node (node (lf 1220749) (lf 141296773971982) (lf 1220749) (lf 1220749)) (node (lf 31339638464533) (lf 130849266090026) (lf 31339638464533) (lf 31339638464533)) (lf 8523603999) (lf 6862963493724590800912)) (node (node (lf 7674566190327676371080) (lf 1318962) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96718788214909369626001440) (lf 68177238007884) (lf 8043564128240474112028)) (node (node (lf 85837127663781805736280076) (lf 78074720927756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 128657491869899) (lf 136354878636214) (lf 7600842277067709333544)) (node (node (lf 128105521160359) (lf 127553416003606) (lf 128105521160359) (lf 128105521160359)) (lf 12544200349672429617172) (lf 3375425) (lf 8855419042361449857082))) (node (node (node (lf 11342585993) (lf 1157532866306408468) (lf 11342585993) (lf 11342585993)) (node (lf 3825541145) (lf 1071986461069115434) (lf 3825541145) (lf 3825541145)) (lf 2105567) (lf 6862891440528599253016)) (node (node (lf 954862087519273109) (lf 1044946175029739594) (lf 954862087519273109) (lf 954862087519273109)) (lf 1613893) (lf 69826572574799) (lf 9371783744745506291740)) (node (node (lf 86440483642843358226989070) (lf 1044912086343630860) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 8117504253868195217548) (lf 1720445434923302974) (lf 7379535393577343860780)) (node (node (lf 59926403964941) (lf 129752707727386) (lf 59926403964941) (lf 59926403964941)) (lf 5973401625) (lf 3408225) (lf 9372026969911710318676))) (node (node (node (lf 13758505101) (lf 882794047985975322) (lf 13758505101) (lf 13758505101)) (node (lf 12752216218) (lf 1071967769371164722) (lf 12752216218) (lf 12752216218)) (lf 15638257831) (lf 8043618169236979400728)) (node (node (lf 117659959279767) (lf 6124985639985762959368) (lf 117659959279767) (lf 117659959279767)) (lf 5772001351) (lf 140203773255855) (lf 8043555122140730982430)) (node (node (lf 1319057) (lf 882783596854001678) (lf 1319057) (lf 1319057)) (lf 122609439694991) (lf 3547567) (lf 8855337970971087274030)) (node (node (lf 61026049810447) (lf 8781541981979301953572) (lf 61026049810447) (lf 61026049810447)) (lf 1558297154291458074) (lf 3506553) (lf 88519813185544))) (node (node (node (lf 927837191354318991) (lf 1157555957258895398) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341791) (lf 129755660517446) (lf 4228341791) (lf 4228341791)) (lf 132506789159081) (lf 8855148809891132719132)) (node (node (lf 49480036745243) (lf 882780298319118344) (lf 49480036745243) (lf 49480036745243)) (lf 8560262142083443769540) (lf 16980582581) (lf 8855274911780210950174)) (node (node (lf 127005875364007) (lf 107762072190996) (lf 127005875364007) (lf 127005875364007)) (lf 14027448525) (lf 3440925) (lf 9372026952319524274228)) (node (node (lf 3288670225) (lf 8707745999584586399782) (lf 3288670225) (lf 3288670225)) (lf 14832853205) (lf 5829855753602429288464) (lf 747686058225090572)))) (node (node (node (node (lf 1613973) (lf 1062938032275816462) (lf 1613973) (lf 1613973)) (node (lf 1499191) (lf 1062957271447273514) (lf 1499191) (lf 1499191)) (lf 14967038159) (lf 7600842263873569800208)) (node (node (lf 29139004497941) (lf 1157554859760517188) (lf 29139004497941) (lf 29139004497941)) (lf 1564833) (lf 132507057873069) (lf 8043591149838238384156)) (node (node (lf 8117414157133615939732) (lf 747674506776330252) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 59928551710733) (lf 13872528070709319761976) (lf 9371765736944066543656)) (node (node (lf 8560118009301034123428) (lf 91269800181786) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1745093) (lf 3506497) (lf 9372026955618059157562))) (node (node (node (lf 110511187435657) (lf 1157554856539291668) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639129) (lf 909834881834975282) (lf 12416639129) (lf 12416639129)) (lf 1810593) (lf 6862900447727854010392)) (node (node (lf 47832447049751) (lf 1157554862176436328) (lf 47832447049751) (lf 47832447049751)) (lf 5100863557) (lf 61580100878382) (lf 8043708243428550230044)) (node (node (lf 87421577519247) (lf 107761535320076) (lf 87421577519247) (lf 87421577519247)) (lf 52232104534087) (lf 1056895) (lf 8855364991469339918380)) (node (node (lf 90673421238059478307602444) (lf 91270471270436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8120901705) (lf 3514795) (lf 9372081028500401651824))) (node (node (node (lf 112711552966797) (lf 17248239642) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107771) (lf 15570108466) (lf 8389107771) (lf 8389107771)) (lf 1892551) (lf 9371864807339775852568)) (node (node (lf 84628054252200188107210760) (lf 693629112224530440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 126458200178887) (lf 1974385) (lf 6862999530218191224862)) (node (node (lf 2953117733) (lf 111060204470286) (lf 2953117733) (lf 2953117733)) (lf 8781650092566125297862) (lf 3440913) (lf 8855364992568851546158)) (node (node (lf 97318524477583) (lf 129753378816036) (lf 97318524477583) (lf 97318524477583)) (lf 14967070875) (lf 3416479) (lf 1044923633363648520))) (node (node (node (lf 26939175854093) (lf 17247387690) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228243487) (lf 130855440597066) (lf 4228243487) (lf 4228243487)) (lf 1080992019110232232) (lf 6862945485923151052828)) (node (node (lf 119857371906203) (lf 1071931485487251464) (lf 119857371906203) (lf 119857371906203)) (lf 8560262142083443769480) (lf 16913465524) (lf 8043681222930297585694)) (node (node (lf 126456052433063) (lf 129752305074196) (lf 126456052433063) (lf 126456052433063)) (lf 16174948557) (lf 3408159) (lf 8855364996966898057270)) (node (node (lf 16174686383) (lf 8781559997477323096102) (lf 16174686383) (lf 16174686383)) (lf 14832804045) (lf 6862891436130552741904) (lf 891801246301208588)))) (node (node (node (node (lf 22541666230281) (lf 725162013311025172) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819292327) (lf 1062958370958917674) (lf 12819292327) (lf 12819292327)) (lf 778321) (lf 7822320286348798918672)) (node (node (lf 28589181566997) (lf 17248583748) (lf 28589181566997) (lf 28589181566997)) (lf 2105533) (lf 139104396091565) (lf 9371765730346996776988)) (node (node (lf 17044242358287) (lf 76969169731596) (lf 17044242358287) (lf 17044242358287)) (lf 114912724082885) (lf 1711438235534458972) (lf 9371864816135868874792)) (node (node (lf 8560118009301034107016) (lf 10335109146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1777879) (lf 3457357) (lf 9371873840927309676616))) (node (node (node (lf 1155085) (lf 882794047717539862) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 13153894450) (lf 34638576115755) (lf 34638576115755)) (lf 2105553) (lf 6641602569237720039448)) (node (node (lf 47282624118807) (lf 15839010924) (lf 47282624118807) (lf 47282624118807)) (lf 14295834821) (lf 132507192058031) (lf 9150566931048665137180)) (node (node (lf 1318945) (lf 129751768203276) (lf 1318945) (lf 1318945)) (lf 61028197556239) (lf 2105599) (lf 7379508373079091216430)) (node (node (lf 1062946280693858444) (lf 1044925280483098660) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14564384969) (lf 3457393) (lf 88521021857818))) (node (node (node (lf 43432789811215) (lf 1157552658589745188) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094009373) (lf 108864805060676) (lf 4094009373) (lf 4094009373)) (lf 66528037642313) (lf 6641539521041959993372)) (node (node (lf 7969822190145161576584) (lf 90169080578056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 40136939708425) (lf 111225898279995991998988336) (lf 8043600158137004769310)) (node (node (lf 12148088997) (lf 130851414065166) (lf 12148088997) (lf 12148088997)) (lf 5436465225) (lf 3375385) (lf 9371927869829187059758)) (node (node (lf 1071961176731410598) (lf 11140415526) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6241869901) (lf 3539325) (lf 725157614727577612))) (node (node (node (lf 26939175837705) (lf 141300800765994) (lf 26939175837705) (lf 26939175837705)) (lf 17114325175) (lf 15906726091) (lf 6862963500321660567580)) (node (node (lf 1286173) (lf 108860778528776) (lf 1286173) (lf 1286173)) (lf 6040420427) (lf 17114800343) (lf 8043735266125826129950)) (node (node (lf 31338833174537) (lf 882787994900512790) (lf 31338833174537) (lf 31338833174537)) (lf 14698602709) (lf 3408169) (lf 9372062982216054931510)) (node (node (lf 16174686377) (lf 8781713119864653971494) (lf 16174686377) (lf 16174686377)) (lf 6376087639) (lf 6198817656675055681552) (lf 1071945231396356108))))) (node (node (node (node (node (lf 1220745) (lf 738678859104550926) (lf 1220745) (lf 1220745)) (node (lf 31889461510195) (lf 111055640870954) (lf 31889461510195) (lf 31889461510195)) (lf 6376054815) (lf 8043492064049366286352)) (node (node (lf 79724190736521) (lf 107762944606258) (lf 79724190736521) (lf 79724190736521)) (lf 499761) (lf 68727060930605) (lf 7379481341585722294300)) (node (node (lf 51129237069837) (lf 129751499767816) (lf 51129237069837) (lf 51129237069837)) (lf 119860593524939) (lf 139654621610198) (lf 9371927861033094037534)) (node (node (lf 92919941079177) (lf 7453376400973216923670) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 3408175) (lf 8043708259921224646714))) (node (node (node (lf 39585103085577) (lf 1157516373631746068) (lf 39585103085577) (lf 39585103085577)) (node (lf 8120639543) (lf 1062977062656868394) (lf 8120639543) (lf 8120639543)) (lf 729121) (lf 9372026932528314974224)) (node (node (lf 117110136316053) (lf 1071965573770756166) (lf 117110136316053) (lf 117110136316053)) (lf 2105521) (lf 1080994218401956012) (lf 8855274910680699322396)) (node (node (lf 52231030431771) (lf 9395585036) (lf 52231030431771) (lf 52231030431771)) (lf 121509793849485) (lf 16980484317) (lf 7527055302971760164908)) (node (node (lf 1417261) (lf 111061009776666) (lf 1417261) (lf 1417261)) (lf 14430036119) (lf 3539285) (lf 9372081008709192351820))) (node (node (node (lf 41784394776589) (lf 747686059164614682) (lf 41784394776589) (lf 41784394776589)) (node (lf 104466222637210) (lf 13288128562) (lf 104466222637210) (lf 104466222637210)) (lf 16040927463) (lf 7379517368183718068248)) (node (node (lf 117658348617879) (lf 630578717978099720) (lf 117658348617879) (lf 117658348617879)) (lf 47284235075655) (lf 140203773485231) (lf 7379454321087469649950)) (node (node (lf 1319071) (lf 91268994875406) (lf 1319071) (lf 1319071)) (lf 114912858300559) (lf 3449251) (lf 8855274920576303972398)) (node (node (lf 26941189349415) (lf 1062939679261081636) (lf 26941189349415) (lf 26941189349415)) (lf 16711884953) (lf 3424633) (lf 725160912994074632))) (node (node (node (lf 95668115996815) (lf 141298384584742) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091061) (lf 130855037943876) (lf 16980091061) (lf 16980091061)) (lf 128108608430249) (lf 7822131141761518780444)) (node (node (lf 50031738724379) (lf 882780298319052808) (lf 50031738724379) (lf 50031738724379)) (lf 128107132035269) (lf 9445818464106941382832) (lf 7822257243650597011486)) (node (node (lf 3624255527) (lf 1071938082556952596) (lf 3624255527) (lf 3624255527)) (lf 7583965257) (lf 3522841) (lf 9371765743541136310324)) (node (node (lf 3288719377) (lf 1071947978161668134) (lf 3288719377) (lf 3288719377)) (lf 8389369933) (lf 3506559) (lf 725164211797442572)))) (node (node (node (node (lf 1351821) (lf 88520215904270) (lf 1351821) (lf 1351821)) (node (lf 11363464596172608667668) (lf 409642) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14967070935) (lf 7600833256674315042832)) (node (node (lf 7674638256168252850316) (lf 2105394) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564861) (lf 61579966644268) (lf 8855220867485170778140)) (node (node (lf 85837127663781805736230924) (lf 84671790792716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1679437) (lf 139653413519542) (lf 8855220874082240544808)) (node (node (lf 128104447402121) (lf 129752439291926) (lf 128104447402121) (lf 128104447402121)) (lf 1777877) (lf 3408193) (lf 9150566947541339553850))) (node (node (node (lf 11342651529) (lf 909815645347594260) (lf 11342651529) (lf 11342651529)) (node (lf 8120639529) (lf 15838576682) (lf 8120639529) (lf 8120639529)) (lf 1826977) (lf 7379400274593406222360)) (node (node (lf 1237015) (lf 1157552661139882058) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 69826572574767) (lf 8043681221830785957916)) (node (node (lf 86441664369572614550798358) (lf 1062926485121548300) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8707854109071898132620) (lf 14093889002892771967038) (lf 7527109346167288709164)) (node (node (lf 26941055082509) (lf 130852219371546) (lf 26941055082509) (lf 26941055082509)) (lf 5973385289) (lf 3440993) (lf 9372026971011221946454))) (node (node (node (lf 95118293082253) (lf 1044923634571608090) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124085) (lf 13556596786) (lf 4094124085) (lf 4094124085)) (lf 1958119) (lf 7822320290746845429784)) (node (node (lf 13745439023113) (lf 8707529810309797806088) (lf 13745439023113) (lf 13745439023113)) (lf 118211393167559) (lf 9372026984762366017742) (lf 6715398556030482104350)) (node (node (lf 1351717) (lf 9529868302) (lf 1351717) (lf 1351717)) (lf 131405532717199) (lf 3383707) (lf 9150485876150976970798)) (node (node (lf 61026049777679) (lf 108862657576996) (lf 61026049777679) (lf 61026049777679)) (lf 14832853195) (lf 3539321) (lf 882794046778015752))) (node (node (node (lf 113261375897743) (lf 11141390374) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341883) (lf 130855172161606) (lf 8523341883) (lf 8523341883)) (lf 136904835670185) (lf 9150296715071022415900)) (node (node (lf 49481915793435) (lf 909801896485994504) (lf 49481915793435) (lf 49481915793435)) (lf 7969930299079227113608) (lf 16711852213) (lf 9150422816960100646942)) (node (node (lf 100067236446375) (lf 108861583835156) (lf 100067236446375) (lf 100067236446375)) (lf 14027448521) (lf 3473693) (lf 8043618185729653817398)) (node (node (lf 7583703081) (lf 8781532975879558823974) (lf 7583703081) (lf 7583703081)) (lf 14832853197) (lf 7379382255796850196496) (lf 88520081621004)))) (node (node (node (node (lf 1613989) (lf 1071945231530573838) (lf 1613989) (lf 1613989)) (node (lf 31339772796967) (lf 1071964470836232234) (lf 31339772796967) (lf 31339772796967)) (lf 17114587351) (lf 7379508356586416799760)) (node (node (lf 46731190542357) (lf 13153894433) (lf 46731190542357) (lf 46731190542357)) (lf 2105535) (lf 139104127639725) (lf 6863008536317934354460)) (node (node (lf 8117414157133615939724) (lf 747674507313201164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 59928551661581) (lf 13872528070709319761976) (lf 8043618178033072422952)) (node (node (lf 8560081976655523119240) (lf 1044919782924959770) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1745045) (lf 3522881) (lf 9371864833728054919240))) (node (node (node (lf 110512261177481) (lf 10805739540) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622809) (lf 1044942872669356082) (lf 16711622809) (lf 16711622809)) (lf 1777873) (lf 7379409281792660979736)) (node (node (lf 29688827412503) (lf 1157555961688080488) (lf 29688827412503) (lf 29688827412503)) (lf 5637734469) (lf 69276682272814) (lf 8043735265026314502172)) (node (node (lf 122606218043535) (lf 108861046964236) (lf 122606218043535) (lf 122606218043535)) (lf 61028197556295) (lf 1056893) (lf 9371873825534146887724)) (node (node (lf 130303739076749) (lf 90163309264932) (lf 130303739076749) (lf 130303739076749)) (lf 5973286937) (lf 3539297) (lf 88520082333708))) (node (node (node (lf 918828892453732493) (lf 90170758348836) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074925) (lf 1071986461069115442) (lf 4094074925) (lf 4094074925)) (lf 1892519) (lf 9372026936926361485336)) (node (node (lf 84628054252200188107194376) (lf 84671522357256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1646665) (lf 62129856946281) (lf 7379508364282998194206)) (node (node (lf 3489988645) (lf 8707908115977032499214) (lf 3489988645) (lf 3489988645)) (lf 8191291231262545068174) (lf 3457297) (lf 9150512897748741242926)) (node (node (lf 105015105872015) (lf 130852890460196) (lf 105015105872015) (lf 105015105872015)) (lf 14698504347) (lf 3441021) (lf 1157554855733985288))) (node (node (node (lf 44531361898509) (lf 108862456250410) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341871) (lf 129757942218856) (lf 8523341871) (lf 8523341871)) (lf 1117020816129196200) (lf 7379454319987958022172)) (node (node (lf 981886983952629915) (lf 9127215112) (lf 981886983952629915) (lf 981886983952629915)) (lf 8560262142083443753096) (lf 16644735156) (lf 7600977379558972555294)) (node (node (lf 1384489) (lf 90170020102166) (lf 1384489) (lf 1384489)) (lf 14027432081) (lf 3440927) (lf 9371873831031705026614)) (node (node (lf 11879686313) (lf 111061815083046) (lf 11879686313) (lf 11879686313)) (lf 16980353237) (lf 7379400270195359711248) (lf 1044923633632083980)))) (node (node (node (node (lf 40133852274697) (lf 725164212334313492) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292311) (lf 13288128554) (lf 12819292311) (lf 12819292311)) (lf 761945) (lf 7896107262643771342864)) (node (node (lf 46182978224149) (lf 909835987185123398) (lf 46182978224149) (lf 46182978224149)) (lf 1515697) (lf 132507057627309) (lf 7379535384781250838556)) (node (node (lf 34636696870935) (lf 891789696731267084) (lf 34636696870935) (lf 34636696870935)) (lf 130306155323595) (lf 1711438235534458940) (lf 8855364989270316662824)) (node (node (lf 31888924573739) (lf 1062934181702942746) (lf 31888924573739) (lf 31888924573739)) (lf 14564384919) (lf 3490125) (lf 9372026963314640552008))) (node (node (node (lf 24740957921293) (lf 1157554856673509398) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638576050203) (lf 909835981346619442) (lf 34638576050203) (lf 34638576050203)) (lf 1712289) (lf 7822194189957278826520)) (node (node (lf 100615985504407) (lf 17248911468) (lf 100615985504407) (lf 100615985504407)) (lf 14295867589) (lf 140203907735759) (lf 9298140883638609985564)) (node (node (lf 270367) (lf 130851279847436) (lf 270367) (lf 270367)) (lf 61028197523471) (lf 2105597) (lf 7600878309163263246382)) (node (node (lf 1062952877965025420) (lf 11006197796) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564384921) (lf 3482023) (lf 1319041))) (node (node (node (lf 43433863553039) (lf 1157554857613033508) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107757) (lf 111063828348996) (lf 8389107757) (lf 8389107757)) (lf 66528037642281) (lf 6862900449926877265948)) (node (node (lf 7969822190145161560200) (lf 747672307753074696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 57729259986953) (lf 111225898279995991730552880) (lf 9371765731446508404766)) (node (node (lf 1368103) (lf 82473304375316) (lf 1368103) (lf 1368103)) (lf 7583965263) (lf 3408153) (lf 9150666020136072118318)) (node (node (lf 1071953480082833550) (lf 882796790993535014) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 8389369947) (lf 3359103) (lf 725160913262510092))) (node (node (node (lf 82208726765350394861289480) (lf 141303082745898) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 516157) (lf 16040943819) (lf 7822194192156302082076)) (node (node (lf 15944730714125) (lf 111059801817096) (lf 15944730714125) (lf 15944730714125)) (lf 6040436811) (lf 17114800311) (lf 8043744273325080887326)) (node (node (lf 57727112241161) (lf 909809593067388950) (lf 57727112241161) (lf 57727112241161)) (lf 14631485652) (lf 3424553) (lf 9372080996614564446262)) (node (node (lf 32439284441139) (lf 129753513033766) (lf 32439284441139) (lf 32439284441139)) (lf 6376087631) (lf 6346391609265000529936) (lf 10805673996))))) (node (node (node (node (node (lf 1351817) (lf 747686058359308302) (lf 1351817) (lf 1351817)) (node (lf 1482805) (lf 127550328553514) (lf 1482805) (lf 1482805)) (lf 8523604047) (lf 7379454313390888255504)) (node (node (lf 114908697059469) (lf 108862456250418) (lf 114908697059469) (lf 114908697059469)) (lf 466993) (lf 62129722466349) (lf 7527055294175667142684)) (node (node (lf 85837127537679366701088780) (lf 130851011411976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 128656686547147) (lf 139654621610166) (lf 9372026940224896368670)) (node (node (lf 128104447402149) (lf 8781541974282720559126) (lf 128104447402149) (lf 128104447402149)) (lf 51132995510293) (lf 3506479) (lf 8855364999165921312826))) (node (node (node (lf 39585103151113) (lf 88520618491924) (lf 39585103151113) (lf 39585103151113)) (node (lf 3825639449) (lf 1071984262045827114) (lf 3825639449) (lf 3825639449)) (lf 1056849) (lf 5829873772398985314328)) (node (node (lf 14295474325) (lf 13288874054) (lf 14295474325) (lf 14295474325)) (lf 2105505) (lf 1135039063399170220) (lf 9150422815860589019164)) (node (node (lf 34636696838159) (lf 882782497342373900) (lf 34636696838159) (lf 34636696838159)) (lf 130305886871693) (lf 1153060608667254972) (lf 7822230229749414133804)) (node (node (lf 24741897609229) (lf 8707908122574102265882) (lf 24741897609229) (lf 24741897609229)) (lf 1761431) (lf 3391835) (lf 9150666037728258162766))) (node (node (node (lf 41784394874893) (lf 88521021145114) (lf 41784394874893) (lf 41784394874893)) (node (lf 104466222637210) (lf 1044946171204288562) (lf 104466222637210) (lf 104466222637210)) (lf 1908967) (lf 9371765728147973521432)) (node (node (lf 963870386419859607) (lf 76974940848136) (lf 963870386419859607) (lf 963870386419859607)) (lf 5235081287) (lf 140203773452495) (lf 8043537107742221467678)) (node (node (lf 1319069) (lf 1044913185855193102) (lf 1319069) (lf 1319069)) (lf 131405666967695) (lf 3482023) (lf 9371783754641110941742)) (node (node (lf 25841409253391) (lf 11006263332) (lf 25841409253391) (lf 25841409253391)) (lf 1794139) (lf 3449251) (lf 725164211529007112))) (node (node (node (lf 113260302041231) (lf 882796797234806822) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341815) (lf 111063962566726) (lf 4228341815) (lf 4228341815)) (lf 136905372803273) (lf 7895918118056491204636)) (node (node (lf 50031738740763) (lf 1044909887320309768) (lf 50031738740763) (lf 50031738740763)) (lf 128106595131529) (lf 9445818463007429755056) (lf 7896044219945569435678)) (node (node (lf 100617059377319) (lf 9932455956) (lf 100617059377319) (lf 100617059377319)) (lf 5436416017) (lf 3375389) (lf 8043618184630142189620)) (node (node (lf 3288702993) (lf 11140481062) (lf 3288702993) (lf 3288702993)) (lf 6241755165) (lf 3539327) (lf 738678858970333196)))) (node (node (node (node (lf 1613965) (lf 891801246435426318) (lf 1613965) (lf 1613965)) (node (lf 12148056213) (lf 891820483057057834) (lf 12148056213) (lf 12148056213)) (lf 14967070927) (lf 6715398548333900709904)) (node (node (lf 7674638256168252833928) (lf 1157533969039278148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564857) (lf 68177036410924) (lf 9371729701549977747484)) (node (node (lf 121506572230797) (lf 738667307521572876) (lf 121506572230797) (lf 121506572230797)) (lf 59928551710789) (lf 2039929) (lf 9150368779262130241576)) (node (node (lf 128104447385737) (lf 130851950936086) (lf 128104447385737) (lf 128104447385737)) (lf 14832804037) (lf 3440961) (lf 9298140900131284402234))) (node (node (node (lf 13490266249) (lf 1044923634168954900) (lf 13490266249) (lf 13490266249)) (node (lf 8120639513) (lf 15972810794) (lf 8120639513) (lf 8120639513)) (lf 1810641) (lf 8043483061248158040088)) (node (node (lf 30238650343447) (lf 13557309514) (lf 30238650343447) (lf 30238650343447)) (lf 46184589230149) (lf 62129856700463) (lf 8043699236229295472668)) (node (node (lf 86441664369572614550798350) (lf 1071933684510507020) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8707854109071898083468) (lf 1153061708313116862) (lf 8043618180232095678508)) (node (node (lf 59926403915789) (lf 747687700915863588) (lf 59926403915789) (lf 59926403915789)) (lf 8120901717) (lf 3473761) (lf 9372026973210245202010))) (node (node (node (lf 112711552868493) (lf 1071945232335880218) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 1062977062656868402) (lf 4094124077) (lf 4094124077)) (lf 16040911047) (lf 7896107267041817853976)) (node (node (lf 31337759301641) (lf 8781316786604770230280) (lf 31337759301641) (lf 31337759301641)) (lf 126457663258823) (lf 9372026984762366017710) (lf 6862972508620426952734)) (node (node (lf 29140078370853) (lf 107761669537806) (lf 29140078370853) (lf 29140078370853)) (lf 131405532684431) (lf 3375377) (lf 9371846805035894243374)) (node (node (lf 61027123585039) (lf 111061680865316) (lf 61027123585039) (lf 61027123585039)) (lf 14832853147) (lf 3375485) (lf 891801246032773128))) (node (node (node (lf 1187857) (lf 17248337958) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 127556905664586) (lf 4228309023) (lf 4228309023)) (lf 1117024664621465800) (lf 9297870667660967264284)) (node (node (lf 49481915809819) (lf 1044909887320375304) (lf 49481915809819) (lf 49481915809819)) (lf 8560226109437932765320) (lf 16980287669) (lf 9297996769550045495326)) (node (node (lf 126455515512999) (lf 111060607123476) (lf 126455515512999) (lf 126455515512999)) (lf 16174948559) (lf 3490077) (lf 9371846809433940754486)) (node (node (lf 7583703057) (lf 107763280150566) (lf 7583703057) (lf 7583703057)) (lf 16980353243) (lf 5829873768000938803216) (lf 88520081686540)))) (node (node (node (node (lf 882795696851353736) (lf 10805690382) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 30239992635415) (lf 13153894442) (lf 30239992635415) (lf 30239992635415)) (lf 778333) (lf 9371765723749927010320)) (node (node (lf 46732801155093) (lf 13154656324) (lf 46732801155093) (lf 46732801155093)) (lf 1548465) (lf 130307900154029) (lf 7379517370382741323804)) (node (node (lf 8117414157133615890572) (lf 8707610877302113878028) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 100344827939109294114947084) (lf 2040041) (lf 7600959370658021179432)) (node (node (lf 8560118005452542083208) (lf 1062934181702877210) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14295802005) (lf 3547567) (lf 8855365006862502707272))) (node (node (node (lf 110512261243017) (lf 738678859641421846) (lf 110512261243017) (lf 110512261243017)) (node (lf 1531963) (lf 1062957271447273522) (lf 1531963) (lf 1531963)) (lf 2105561) (lf 8043492068447412797464)) (node (node (lf 47281013456919) (lf 15570575464) (lf 47281013456919) (lf 47281013456919)) (lf 5637767237) (lf 140203907735787) (lf 8043744272225569259548)) (node (node (lf 8191210140627843104918) (lf 111060070252556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 43435743043599) (lf 1056889) (lf 9372026947921477763116)) (node (node (lf 846773498580074636) (lf 882795691481841700) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120901657) (lf 3408241) (lf 88520216551438))) (node (node (node (lf 1171471) (lf 882795697723179044) (lf 1171471) (lf 1171471)) (node (lf 4094074909) (lf 15838576690) (lf 4094074909) (lf 4094074909)) (lf 15503777959) (lf 6346391615862070296604)) (node (node (lf 84122774184073) (lf 738665108498317320) (lf 84122774184073) (lf 84122774184073)) (lf 44535120453701) (lf 62129856913457) (lf 8043591150937750011934)) (node (node (lf 3490021413) (lf 127552879132686) (lf 3490021413) (lf 3490021413)) (lf 8781650092566125297806) (lf 3490065) (lf 9298086850338686091310)) (node (node (lf 131403384938639) (lf 1044926379994726438) (lf 131403384938639) (lf 131403384938639)) (lf 999920078253801626) (lf 3473789) (lf 10805641224))) (node (node (node (lf 26939175854089) (lf 141300532297770) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341855) (lf 130857453863016) (lf 8523341855) (lf 8523341855)) (lf 1117024664621220008) (lf 8043537106642709839900)) (node (node (lf 119859250954395) (lf 8781532959386884407304) (lf 119859250954395) (lf 119859250954395)) (lf 1663051) (lf 138555109834932) (lf 8043699237328807100446)) (node (node (lf 22542605918217) (lf 82466727870486) (lf 22542605918217) (lf 22542605918217)) (lf 16174948553) (lf 3490079) (lf 9371900852629469298742)) (node (node (lf 16174686381) (lf 8707908129171172032550) (lf 16174686381) (lf 16174686381)) (lf 14832803997) (lf 7600761199080276983824) (lf 1157552656979132428)))) (node (node (node (node (lf 40134926016521) (lf 738678859507204116) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282290327) (lf 1044946171204288554) (lf 12282290327) (lf 12282290327)) (lf 761937) (lf 8043681215233716191248)) (node (node (lf 10537345173) (lf 1044943976006484038) (lf 10537345173) (lf 10537345173)) (lf 1515681) (lf 139104127393965) (lf 7527109337371195686940)) (node (node (lf 52228882915351) (lf 1044912086343565324) (lf 52228882915351) (lf 52228882915351)) (lf 114912724082829) (lf 1711438235534327868) (lf 9150512894450206359592)) (node (node (lf 3087368235) (lf 10335174682) (lf 3087368235) (lf 3087368235)) (lf 1827031) (lf 3457359) (lf 9371927886321861476428))) (node (node (node (lf 42333143965709) (lf 10805755926) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439015923739) (lf 1044943972181000242) (lf 32439015923739) (lf 32439015923739)) (lf 9445732885817342951584) (lf 7379481339386699038744)) (node (node (lf 118208171548823) (lf 15973228654) (lf 118208171548823) (lf 118208171548823)) (lf 116561924391109) (lf 140203907735727) (lf 9371927859933582409756)) (node (node (lf 270365) (lf 82472901722126) (lf 270365) (lf 270365)) (lf 61029271330831) (lf 2105593) (lf 8855256906177794457646)) (node (node (lf 1062952877763625100) (lf 882795691481907236) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14564368585) (lf 3506545) (lf 725156514947497992))) (node (node (node (lf 43433863667727) (lf 11007172644) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107741) (lf 127556503011396) (lf 8389107741) (lf 8389107741)) (lf 62129453998121) (lf 7379409283991684235292)) (node (node (lf 1269787) (lf 747672308289945608) (lf 1269787) (lf 1269787)) (lf 57729259970569) (lf 111225898279994892218925104) (lf 7379535385880762466334)) (node (node (lf 29689901285415) (lf 84672327663636) (lf 29689901285415) (lf 29689901285415)) (lf 5436465169) (lf 3424537) (lf 9372026949020989390894)) (node (node (lf 1071961176731410574) (lf 891803990382493734) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 6241869853) (lf 3383707) (lf 1157506477490077708))) (node (node (node (lf 82209907429036952849072140) (lf 141303216980010) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 516153) (lf 130857723322570) (lf 8043555121041219354652)) (node (node (lf 33537051025429) (lf 8781695088973470040072) (lf 33537051025429) (lf 33537051025429)) (lf 120410416455883) (lf 16711868599) (lf 8855419026968287068190)) (node (node (lf 26940786647049) (lf 1062931982679687190) (lf 26940786647049) (lf 26940786647049)) (lf 1753300) (lf 3457321) (lf 8043681238323460374586)) (node (node (lf 3691421747) (lf 130853024677926) (lf 3691421747) (lf 3691421747)) (lf 8523604059) (lf 6862900443329807499280) (lf 17248124940))))) (node (node (node (node (node (lf 1613961) (lf 88520215838734) (lf 1613961) (lf 1613961)) (node (lf 29140480991253) (lf 129749620244522) (lf 29140480991253) (lf 29140480991253)) (lf 6375989279) (lf 6420241635954756255760)) (node (node (lf 114908697059465) (lf 141303082745906) (lf 114908697059465) (lf 114908697059465)) (lf 1056825) (lf 68726792233005) (lf 7600842270470639566876)) (node (node (lf 85837127663781805736280084) (lf 8559928838321111941132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 128657491853515) (lf 139654621479094) (lf 7379481348182792060968)) (node (node (lf 128104984289447) (lf 108861718052886) (lf 128104984289447) (lf 128104984289447)) (lf 1531274456747122708) (lf 3424565) (lf 8043735281518988918842))) (node (node (node (lf 10268844169) (lf 882794047583322132) (lf 10268844169) (lf 10268844169)) (node (lf 8120639541) (lf 15570108458) (lf 8120639541) (lf 8120639541)) (lf 106390194915959185433296928) (lf 6346382606463792283672)) (node (node (lf 117110136348821) (lf 17248600134) (lf 117110136348821) (lf 117110136348821)) (lf 9445588753034933305504) (lf 1957999) (lf 9297996768450533867548)) (node (node (lf 52228882882575) (lf 909804095509250060) (lf 52228882882575) (lf 52228882882575)) (lf 8707854109071898132676) (lf 1720445434923434046) (lf 9371765739143089799212)) (node (node (lf 59926403964965) (lf 127553684439066) (lf 59926403964965) (lf 59926403964965)) (lf 8120901719) (lf 3375457) (lf 9372062995410194464846))) (node (node (node (lf 10537279629) (lf 88521021210650) (lf 10537279629) (lf 10537279629)) (node (lf 12617998490) (lf 1062960569982206002) (lf 12617998490) (lf 12617998490)) (lf 15638257863) (lf 7379535382582227583000)) (node (node (lf 117659959230615) (lf 78074452492296) (lf 117659959230615) (lf 117659959230615)) (lf 5771952199) (lf 140203773452463) (lf 6862963501421172195358)) (node (node (lf 1319065) (lf 9529802766) (lf 1319065) (lf 1319065)) (lf 113813078204559) (lf 3514795) (lf 7600959373956556062766)) (node (node (lf 61026049810471) (lf 107763145932836) (lf 61026049810471) (lf 61026049810471)) (lf 51133398212635) (lf 3473785) (lf 738678858701897736))) (node (node (node (lf 113261375783055) (lf 891803996489564198) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228341807) (lf 127556637229126) (lf 4228341807) (lf 4228341807)) (lf 136905372803241) (lf 8043492070646436053020)) (node (node (lf 31887850700827) (lf 9127149576) (lf 31887850700827) (lf 31887850700827)) (lf 128107132035209) (lf 16980582613) (lf 8043618172535514284062)) (node (node (lf 127005338443943) (lf 1062930883168059412) (lf 127005338443943) (lf 127005338443943)) (lf 7583965201) (lf 3391773) (lf 9371864822732938641460)) (node (node (lf 7583703085) (lf 8560172046994641551398) (lf 7583703085) (lf 7583703085)) (lf 8389369885) (lf 5756068777307456864272) (lf 1157515273583230988)))) (node (node (node (node (lf 1351829) (lf 1044923633766301710) (lf 1351829) (lf 1351829)) (node (lf 846777897163456660) (lf 1044942872669356074) (lf 846777897163456660) (lf 846777897163456660)) (lf 17114587355) (lf 7527055287578597376016)) (node (node (lf 1220629) (lf 1044942876494856260) (lf 1220629) (lf 1220629)) (lf 1564849) (lf 132507057873101) (lf 6862999529118679597084)) (node (node (lf 8117288054694580748428) (lf 90169349013516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 42336231399437) (lf 1693423836756377656) (lf 7379508369780556333096)) (node (node (lf 6789194545579406164104) (lf 90170288537626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1810645) (lf 3473729) (lf 9371927876426256826426))) (node (node (node (lf 92919001391241) (lf 1157552657516003348) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639145) (lf 891820483057057842) (lf 12416639145) (lf 12416639145)) (lf 2105565) (lf 6198817661073102192664)) (node (node (lf 47830836387863) (lf 17248632906) (lf 47830836387863) (lf 47830836387863)) (lf 46184589230149) (lf 69826438094895) (lf 9371864809538799108124)) (node (node (lf 86441664369572614550765582) (lf 9395650572) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1695823) (lf 2105473) (lf 9371864818334892130348)) (node (node (lf 90673421238059478307651596) (lf 747687701452734500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5973385241) (lf 3490145) (lf 9372063014101892137072))) (node (node (node (lf 13758734477) (lf 10805788698) (lf 13758734477) (lf 13758734477)) (node (lf 4094124061) (lf 1071984262045827122) (lf 4094124061) (lf 4094124061)) (lf 16040911015) (lf 8043681219631762702360)) (node (node (lf 84628054252200188107210772) (lf 82472499068936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 126458200129735) (lf 8855513644349823500462) (lf 8043564129339985739806)) (node (node (lf 28590255439909) (lf 108861181181966) (lf 28590255439909) (lf 28590255439909)) (lf 131406606491791) (lf 3408145) (lf 9371864819434403758126)) (node (node (lf 91277957943850287122137102) (lf 127554355527716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14967070923) (lf 3391869) (lf 909815644542287880))) (node (node (node (lf 9346855575561) (lf 10804936746) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341879) (lf 129755928952906) (lf 8523341879) (lf 8523341879)) (lf 1117024664621465768) (lf 9371657643955939688476)) (node (node (lf 102265185861787) (lf 1062924286098292744) (lf 102265185861787) (lf 102265185861787)) (lf 8560262138234951729288) (lf 16913465556) (lf 9371783745845017919518)) (node (node (lf 126456052383911) (lf 127553281785876) (lf 126456052383911) (lf 126456052383911)) (lf 14027432137) (lf 3359007) (lf 9371864823832450269238)) (node (node (lf 11879702697) (lf 108862791794726) (lf 11879702697) (lf 11879702697)) (lf 14832853149) (lf 6420169578360718196752) (lf 882794047046451212)))) (node (node (node (node (lf 1122313) (lf 17248141326) (lf 1122313) (lf 1122313)) (node (lf 12416639143) (lf 1044943972181000234) (lf 12416639143) (lf 12416639143)) (lf 778329) (lf 8043618164838932889616)) (node (node (lf 46732801187861) (lf 13154394180) (lf 46732801187861) (lf 46732801187861)) (lf 1548449) (lf 139104396091597) (lf 8043600157037493141532)) (node (node (lf 1302559) (lf 91268860657676) (lf 1302559) (lf 1302559)) (lf 100344827939109294114897932) (lf 2072701) (lf 9371846801737359360040)) (node (node (lf 8560118009301034123400) (lf 1071941381091835930) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1761367) (lf 3424585) (lf 9150512912042392404040))) (node (node (node (lf 900812294652559497) (lf 141297310842902) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 33539064422427) (lf 1071964470836232242) (lf 33539064422427) (lf 33539064422427)) (lf 1777825) (lf 7379454317788934766616)) (node (node (lf 47282624069655) (lf 17248878696) (lf 47282624069655) (lf 47282624069655)) (lf 117111747322053) (lf 132507192058063) (lf 8855419025868775440412)) (node (node (lf 8191210140627843104910) (lf 8781695091172493295628) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 52232104534031) (lf 1056881) (lf 9372080991117006307372)) (node (node (lf 1062952877965025444) (lf 891802890870800420) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14564384981) (lf 3441009) (lf 88520619204628))) (node (node (node (lf 25840603766799) (lf 891802896977936420) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107765) (lf 15972810802) (lf 8389107765) (lf 8389107765)) (lf 1908841) (lf 6420178592157042720796)) (node (node (lf 7969822190145161576596) (lf 738665109035188232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 57729259987013) (lf 111225898279995991999184944) (lf 6863008537417445982238)) (node (node (lf 99517413531813) (lf 129751902421006) (lf 99517413531813) (lf 99517413531813)) (lf 8781650092566125265038) (lf 3522833) (lf 9371873826633658515502)) (node (node (lf 855780697969049742) (lf 1062940778772643878) (lf 855780697969049742) (lf 855780697969049742)) (lf 6241869909) (lf 3506557) (lf 17248092168))) (node (node (node (lf 44531361898505) (lf 111061479538730) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325103) (lf 130857722298476) (lf 12819325103) (lf 12819325103)) (lf 16040960235) (lf 6641602571436743295004)) (node (node (lf 119859250970779) (lf 107761266884616) (lf 119859250970779) (lf 119859250970779)) (lf 5235114059) (lf 17114800359) (lf 8043708244528061857822)) (node (node (lf 57727112241189) (lf 10066673686) (lf 57727112241189) (lf 57727112241189)) (lf 14027399313) (lf 3522847) (lf 9372026953419035902006)) (node (node (lf 11879653521) (lf 127554489745446) (lf 11879653521) (lf 11879653521)) (lf 14832738461) (lf 8043483056850111528976) (lf 1157554856002420748)))) (node (node (node (node (lf 40134926082057) (lf 1157515274120101908) (lf 40134926082057) (lf 40134926082057)) (node (lf 855785096552431766) (lf 1062960569982205994) (lf 855785096552431766) (lf 855785096552431766)) (lf 729169) (lf 7600977371862391160848)) (node (node (lf 12147957909) (lf 1157552660871446598) (lf 12147957909) (lf 12147957909)) (lf 2105529) (lf 1135039063399416012) (lf 7822257242551085383708)) (node (node (lf 34636696870927) (lf 1062926485121482764) (lf 34636696870927) (lf 34636696870927)) (lf 130305886871749) (lf 14020102025498287898684) (lf 9372026945722454507560)) (node (node (lf 3892674603) (lf 107762474844186) (lf 3892674603) (lf 3892674603)) (lf 14967038103) (lf 3391829) (lf 9372026965513663807564))) (node (node (node (lf 42334217707533) (lf 17248206870) (lf 42334217707533) (lf 42334217707533)) (node (lf 104466222637210) (lf 1062958370958917682) (lf 104466222637210) (lf 104466222637210)) (lf 1925351) (lf 7600842268271616311320)) (node (node (lf 118209782161559) (lf 17248927854) (lf 118209782161559) (lf 118209782161559)) (lf 1630279) (lf 132507191861423) (lf 9372026939125384740892)) (node (node (lf 270361) (lf 84671925010446) (lf 270361) (lf 270361)) (lf 100948774286038799349235726) (lf 2105585) (lf 7600896323561772761134)) (node (node (lf 8707709976289488437388) (lf 891802890870865956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16711885013) (lf 3375481) (lf 1157502079175065608))) (node (node (node (lf 42882966880271) (lf 17248321572) (lf 42882966880271) (lf 42882966880271)) (node (lf 12685107357) (lf 8781713136357328388164) (lf 12685107357) (lf 12685107357)) (lf 66527500509225) (lf 7526983236581629083676)) (node (node (lf 32437673631771) (lf 91268592222216) (lf 32437673631771) (lf 32437673631771)) (lf 99135754527527676485861384) (lf 132507192107241) (lf 7527109338470707314718)) (node (node (lf 3087335463) (lf 90169885884436) (lf 3087335463) (lf 3087335463)) (lf 7583965261) (lf 3473689) (lf 9372062977818008420398)) (node (node (lf 8781505959783715618958) (lf 1044926379994791974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8389369941) (lf 3408255) (lf 725162012774154252))) (node (node (node (lf 82209907429036952849072136) (lf 1318954) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 516145) (lf 1941613) (lf 9297933718055750565916)) (node (node (lf 51129237069845) (lf 127552476479496) (lf 51129237069845) (lf 51129237069845)) (lf 129207314784459) (lf 17114521783) (lf 9150566932148176764958)) (node (node (lf 57727112224777) (lf 10066739222) (lf 57727112224777) (lf 57727112224777)) (lf 1786068) (lf 3391789) (lf 8043699252721969889338)) (node (node (lf 3959857203) (lf 107756703334442) (lf 3959857203) (lf 3959857203)) (lf 6376087583) (lf 7379409277394614468624) (lf 725160913396727822))))))
set_option maxRecDepth 524288 in
private def p17993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8c14f829903e6055c00b81bf00961914051820e809700e429c853f0eee14f43bc802d0eda11641d883630a5e08b428985c30a86013409f85510d32012c30a81ed0101013601c85390a7e1ddc29e8779005a1db422c83b10a761dec2978a89013e120430a804d0edd013e29c853f0eee14f43bc802d0eda11641d882ad0a761dec21c842f1162120c24087270ede013c1968039009a014430a8699013e08ac11387110ec6055c0a7404f8a7214fc3bb853b0ef60ab429e8779005a1db422c88b109021dbc241872706be0ec414f8299072a013c01c804d00a2185434c809f09e208ac55d8710809f14e429f87770a7a1de4016876d08b214ec3bd82ad1162120c39382a3053206ea016c53d0a7613bc15c8539009e1dbc016801708720a941518083011a0b8430a4083801200b400b843508720bac29c853f0eee14ec3bd804f0ede120415682a5053e20c406d8645019620ec1d180c6809f00b400b853f0a7a10e421a804f06be0adc54682f2809f0d7c156804f06160b4c1c182b7055e2242027c2ad0a7214fc3bb853b0ef610e421784830e4e020c027832c813f14ec29c877b04ba0f9c29f877706ce07b40a0853d0ef214bc15285130b82170c2a085430ace15442d5810900fa109c06e812100aa04dc36d40838a7214fc3bb853b0ef6120c393809f005a005c29e87790a5e10d421782a5053e0a6415482b70eea0eb41ef808308ae144c2e085410b3e0e2404780db0c8a024c56540838a7614e43bd82b70a7a14fc3bb802d002e120c39382a3053e04440cc402d855a14e429e87790a7e1ddc29d877b087210d4151829f0106115c22d8711005a1f4c179819909061204393876f02ae0adc27a42e18a7214fc3bb853b0ef6120415682a305321fdc01f81bb0e4d00b629c853f0eee14f43bc808308b600b4388411182ae13d2041c2ad0a7214f43bc853f0eee14ec3bd8439085e020c24184810e4e1dbc04f835f15a20cb401c804d00a2185434c814103da0f9c12e82e10a9e15042b38109021604441da8645152e2b4a04fc5390a7a1de421a82a5053e08b4113835b0c8a1d8c04f80da86bf14f429d84ee85c300e4026861502822b3a041c5390a7a1de415687d306b622c417088a105a6020c1d382c686b708ac1168711006a1912041c2ad0fa622c417082e50a7214fc3bb8ad5010616dc2a185c30a7a1de4297851281070ab429c853f0eee14bc21c842f0852137426b835f06b60d9c253876f0ee61854196808306ad2b560f581ed0e2200cc30a4ad3886a0a9414f80a101b52b4615685390a7e1ddc29d877b056e1dbc24087d305ca22c2088c0dd055a14e429e87790a7e1ddc29d877b0a5e10e421782a50532023c08886990a262a2407d85c3090612042a187270ede1544196804d0c2a07b4567c36701012b360f6836709b92b2e34c805102292a2612e83e70a2614842e088598ba2173a156c2ad02962a22156c2ad011e14e429f877710b21c440f5853d0ef208ac566847f0a5e10d4152829f1596144c20f83b509ba19142db80db0a86005c2bd8180951b2a3423742ad8a5e14ec29c877b0a7a1de456688590e2208ac56782ac959714e429f877703d614f43bc822b0a762b2c24f84a1159a11fc2978439054a0a8c2e185c70a8615142db857d09ba06041b380170c2a01340464acf875a0f7c28983870bb61702156c8590a7e14ec565849f159a14e43ba82ad072620ba156c5390eea14f4185853f08ea0b4c15b82ac9053081427842ad855a2a1c41448598a7e14ec56584a103462b3429e817309e211041028157088a053e0a78858959b2b2c29c853d0ef214fc3bb853b087210d422b845b08b21c443b684a1093e13bc56682b705d1158e2a48562959b14f429d82a3053e1104278845502ae0642565c53d087e2b2629c8504958f038c428487b90f61fdc0d2885a958b229c19988be958714fc29d8477093d2b0609880f0957f032c01241f383e6055c0c7467f957e0944126867e957f19e412d86a6957b0dbc55e4137852610a409b4abd856e0baa55dc157041d207e15b83f10651118e231844089cb14fc272481d903e20741534ab98b160a2255bc4d309610eee1dd83c106f91626294858905112ad60ab8198956715242d9457f8a86170a1fbc5d10afd044e0a283f700a2044a2edc5d10b3d16be2a385af084d152e21385a70a96176c29441b187c6121c0d883170b02166e2d8859a95630a2429585898b122abe2ee85da955b15042e0850e8fcf114c22047e58fce1f94153426183e609840ab81b49557217442f82a690e3051c06c8435054d208e22484409043208441182a68c5f050c0a3862e90df21c443782a690c3218443182a69553113c5244aa787220dfa552c30b05f12a8e18582f681b3051c06c444d889a1102550c44b08812a7e1c9837e8a5714c42954a9d8a660f9c144810b0b162a6e2e88566953314dc26d8761851216e42dd858e8ebb07140af474f8a7e14ec29c87610eba12043a74a97887210bc0038a9580020cb2549c53f0a7a11b416982c4952303ec0754771895e12ac3b84a8f85ae0b12546c53f0a7a10e421a844705d611d2545c39109dd2a2629e853b053e0a64278820f150f14f429d839309dd2a16041806695070ccc17d4a818a7a14e41d0850294ff0c3415a4a7d8a7a14ec2784a7b86660b2253cc1c70341) (ReplayFast.packedGroup 6 0x14fc3d8825d07ce04f4243853d0f5e14bc21c8435085e0a94151829f0532035c051808f0ed2041c2b4856d0a86151c2c385d7006214840a5847f037e01c205dc02f015614fc29c843508520a9414f829301ba04d438280e10f5a02ec05e40d9813e00bc05585390a7e10bc21482a50526036406e81350e0a03841ad40d98a7214f429f87af0a761ec401780ab04ba0f9c21a82a5053e02f41d6813d045a024c0698083020d027e29c853f013e03641e987ac81b30a4c04f83c501f203d414c824081ab0a641498240817f0a7c1498453043d027e01780ab0a7e14e421482a5052604d4382809f0f5a0384428409f805e02ac29c853f086a0a9414f809f017b0364329409f8a7214fc29e87af076a027c29d87b104ba0f9c09e80bb0f52024c08385690a8616841c340bb8a7214fc1498429005e02ac15281350e0a02bc1bc87aa811709741f3808a813f14e429f8293085200bc05582a5026a1c1406f87910532090a045c51d00ef2ab42e74073888a1102038c32b013e012a017c02f0a82173c29d85390a7e1ec412e83e70a5e1472018c227041500be29d85390a7e1ec412e813d090e14f43d7852f087210d415282a30ab617040388769005e194c1da822d01a2033c00b8093011a1ea4311801900361c7c3cd80310296055c39a803b00e60e8c179407383ca0aa415b804b06c206c2018c52f05460a7c1d18198805f14e429f80710ed214f429d8435054a0a7c01780d7014613ba017c5c1090e14e429e853f0f5e14bc21c82a5054600c43d583a700e6188c04681e7005e1c7c115851080e714e429e853f0f5e00c43d583a70b5215c429d87b107ce04f4243852f017a09f411582230e3e00b404580bb01aa1c142018427025e01dc03987be817b14e429f80310f56170429c853d0a7e1ebc1d3855681170a9414f84350056036a018c5390a7e01c43b485c10b1614ec3d8825d027a121c29e87af0a5e10e415282a3017a02fc382802d044609b4144803101aa028c04687a90c460eb40f481e50a261c7c39a845704b500c629c853f00e21da42b8813d090e14f43d78439086a0a94151829f01b600c41308623005e022c0f3847500aa20bc3fa80fb02510986243853f0a7207a40f2871f04c21cd2018c53f0a7200c401a862303d21c7a038c58b0ae2156c29d85390a7e1ec412e813d090e14f43d7852f08720a9415182270aa6194c2ae8417074e0ec43d5879b0ade02f405f8705005a09b4144812f00aa022c31180710ac115be21a82a5053e036654380d680e314fc29c8435053e09fc0f480710e3e04bc01a8705017a03622b0c5390a7e14f43d7855d07621e6c1d387ab082e156c2a98653044e162c2b8853b0f62097409e84870a5e1f8405e80bf0e0a00b41368289025e07a403a871f006a1efa2aec5390a7e14f43d782270b82155e297850e83cf00bc01881e68aa7089c09e83b50122033a2a7c5bb0af9151629e8ac889eb14f429d8a8a89af17142ae4487853e0a640058009041e29f2242c58d05110e8e22b8510872b04fc069808106c715742e2855086bf0724434435b87aa1eb2170c5b10ac10ae629f8539089e075426642ad913e22ac19988b283d7097408541e78a7e14e40f3845903d5079e29f853903ce1e6a12dc2a3053e2ad2106c4270aba17142d541f38a8a154a0dbc5dd0add027e29f853b0a72027c0db87b083d7117c38f41e788b61c5a0e6c4270a2615fc2d541b7890a1cda04fc53f0a721204243873480a314fc29e8439086a0a8c14f818f05d61124236404b813e014429c853f0f3e14ec3d181b70906012c39741b786be01441c181b7056a22420dbc051110e027c42d8539036e1d9c1038395106106de14f8299072a083a0acc53f0a7a11240c5846e829f15242ab41378546027c29c80510a761e8c29f879f053206fc397848310f5027e005809e814f0a242c685430b86143a04fc05105460a640dd85390a7a1e8429f879f013e11643c9845b0e32029c31080510a761e8c21782a505321cbc24187f700761abc0078114814f10e415282a30066023204fc09f022214e40538767029614f43d0853f041a04dc38c847508de110c11585390a761e8c14c842f054a0454357825d07ce04f421a829f029e18840ac80170032036c32841598a7e14e43cf836703d614ec3d1852f05460a4c0c085790af615042a185cf0aa216342db852100fe0a2426d8055039a077c3a7414f8a7e14e43cf81eb0a7a1e842978439054a0a8c046801700620604328857d076a15142e38512826f14e405381590ecd044629f853d0892061423740a78a7a14ec414409f8532014415185390a7e1e7c29d87a31162120c0dd872e80a314f429c87a10a7e1e7c29d84a500a229f424f843f04c211bc38c845b116d014653e80390a7614fc25281b308fe14e429e829f0532127c23c84ef00a21abc053820e8107159c2e8855a80a314e429d87a30a5e10bc2148299052604f41f3825d0a42175c2a3856d0212037412283d50f02038c3ce404f8a8a16e2026c001037d012e1518299036d00b61af85390a7e1ddc29e8779005a1db422c83b106c60ab429d877b0a5e10d4152829f09e2012c39381e70906096c26e85b50b6e15042a185cf0b86148428983e707c608b434c876f0c8a029c54b80da8097013c29e853b0a7e00b423684f1089211d41af82ad0a72)) (q (ReplayFast.packedGroup 6 0x133421485b106a2229c19982d3013a0b6c01784ab0b6f14fc151829911021f5c0e481c7102e21b454281830ffa06d442f81a50e6116ce453889905ae22da254c4cd117d0bbe23c83250609027604e82ef04b502fe29f8539017e0bbc3a484a90e9916c623c8106899b00b429f853908ee13322d6c477099516ae23c83048b53175c27145a787d20f520f8c1f106bd169616984708b430ccc17b459f8a26167642c8ab88b330c3415a82f90b2f0e0c1e2837e8b2b03ec022459387060df22c8c4430881163e1c1837a83eb07d41af458d889206140b6458b81f201122c3c1a9008515f616982c68af70e0c15a4579878a15de1cb83808aeb0e441be4187830e05b2086c0f1028a043421e457182ea05422b7c1c9033915b627082888acf07140b14561834e05522aec1c50339155e16d82c68aab21642894553861a0ac22a4c1a70a89151e10284f28a8b05fc0a8454383aa05b22a0c1c1033914b60ce81730a5307040b645278b5e178a244c51709a21222292c1a90622123223ac31105ed04f60278474811714cc04540d9827a0362290c5331511147e09e8a9c8a3b00b4549422b875e08aa0f5c53303d5144629a8510820b04f4082410b827a042a28dc5310a511466298852680f7050403d450f8a6a143a26ec5330a3502060a0808080fb050403e413f8a6e1372069c13f01a5033e09f80ce81a304fc06845138a661472283c5330a31138e299851e89b314dc26c44e18b6215d226dc5bb0b3912be2dd8598895b17142d044a18b8a165a243c5d10b49109e2d9842688eb16b4213445f8b52109a22ec5a7084d0a262c882888277163c144412b827604aa096c13b025901fe0a0807e825f04ec097410982820422217c5371599100e1de8abc87630dbc40f408d82920232044c1490111043e0a2810e875b14fc271435f8a7e138206dc14701b5035e0a380d683c314e429641db8a7614920c8c02d0a89056614484271566164a08ac2890b2a164a089c13101ed04460ed828f03c10146088802d0a7e14f4237815900a100be29e8539005e1e9c22c8798820f1104016c4530226115c0c88453022611441518293005a01540eb844b022a027422b810684b714fc12d835f08be116c3ca435f8a7e14f43d2845d0f2d0d6e05080c2854b14fc29e87090ea6116c3a8409d8a7a027212dc53f0a7a121a0c8c2a3053e028e0c88005032d027604e80a30e1a11643834115822a07140e5887c822b0d7c43140bf8a7e14e412d409d8a7e14f404e402d805a2202051c45b08ba1d2a04ec75b0e16117c3a4404b87a60e02016c45108a600b2023c131019100b6016844b00960a6414982410546076445f82a5085e0a6440b886d0806229c4458445013a011c29f853d0a72141c1cb80a30e7a08541d8883e814712a4164409d916e10fc29f853d0a7614e421c8435005e1d7c26984591176028c3a640478a0202fc09880ef00c6030c023809d0229012e229804a8147028c24f404b8896012a051c31f05d1012e45f886d014629e2016c04b075a2024225845310fa21e421c842905460a7c14c829310c20764228887506a20ccc1ad88370a7e0a8c14f8299052621bc05f8215005a1dc439d43b182620ec403143ad915e112c23a82a30526112c22981d9087210a42288351088a041c1d644878e361c7422c871488eb114c201c8bf038e21b21d8c42f053203bc0608047013a082a1d6c8b7158a0e9e29f853d0ea61d4422c874686b704c4035404b80962204457843f0a7e14ec1ad88bb0942068c0ce435b8896114445f8ac50962134c089c445116d012e44081c105320a4c122843f0a7e14ec22588af06b6127c250830b0226012a1adc44b05320a4c122853f117e22ec0e3886d089211541ad88b7158a134c051878487471cac33c803d0c110d6e21c8429089e11541a8432b85ae0ac2025c2f5085e10a41ea82f905ee22fc02582ef895e12b4017404b8a7e012c2548743158e1a2a176c60f0c3e0174300426180b2016c367425b8e8e1e64255879484870464030422b827a024c11480d2844f0bb421982ee844714dc26d420b828a04520f5c25d0a3d079e1dc841106d610f20d8c141007a0f940854181827a096401d810a826f08ac0c0413588a22a02094c5b10aa904260f6836700f9041e21c843509ea0ba206cc3e703d614842eb80bd8b6215b2038c0710d7a1aa4072866e80e301c437780e10f1d02ee15b832c81472144440823d1115027e2a4857680ef1d8426e407181c6037c381404b8a721a3429c8759158e1d12018c355059900be29c853f054a121c2178299005e1afc5438114805f121c29c853f08720a94151829f05320a4c01780ab0062023443886230ca601c4025803d0f7e032c54387dc80e310e4243809f085e0cac23f85390a7a14fc3d782a305260a6414f802f015600c44388653045a0ed429d87b104ba0f9c29780768063027c29d85390a7e1ec412e83e7090e14f43d7852f087210bc00b80d90f5200c432983b5045a01c409b80a3065501c609e853b0a7214fc3d883e704ba005c06c87a9017601c4084848705460a640208735037614e429f853b0f620f9c12e801701b21ea401886530a7a1ebc1da822d0a5e028e23f807780ee1482038c5670a82170429c853f002e03643d480310ca614f43d783b5045a155a018c0bb013e00bc055853b0a72) (ReplayFast.packedGroup 6 0x584432418382d2002c00480010b3e060a2a8c5110afe15422cfc149028a0ac418582b300a602540d1815483070a740a48143028a0a840a387c70196006441a80c103061974339818f02ca018c2cf86828307051c0a187c7019620d40608019053a0524150809103061c3c369818f02ca018c39c859f80ae200a0c1c29d052e083a0b4c543028605143f78169030619742ee81490286060c2ff81690b62150c3f7829d052e0a8414885cf0fb515560a381430c01060e0b485430fde0a740a48145052e0a8414885c7030616dc2f985ab0b621ef400285548307060c2d645558ba21f920c1c1690b8e150c3f78149028e060c3de80370bba15540b2859e8307171c0b485ab030616e22e3c7db00061ef42d585b70b8d180610e80c08b9f003c2e787e48b8f1f6c00187bd0b56060c2e382030fd9171e2a185c70fdd16e62dc87ec8ba30acc04a81528b73024410145b18292051c0b98019006e1ef20b4c149028605140a385eb0c5618cc2d681830b62190c31e8169043a1f7c05b8397059e1fc4162814902860cbc02c80650fb116de0a18145046a037c07787e2830716b4108818302e6114c0b74183828e050c10880c10fbe16dc2d685b90306003c3de8abf0fb516e60a38143042203043ef85430fde0a7414b82a105221f942e887bd00061f6c2ee86330b7202c432683790c96025c0a945dd81260aca2e8c5430fde0a44150829d052e1f9400b80150b9f054c2e3c147028a081405485c587060aca2dbc143028e1b0c05686368b5b0a740a48143052e0a8414881470fd216b401b87bd0b6e1f6c00787e502ea181436186370b62057410880ad01821f7a2d8c149028616c22dbc149028e16b401b87bd0fd216dc31b817b0fe6170e22285bb8a2a11ca2dcc147028618cc0a280f10c9e03843f145b78b5a05240a380370f7a050c06587df0b670e9406145ad8fd2050c0a385ad042203043ef82150fd916c60e0805700c61f622d6c17302c116ae0a48145028e17cc31580190ce615540e0859f042205940ae87e88b3f051c0a2862b028619740608695015a1f7a2aac145028619740a485550be5150e14e81490286051415081470026001c00680110fb61ef42a185f30cba18ac06580190fbe19cc060818f02ca1556031859f0d05150e003800d0f7a15540b985428aab001c00687bd00221f6c009829d0292050c14b82a1028e155406580910fbe030410786130da61c3c0c7816500c61ce42cfc0570fb11556003800d004a1ef22a1c00d002600442a185550fb60a44150829d052e1f940a3820f0fda081c32045558fb60a740a482970122006410786128a871f6c14e8297028e18dc048820f0e1d0fbe16e82d70f9906f6098811301de0fbc10541b983720a540de453f86762a3a29ec1ed06ce088a1b1c22d076a03441b1807e8a77015c138812e83df08bc0f78165032d14e6116850e8a5f0ef41db82ce8a3b11e422044f5889e150a26ac47b06960c12267c44902dd13362668339067628ea266ca49066a2902265c3ed03b512ae18782b089530b7415844a5889e07540b844a3947a0b64519449f85b20ac224ac45502e1118619c82fa887b0cbc036806688730904077443588aa0b32214c3b7082310441454423842a05821e1c41b0842108c135859e874f0e941be435387ce0d4642c84e2869b0c7c2d54233878608cc06d42b982f61182041c083019d0ab613181da854f110c26f84ce854b0fbc1fa837e85470fac1f8837e8313137c251410d8312085c0b7402d805a04320f3c02d03cd0a2e016843c849300b41534247848e0a2c124429f84b61c0209ac0e10d4d00be17f8440805b13d4017802d0a7a14e42818397026a229c2d982c6805f13d409a802d0a7e14f421c843508de11b40b982eb031a217c017815085331ab437a80df0efd0a4e32a86c901c61b1a12dc78d01be1aea0ebc5af0b92143a0c8c1a7033d041e19a82c4805f00bc151829f05320a4c45d8aab034e220206ac55508bd02fe557851a805f16c40c8802f020e22aa028c17702bd00be09a802f04b6075c0c885b100a2041c15640518a7e14ec06a819100a20a9424a80bf0b650a9629f853b1546129212dc5b1087210a41a8835308ee0ae2017c02f05460a4c0ec81d715860cbc551419180a20b4c016853f0a7a11b2028c4f500a10356551849e80a3014408388b680a300bc151829301aa01440ec81d715860cbc18582b10a3a223206ac53d0a7e00b4237802f01aa0594564410788ae16c40178439086a10a415182930322041c23b81d902ca22bc09a84f505d20d44562825a83af00b429f85390b59050623b844081ab00bc016853f0a720a8c14981d903ae11dc1a684ca817f14fc29d82a305321294009800d036902760b98150806b05dc0b0403390b2117a017c135114e13340178033158a1472019c5b1115d00be2d888af0952133456288810066071c21c84cd085216c41a88435005e02fc178802d006a05b443640358872133421485b106a2071c0e480170a720a8c14c85b7102e21b42558a8503061ff40da885f034a1cca019c439086a133421485b106a200bc05f82f108fe14fc29e853b0a7214bc3ab87510eaa1d4c45b82a509aa00cc01a86110c7e050411680d50e7e094413581150bb21372017c5b108721334214835105a6229c199802f074e22da017c8b70872))) (q (q (ReplayFast.packedGroup 6 0x101405381490c2e13c415783670f1110860a186e7028a09d4136807109f61daa202c14501161a840a186e704aa09743b284e904b50abe0a38649028a1a840a186e702720a2455c82e110b209143c383e1075e024c0ac811d019d09861708129076616da122c4e704b60f9c28940a78292185c0f481ed0e2613c43c4408b8292050c09c8543014e037c12786030116108420d83af07660ed437c86f10dfe02f409b81bf022a07a40f686c50b721bf20dfc143044a13ac36a41378286176427385be817b050c0a2826504d61b6427d80708117050c05380df0292180c12785430272051404586c5003207a411480bd00e2098437e853706ce091413286d909f61bfc22d81370aa2020209bc22903d200640a18145052e0a8401c803b01f60a4c06981bf0abe052c2a78136848b08a40f480190512091409485aa84c305240a18603027210ec150835f0976042c37b80690d9e0d7413082670f6a12da05ec543045205240a180df0c0607a400c824f027210ec150853104d6091408a828901f61794094808108320d9c29586fd094e0d7a045c143014e037c0a486030a8604e40a282af011609f4110822d044a1b6437f86d509e21bf41b384fb00e213f437d84010a36178c2d784e90aa9022e05380df0286051405e826504d61b64038818d0e02050c27d808b0dfd042e21d82a1097a0d7a05ec0a701be0abc0a481430c0604e40a28297087610c415080bd03c607b436786fd06be16e425384bf097a1bc437b807106ca10140ed852b0aaa149a05ec0a701be050c08586d50a8605243018139055e093c24284d7051204a42db80bd022a168c2ec85c709da1be41f081b0821704e405380df055e093c24284d70a86024408580d28363024c0d882b10711171e053824f01be050c2aa85bf8a261c022dcc43b054211a427245b780360d942d8c0d30b5703ec04042af828614dc29a86fd09e21bfa085c143014e037c14b8431021614cc0ed87008217029c0a180df0a860524301801b0de202441278139028a045414485a3017a06c414c810b0df20abc28cc2b71129042e21d843107c2042c01c832d05520e22122c01903d2091406940a7828a029c35d818d88620a5c0ed40a78286051433382690a8609440c686b9045a0ed405341f5876a14e2053c533028a05242fb8143027210ec05384570a2216fc2e58aaf022a07940f181ed0cfa1a2435b81f5097a129c28c8070814f14cc0a281490bee04e421d82a109ca029c35b418d84a214cc0a181450cce09a40a485f70a8604e421d82a10b5601c445c818d09ca22d435b84d303da14642ef85e510b20454289822507be1a44172c4eb0d65063645c8145029217dc0a185b10d6e120424182990cfa01343ea801b00321aac2358674809b10ec218804d05ca2a52026c149052e0a840a38037031a01322d8c145029217dc0a384f108ca19d42d6c03700321f522d5c143028a199c2a1814709f613e434b80c5818a02b441e459f8292050c2fe81ed0dd115b60a181450dd6038435241358286051409a456b828605140a3862901c218c2287c25d045a0ed40f6850f029e158c08a811f023615a608480fb019d029e0f680a68a1f172c28745658d72037c37f455581be0f9c3804543828605140a3863501be18b20e6c22d076a0732278c43b0542119c27244b780fe07cc09d44ad815a08842b6812e826b04d43764471812e0ad2214c1a502a1107e10e84a4882f0b3c1b582d086d30c1c1b4830886db12dc1b683ac85470da4151838108520dfa1a3c47b061109ee0c28470833706b40a841838292050c032417d85a605cc23941698292050c1a38064820b0b6401240cd8a2a13c2041c21510cd00960a48143028a051c2a180250be617ac2ff808301261864066837901e2187407085dd109103360a481430bfe051c2f581450be6030c30d80af0bba20e2041c149004a051c2f581450be605a400080090016150c14e829705420a443e187b7104e2074082819b06f2033430c83e1075e020c0a481470bd605142f9813903061554114817d04aa033c122c4d70909020e13d827d0106042a0cdc149028617fc0a285f301e21874070881a819b0a740b48009052e0a44150800b103a00043e180250a86209c1228175104205cc0bf882d089205b40e0817d0292050c2ff81470bd6033408287b7028a17cc09c83790c320f842aa8255029a042c05e828904d2066c41241058292050c2ff81470bd6030c30d80af103100960b48009000200943e1810500320a5c14e800b05420a4440e85430306209a122c297053a0a84148881d030705240a282b10616060c0a84105828e051431581430c66041406e80df0c8e0a5c1488244870f0c2c1584105828e05143158169001200942a1838707c204121c3c2b3104d04160128147028a18ac082856b03e615a42568565036e05a4004881b028618cc1c38417083e167c096827f00f9167e0a1814501e20f4c41583c5028e18cc02c82fa81830974289402582d2150c060800b001200040128147028a18ac2cf80970565167e14e8297028e083c32045558292051415881550616060e0d18052804b1f2c42a8183046a00940b9817502fe2194447844902de084444182070405060e0a381430c66051431580ef0c8e037c42440c182d200042a18143028e060c3e580cb003220e406082110aaa) (ReplayFast.packedGroup 6 0xa641b3849b0f1103f6034804d05020a0c12c810104aa03f412e872d0eca1e3424c8789053e052430b8367028e19241ca83af076a1e1c275815c853f1cb402684930eca052430b81470c920a7415080170032006c389877d04db055c23181988067138c1b0803280ef07b41b3807684b705140a485f70d4201a402681e503da19f424c81cc848b10ac14880bb03c104f61b3813d085d088e0a1814500d2088c0d880e10ad6051c27384e901521b8c0498832836301a4111856b009a11fc0a18145028e06c4038824509ce13a4054869f03ae1a3a122c143028a196c13a83ff026a0f6c122850684470134034847f0286051407180e5036201c41fe826b044619b4128825789ba091605f85cc8447050c0a381450c4a139c27480a90cc619640ebc095106507360a181450d6e037c37e41b788760a8428a80bb075906c6215829103c213dc0a0415d80d205743c5418d80d2050c0a2829e82bb050c0a28564824701a40a181450ed61b5c0708692823f0e841c0411b88ee1642079c34b068d035621d82a1052212e41d6844903b103160f684d8817711dc550402585d60092053c51508d9022e28a846e809b0134034c143028a03cc427404d814e0514045804d01ca05240a180e30bda01a4334836703da14dc0a386250272063433683db04a2144c2eb85af075e0ea41da86630cca19ac27584f90cb201c411283c2814f022c0a2814308560a441fe807103c20514045804d01c603940a18431014e0944125866d055a1962053c04d011603940718143028a0ff403883fb0cc2132432b8267094e051c31283f90cca13e4335822d029217b4034866906ce07b409c8a9908b2197416582c3114901a6045804d01c603940a1814508760a841af806907fa0fec03884bb0cc101a6045804d01ca038c0538069028605140c6866d04a20f6c299813901a9029e0a18147028a18941d983b50cba029c3354069809a050c04580e501c6051421d82a106be063433682510a66129c0a485ed028e189409c841906ba0d94330865d017612fc05380710cae19ac13581e3045a2ac2026c08b0292050c09c8145052e10ec21882a10ad6013432d85fd0f7601a42b6822d018a10641b3835d0dd21b841af80bb097e076c25380710d9a04d413981e304ba2ac2062c143009a022c2b581450cb601a42b683b50f760f7409c80c500e20ff4085c5af0b9214e2062c08b0ad601a42b683b5045a1eec0a18145009a196c1ee8139018a075a084c563029e16c2062c08b028601341fd86e1023613042628440817710ec15084bb06bd01a63dd8143009a022c0a280c5017601a41fc83fd0dca13e403840bb828601340a2865b011615ac1d783a907661b8c37286dd09f201c4053859f017613ac27e84e70da21b5c09a825701220894137851e8177050c0a485fd028a196c21d8431007200f405d86de814f10ec15080a6818b050c0a485fd08760a841b383650dd21b74053c46509c901a60458143028a013432d83dd029217f42b5813908760a842d7845f084e175c54d85db029e158c03486e909ca13c423286c10dba07a411485b680d3022c0a18145009a196c1ee81490bfa15ac0f68143029217f40a2865b01821bb427384e90dc61b4411282550b6e06c2026c431052e076c0538149028a022c07085f1018a1a8c1b3814300d201c429883ff0ad604e409a83db117222f4241848109a619e434e88b5009a07342b6404d829205142f8804d0faa006c00c869b08d619c2053c149028a022c07085f1018a1a8c1b3814300d201c429880a707fe15ac09c82970862129c29585e303b604d41ed85af076a15b42ef88590bc604e40a283db0a2616bc12b83af0d1e13ac34f40c5828605140348071014e052404580e10be20ffc2b5843b0542051c1af84e5094e115c29585e10afe03142b684f108ca16b433840c5845a0ed428840698292051404580e10be2050c21d82a1018a1a8c1af810b09761a040348057102903160538145011603842b58143028e042408d811f0ada13ec27c80c50d25047e2538149028a03842f8868100ae0d9c0f6853707fe15ac09c83b5023e16bc22e85850b7a06dc0e782230a76116c0568160823f051414b843107b6076c353411b88560a440f0410988560a440f084c3098e1102053c149028a022c07085f10ad6050c13f8275023e046c138826d00e21a04349810b09f61a8c2b6836706c60064338816502ba21aa045c143028a022c37381090f12029c13a827100e2042c3a040a7828a022c35081430dce10ec15081090f120d7c0c6825b04ba0f9c25381470c92029c3c583b5045a1eec0a486170272048c03884090a56178c2f285af022a0d740f18783097e1d02091c43b05420d7c0a4861702861b9c09c810b09761d043c181e3080e0d740ac4109828e022c32480a70f161eec0a286a10292185c0a186e702720a5c218850f03b6096a067c12306ce07b40ac828901fe040c09482e102120464067412383da048c090811d051204a41708568814f1eec04581470c9205140a4861702861b9c20280a70452088411287130ed61d9427884fb0f1201c41b38409028e19240a286a102861b9c09c84eb09d21e1c12d83e1075e0352053c08b0842101405381470c92051435081490c2e050c373813905122ae41708859055e1c4c00c822b048a1e1a157c08b0842)) (q (ReplayFast.packedGroup 6 0x1bac0a38631029217f41ee804d08fe1b0400c8223026a097427185d309ae08ac37184eb0da2024454f883280eb015403481b1028605142b680e50cd50156034804d0292051402a86a10bee01dc0f681cd00ea06dc0ae4075809a015403b8069028a1a840a485f703da073403a81e50cfa124414281430cce051c31683b500f6034405680af0d2e1ad4280844080f7015403b825b031a05140a485f703ca19f402680690d4207b40e6849b0d5a0f8c141847f06a2156a03cc119024208340684075828a05242fb81e90cea078c34481e50cfa051c316829d08760a8400b801b00f201d435584690332065c1d681b303aa1f6203bc143028a015433381470c5a05242fb86a100d2013414e82a100f601dc08c807d05020934125867d0d22124c274815d076a020406880170032006c33a826d0d5502060a2805500ee050c33381490bee015c34480590d620204350806900e2048413480bf0ab102062158291017901de0a280550d4201a40a3862d029217dc03b80190cea01f41268237049619f40a8869102ae214a03ec147028a0154316807b00fa057411685350d42050c3338269027212142bf8147028a0154316807d03ea057203ec147028a015431684e909ce1a4435980a903ad01de0a2814900aa17dc03b807f0a9a2abc09486a10286199c13481470c5a01a403e815d06c602b4057811d0d2e1ad428d84ff00e101f603d814500aa1a840a1866704d204e404087bb0512092c03e4081828e051402a862d044a01f6274869080f7051402a81430cce01a403e807100f61054350818d04a209a4026847f04ad01f60a2814300aa199c0a485f708560a4403e86b10102015c34480bd89920782040c055028a01f4358818d00f60f7c359814300d20f8c14c84150d42094429980770cce09a40a3862d029217dc09c84ad0d2e13ec0ae822d02760a240f984e100fe04bc00b801b015e1aac35a82cb080501f60a28055031a01ec1ef86b3028601a41f18299082a1a84128853300ee199c13481470c5a05242fb813900b212b434b84fb02ba08b409d81f309b601fc03e8017003600e435583b108060bd415f833e80f706340a280550d42094429980770286199c13481470c5a01a4026847f0272138c2eb85d9022a088411682250d2e057434884fb00e210242d783af05c901de0a280550d42050c3338269028e18b40a485f700d2013423f81390542109420e836106ce0d7414c81cd0d62126c2478497031a19fc27185d9022a08a4116867502ba119c143405580d2013423f81490286033c2a180df0c06035406c807704fa099c05e815d076a01540c6855503d6174c2ea85d909ae07cc04080d30212034407d835d048601ea040c069019e037c0a181490c06150c06a80d900ee09f4026847f00aa15540c681eb0bae098437885d5009e099c36782650db2005c00c86c503de115c234842f0399015603480cf0a86037c06a80d900ee02f40ae83b502860514135807104ce1b3c13286d904760524301824f009a11fc2158139087603f40e6836701020a4c24e86f5007a0f9406285bd0252166c2d7807d062a0cdc02a82f50dee13241aa40c58292050c301836705420a4409f80c508b6129c362816503b102061b3803b035e16041fb81290b6a020409f80170032115c0f786c481fb050c0a48603028a125c24c86f500a600f43f540d98292050c03480cf01be180c02681450a6e14cc0e68701092e126437a8053007a1eca06ac149028601a406780df0c0607b40e6804d028a0794149849103c61b3c06a844080ef050c03480cf01be093c2a1813900ee106c1d783b50df205740df8115026d01de0a18069019e037c2a1804d08fe051403b8221045a089436c815d0daa13ec03884e9031a15540f585cd155e146c20084fd0df501de0a4814300d2033c06f8603049e150c026847f086e04e40a2843b0276045455c8289095e013c2ec8a9b05c2098437880d9020203f40ac855507ca03fc1f0829901a61be424b8017056e0734179845700ed03f603480cf01be050c378824f009a11fc20a810309b2073407e8149028601a406780df0c06150c026847f028a126424b82930dea00ec0c085dd062d040e02a814300d2033c06f842b028a10ec14884a7067a1bdc1ab82cb0df610040f08070820304e4067824f1572036408a85d9027607cc0a4814300d2037c301804d08fe0514081807d082a00ec01e82930532127407ec4e3031903660a4814300d2033c06f8603049e013423f814506c20d9c14c81cd092e0d4c0c640cf80d201340a481430272051421d82a1028e1b9c324861701fa0364080815d0a6a0ed4122807104ea033c3c4825508ae0eb423b82590f060a1e1b6844084b304e403481430dce052430b81470c9204040ae8535076a036407e8145009a09140388275019e1e24204847f06ba016408181e50e5a12640c683e70b5e16a2081c13b02b207cc081807c84ab14d423f85210a221e342e58499022a0794396410180d2108406c80fd0292185c0a3864902861b9c026847f0272051412280710a6204043c481ed019e045420d83af0bb21e1c27184e70f1904060db804c81b303f40a48617028e19240a186e700d2013423f8139028a0a1c110822d044a048c0ae876509f601c420484e909d606343c383e7075e024c27180d90bae00ec01e85af0e5a) (ReplayFast.packedGroup 6 0xf417680570e4600ec342405780ae016c3794105886e10ec15f810484e719dc31380950cf50416175810483bf2034433842b0292050c21d82a10522228c0ef8357039609a2138c2bb06fd09be0a181470b6509ae1cb82c680b30b64159403f8896141425a846c807b05240a1826b007a00fc02085fb00ba181a01fc149028605142f7805d0bd900f60a18145007e016401e865484d709bc01e826a84df05240a2860b008217d2136c44f028109ae0a181450d0e015c33042698e76183402c86ca84cf050c0a28297052210e2132c807100a202c0db880084c307841d0850a80a30714028425d885610c41ea825c813b05240a382b105a6027401b425d80320a5c148824084b70fbc3e882d9113909661e282350031035e1dd80d683b7132c12681da84af0edc1f9828a84ab087c229816c849f0e5c1be424d871e0dfa096c2710259057e0e3815e849708740b7424587d2103c14540cf873a0e02062c0c5019d08ee1f583d48137032c04d40af887e02bc18340cf876e033a11bc30f05f108b6117818e83a7114c0e940e188a6038205fc47b017d08ae03083c5046a045c07b41ff8892062c0b741f583ea07fa114c4df08d907fe16281ff02bd08660c284ce83a708640e98170844b0204239837103f20d7a111c51509dd05ae108817302d5088623d8aa0841b05cc2dd41ff82e616920fac4d1096107be06580b683db163c15941eb823202e20f4c11901d90796102815483af14342a3409f813e17920e6c51509e506fe28a8502836f08f453c41b3838e06c610a8162835f0e8401941998382084424a4197847a06820cac1a70339064e0bf811c831b068c2a04181834e15ba0bdc17b02bd059e19a82fa82cb069c09e415d866a0bda0abc1a9033d053e0d28154827f069409ec15503fe067a09dc1ad02a904de0bb8428826b0c4c15a412f86260ac2094c3130655048e4eb81ad122104860e481a0823b081c0a9411582ea054a086c20702a9042e0d3852d02a104260d3855c82070cec1644101942a267c11e8a3881ff081c2b040fd842a00d2072c1a701c708f40cf40e1842e05c206fc16d02e208bc0cc40d985b20b1206ac2db02fe2afa069c2d706560c2c182832f0589034616e82b2814f0c7405340cf86120da420840c587d20fc418340c185ae0b1a05fc341063a0c1205ec39b06f902be1518308815b0b5c15940a786460a2a045c30b05a60ac2040c445014d01f6222808a80f70f9c0604079832a0a6c0c9407788ee0a9a03ac445021901c60d4819c80d311541674055851e0a6c10f404d881e0782019c45105a100660a1814500d2006403882450099006603a806900aa00640718143028e05140728625045a0ed40a485ed0a6a013423f813907fa09ac019866d07b6094427185d70bb216bc08a836106ce079432f866909360a4a019c01904d601541fe807500d2038c0a18147028a0394312822d029217b429a804d027200cc1ec865f092e1274334829303da09342c44033809a01a402a801901c60394019826b07fa01d40a18147028a18941da85350272152a019c1450292050c2f6836106ce197c24b8668803301d429a805500d2013423f8149028604e40a2856b076a08b401980e107ba17f4122807107fa006400d836500fa01e42d7828303ca175c2718293093204d200cc05502860514034804d00660384122807107fa05242fe83dd00ea15ac1da8535027200641b0810a80330154034803301c2050c36e8145009a091403883fd07ba01d42b5822d076a14d423f843708760a8436f801900ee0aa403c848f092e04d4290845705d211341d64079828605242fe81390dd2167c1b3807a80ef050c0348055006603841ee80750ad608b41da80770a321b8a03bc09301a60e242ed855a8033050c36f86dd029217f41da8535086e10ec00b80190d820ac403b81f505e6170415b85db0dc6024c1c4403380d201542b58149028a17c4019801b0d3601e41ec83d70d3a0ac428c869e80f301540348143028a196c0a485f10ad60134122807104ea0ffc03a822d076a14d409c807903ea17242e585af022a0d841b3869d0d46126c24b867e80f305140a485f100d201542b5803300361a6c00c8671009a07b40f281e30d4619e43408469092202b2019c143028a01a4026824500e2015432d83ff029217c403a856b045a0ed429a847f027202bc05e86a300f20a0c0f286790936126434e8033026901e60a281390ad605242f881430cb60ffc05e86a304ea020403c40bd83da0d9c03c40af828a01a4026805507b20f5c1e3869d115a0c7c15a8894815b0a741508017032e059c220407980f2109c0a7807e810305240a285f108fe04e420e83610d3a126c24b867f026a04542ec84e280ef050c0a485fd0272115c234807680fb006c1b2807b8212109a03bc13d0dd101d603b805500d201d4070814301c61bac1ee804d08fe051421d82a1048a088c038813507fa097427185cd155e01ec13f859f0a56119c25383ac80f701d4034805501c603840a186eb044604d412e83dd009a11fc27185cd155e0514122807107fa01ec13e851a80f701d4034805501c603840a186eb044604d412e83dd009a11fc27185d9028a0914038853100ee04e408a807b04de048a03dc531028604e41508291022a09cc36681650176076203bc05500d201d4070814301c6)))) (q (q (q (ReplayFast.packedGroup 6 0x7ae1c580c2836b069c0d2892a80770dfc01d838082672954515823d1351030e06183cf06fd00b61c88575005a0af2054c343036902361cf8133003901261e580a8805307dc1b98049005202320f3c9a1148608f450d41e5857a0dac18241df874a07a41c0403388a6047c1d0803306f900de1e9803683330f3c0cc41a386420c6c012414f840e053a0b3c1e50399036e0fe816080630df41c0844500e6036c0268515071612d401882e708d901b61cb857c80a72a9c1e2816680430c2c0aa809b0132068c15580f9004201b402941dd834a15c20dfc2a5021d06ee4ab8a69066a29ba0c4c477031106d61a4802483570e2c1cc837a81d303a40b6419d82ee04720ccc3cb0049063e1868a7f05620e0c1698080809b145406d850904f20132019c3e90a5e00ca0c1c515088a01f4239837505d505a618784a882b305fc0a94149889209ea0a3c4430451029e1de80a6828b145427782630399050e28484130a0904e611e82028043032c010408986ee0222078c1ad034a28a2032c065069e03c2095c29503b103c61a280248103088c244808081df072407840c185b203ba048c0910181028610e8509018e028411941278a2a10fc040847303f2063a060c4f3046609ca057c2d7015e0302092c39104e20af2089cac10226097c1054119888a0832078c33b156d03be19982c481d71144073c3a107020df41688417081a0fa4297802481b711140df40c982e60b6c55f40c5862606a424640c386fe0df41e58399004902d6189849e815f0e5c2c982b281530e341bf409787720092049c39306f90246048863901261c92048c097012218ea053c3f106de0092051c4a305b60b74517409f8472102411e812b013e146a04ec1a5033902560d28914811728d41878a46810724bc11e890a80bf06a40d289d0806711540198417081a009200ec0c301920f0400e403d8262030a00cc01904ad00ee00c80c4806f0064057403180320912017c019014d00b600c81e6804b0064145401f8032092200ec23101b50066133825d0442006200dc47b08810066137829d0522006410f82a1003a006c0ec80ea8037006c012401d88560a442288260803710ec21582bf06ae006c0068011003a0a0400f80e701f620ca012c26f053a0a4410f8269110a020c0ef401f85420a440ec826f053a087c13488011086211c13a82150079007613288128033006c2298441052e0a84148823f00320974006847905fe11ec18081bb03060774140803b1002201c40882831015006e01680f1005a009400d8479003a111c220401d803a00b40da801b064a00940b4802f0fe6203c07380fb105a000c134801d005a00940b4802f101e06d400d83250fe6046421b8149028610ec0a382f30fa201bc2ff85e900be007c19785f9086a028a017c01d112a06d418584a9005a006c192802502d205140a3802f0f7a1f0415a80e7070603ec3e1800f01521f1c102814f0f9100be01882d304d200740128149028e00dc0028173014610d4034832f072e00bc121819903d500be0da802d00360c9401281690fb2200c2148806803b225401681b500360c943f18269004a05a440087b9061605240a18139028a051c00e87c5011600dc0b980050006210440d82b1056a054c04e83ab070a094c104809508e206ac31285e7024e04941b28158803b009444a81b5061612a44258447005a147400dc02d004a06d444a830b087610c41968001056a0e0c00d87c50952212c1bf8447005d006e44a802d086210ec0da832d001200940b4830b05620b4c15a826901de12a405a882d0ffe111c08c82cd003a0cbc00d805e816b0b4c13480cb003a0464127401d85a609a40a48143028e02d42f48397003a0b3c034862f088e028a127c383005a05a40da880f06fe111c17e82cc81df06d4185802d112a10ec218832d001200040128169056a0e0c13487c30f8204640738093049e02d2012c1b5112a10ec21880ef065a0004012825b112a00b40da830b056a0e0c1bf82ff00e50266065809881df09f40da80ef112a0c2c002825884fb03bc42b827d01de00b40da83250fe210a4439427d811603bc44a81b5061605240a38173006e09663e684a904b22272045c895011606d2077c02d020a03ba12cc02d020b11e403940ef836a2254185832b116900c644a8387036900b612e8431087606d419483270286051407782350292225412c8039061610ac01687cf10ee041425482b10342226c45482d3038200c2016c25d005a0f1455281b48063018c0184259886210ec0da8001065103ae0a4814300c500b60da84370856050c21d8431005a0ca2073c0e704d1010602080ea81d305cc21440e78232039c12c80e88063111c08d803081d304640744275908a071c42641e9878a0be20dac297052209040a1814501de0a5c148824104ba06d4444887f0292051413e81e90fc6014c0d1819e83d3225400c83c504d21fec00087d5020a22940f48169102906d614b82910482222443f803900320a5c150828504ea06d2142c27d003205240a28285034a0e8a142c85d04eb003c13a42838352038a140c7ed0fc61fac3fc87d904ff08f4090427d847a213a13ac3c5109e20cc11e8a9084d309bc41e40f1828605141e980f081470a7415080a2804b00e421b843b001a009202bc3a5070100f60a4814304d100ee0a48143028a) (ReplayFast.packedGroup 6 0x5be01c80a900ce00ec503809102de005201dc45303a600ec501416f88fe114c4ff831301c20cac502409180ce02a404880d7835e2822048c00d00ce02a406b8a070022024448c40d7805a280a048c0a900ce258406f81ad08fe003401580a908a60554102819b02e605bc50181b9042e001c0f2839101ae06fc04840e9805625d206fc0a91365019e01580a908a603a40c581d1049e075425284f5042205cc12a80010012095c085824d04b6046c03380df065e07dc0f7806284b7259c477825985b22afa12bc9790b3209b44be425584aa24942cc80bb125509560c48a38849f062c07480a9049e00040d78a3700b223c2127c24f035e24b2127c1af031228da0e8c18b01d202a44de80490b3209b44e1418b8152114c006818b09ea05040b989c5021610a4495418b815203a40738a5681d302a40748029149503a60548a4b0152012422981d30076042c52a40c781d20272054c0c7015213d40b9802903162884127823300120742127c4f502e600440e8c11d12c9062e06380a909ea05cc229818b0012042c0a98207017625c20c5c13f08a6042c05d8938818704fc49a40a9818e030c0008007015207440c5823283df045c0f74233942a062449141d1818e24d409f8a208153031c061800108a6074c01d80030152248c4b281d1145502a608580a8845f0b5c4c441ef845e02e2061c0c7018607bc51683330286030a0f7c1ef02860ccc482805914c507be006818b82860ccc09f893a8187062c0618a208317030c06388fb0316016452d41e1803e047c067418b801a00440c540c383a6114c01d80c3018e28ac47381e100b228520f0c00d0022248c0e889648187031c061816514c2016448140c3818e00340088165015325c40a78938807711e401d83cb079e02a40f08433073208cc06140c78092093c0638007017627442cc89c6818f012406389c703de094e13689d083df166412740c78092107c27a8173094a08440148453001a05044b9801112be23640638abf058207ba127c04900522732126c26d1469028e05182c4849309244e4424b88a6042a10fc33308e903a60e080e8819711e43f3407588a600ca034ca67095223e200fc1d300d201d40a2801e8167032c059418b949605c64b6814f126905b64d4821f133901a622480688053113c1a581d50052135208fc379009903860c5811f0b85019e0e980e102e2095406f81f700cd00a6033802902d909262538243809208fe07589ca84670efc281421d80020e941d38131001200720cbc3d30075031e4e689d108ea243a024c9d3009226ea015c3a5043a08cc01580a0817b0e2c05e4049835e273402480c707a62504076c577020501ae16c82c68093012412189c500d6000c000898f121e257c071823d03522a444e883c5047d01ae4e288d9131e0b640cb823d058a0b1c0e0832f072e01ac08b80ed0701090e024824300020f4c487803b06fe11e41c1813513a1090e02483d311b207ae16c80cf84d60e02063c9c5131e09fc4a0402b8056031a050c3a501420e9a052c0a506fd00be067802e809301244e3419985a6062c2e1410f8382065a07dc2d9048501264e980e7139a012423c87e7033101264e889bb138a00340dc801103ca0034024810f048e263c4af890f047a03ec0d486788333274c4d889c51376071c0f28197131d00b618f8049005902fe23d80bf007607ac0cc40ed878a03b2016c02d069909161cb855684870cec162423f88f200ea0f2c3d3154d068e1c881e5018502a623c80a903460c12115c0a9060508062308339039208ac09041a18402068211dc3d3153d016e23a831100e2016c2c3404d888a0132105c0eb0415079618c81e480bb101c02e423388a6092a048c08f0121028622980a084630f3412641138176281a052c113014a2b02089cac107ea044a0c6c1a70ae223a20c4c30f046e165c15a407780ee06340c44229838a0684100856682c7071c0b1405985b20b1c1cb859300b1083e00e837c841b05d406d4203866a050a03ec17309a201f20f8c1c500c10746103813a830f00cc22889a11346112c4d581d1030e07d4114899e83a3269c0c3c4450065039e0738aa6824b049416981068067061c019820f0451061e101803281cf0f14541406983a2061a019c99f0066039c4d18069134e166454789a9066605044d54069934601a44d0411f85ce07c2019c0e7134600cc4c789a1023e046c4d5820d0af229ea0d7c333028708bc1644069874206bc0a18068845f15e417d421f81fe2572073c991045e087c0738229800e049455382290ae908be10180e684530e741cc82f1085a0f5210fc0e7041f0e44092822305c615d41bf83ed012d07b60f688d2841b26ac54189a081cf267c4d180e70b3226a20f6c0011215047e4cc81671351039e08f80e7134605044d389a103ea26aa0a1c32f05a607b208fc11f0176268c4cc89a1028626aa0f6c2fb078a07b208fc11b0742013408f40db81b6054a0fac333151d059e0d3830d0af6059a0aec3a50061050e19981c703e904961c881250aea0af4205823a824f0c340ae403f888a1454039812708e60a3411781430a0a00fc0f0420980ea0822105c005030a004c0c14209828a083c0e6417d858e05f40b04203874215d20f8c16d03e201f20fec2d7020d04b61cb857480bb017409640978816025a0fcc1a5033d)) (q (ReplayFast.packedGroup 6 0x15c046801d0262169a017c23107a600bc0d5822a805f0f4c0d5802e80d3002c034409f81762922030c09f00c101a6002806881db29d405d8a7280d303b4034801311ed03b60768069002628e2076c01300d2285403480ed044203ea076c06901da03ee0728a6281db02ec52d8a611262225c44983110a4a06a40ab807101da0114128807b0472070c2ce40f1874a083a076c21302f20582070c071062211d40e0843d0b0d01a60708069011303ac521406981d6286c0348a6504420394535406992660c3c255806903be0b4c28a818f0112051c53440e7874a0132070c059118a016407088f3055223ec18782f70b420ac40ef832b120a061c16088cf0896145410a817c81c3239c073822111e2071c03888ef015e0382073c221120a03960e381a102c50136026838081c30414476408f85ae023a063c0eb017629aa051c3d301e502461178986811f0b644724089930e06cc535403b8076008a035c14b0045006e4a0823f009201ac23d81a3003501ae035801b803626ea037c0bb0091006e075801b00970124124401b81d6272c011844b0096006c4e6404b9362012c4e381fd139d012e08382d302321d72011c0231282008c037804b011e01244e689c7024e094a037c08f0046012c024847b138e02bc41189ce8097012c047802300d7014c4e6404b811e008c0c180488047012c4a5804b0046251c09f80011211012e035826d00de023c02580230406023c52d8a71067602240cc82c4811314fc536406f819601ae037808f0096008c0358a550112049c50181a7021615bc554406b80d6281c0488a530002113c50380c7125502462b78001036901ae044806b089e11ec000810b123204a44118a0480d70224125806b141214fc502408993fe069c0a88091032a05cc227852880df023c044806f057e29bc0dd814280df02240378023011e060c2298a7701c214fc539408980de023c044812704962882044c06f0046023c2298183021628b4070853f144d01be0258a610096008c0378969001224c40d6813d142901be103813b000224c2035c44901c1012e00380238096252c047820300460224035808f00960394051806f1495028e0518a3081cb008c47580a388f2065a044c08f040601ac025808f0112060c4758a31148e0b645018549148a171403a408980d6012c0478023057e02240518a31099a0362051c3d307020e5c16482c706760b6451b408991d623c41e980ec80d7023c029808f0096008c2ba8391002207941cb88eb0aae0824522404b8096023c03588c700b22532035c06b0096023c2ba8391072e231c2ab80e712b2255405d807480d7008c025808f12a207941e98381072e231c035894c8097023c1018023011e012c051808907a6060c54f8381072e040c531806f119a03fc0bf40a383ca004400681708097008c025808e80eb1454277814503b5012e03a804b067602240c18a2c8113296c02c88fa80970b2416283970096062a03ac1e5144101be1e981ea804701d44a580e500ea023c037802311e603c40448a5504da295a044c54914a228e40b38a4a80470e4400888f304122944006802280df023c072807501f623cc229851d011201bc07880a314a611ec41140fb825a060c52b40898302088452b402385b6008c083892680df091c51a81b5125606e409982d900de1ca4044860881470afc07d82ef065e028a07dca3514a6293423d80d281e3048407d810081cb01d4505402385b6008a03ac075127e01d404780f1128e0394463895112ae09b409280c112b1049611e81f9121200344a640f180ea03c44a3410f88f601ca078c0e50196255a03ac08f01e201d4092827f01ca05ac0a9833505f60f1454f80d9021e09b4482410f9196081c087415381ca054c13f8a7082d7039413f816b066a0bec1e28aa714c209b4531416b81ca29c40a9c26d14dd04960928a2111ce0b640a9855304da28aa092ca21024a2852078c08f02d603c40b688d301f626ac23d826d104626a42a489a682db267c008802d02d905ae04780f102d6016413f818301ca066c0658a5e833700b453b416b84fe05aa0bfc90108f2066a0b5c183120903c604788e700b203c20a9c0fb145903c60478a1500220034016812d0306258c490820701e20552096c12d0205008e0bf8022821f043c09c816b02a5066e47a80d3104623f20c5c8fb05b2296a0c3c8ff05b22972047c23f01d6023c5214183889e006a047c0eb011e253a06fc59914d1023e075808f14ca286c0c1820114d604f40d380de8307286c0f38187030603945344183824209b453540a98732060a047c0a90002023a0b7c4530a3a29a2047c0a901d6023c074c00912d5023e0758207011e03a423c882311f2056453340e994d2286c07f896a81af268411d896a815303ac49980a90892286c0d2856f003629aa054c0eb01aa02a406b893281bf09b453440d78006053c4b540a994ce24cc05488f881ab03ac50d40a9834a1512048ca37030228d2011c06f0045019e0758986807702a40158067007613d44ba8173012224640008009001a23844b0825913fd024605480df09ea05cc22981410336281a01dc03b00ce02a406b403b80ce02a401d809100122462048c03b0152019c04880df01d2258448c89ff0002238416c81e101aa281201dc0a900ce00ec503809102de000c4ff80b511c1) (ReplayFast.packedGroup 6 0xecc02e83030ae60c2c25082b505bd024600d80f3009100de043800d00ce01a401b80738442012201bc42308f2085401a8175088200dc03980f9027e07b2039c073144d021e048808701ed02460338091010e040c075800f14d5024606a8087812602440708093010e2882049c091001a019c00780930002040c482409380d2012409f8935035e24ea048c091001e024c0038059035e27aa049c069041a0122048c07713e6019c10a80c3009205d40b04067800e2604033809100b2233a048c0a101d6024c04889850442260a048c007000a02844c6803b0122024c052c22113e502464bb8091012a24f2048c0eb001e11ec26a8981061601cc04882b0814325dc033800500760394006406183920cec09080610965024e03382f5001e06bc4c640158092005400d4025801e028408e4015800e00940328014801f001c061802d0126029413681270246298452e8007018600b404980a5024e09b409180051302003c10180ff017a23dc06484f4814b0474016409380d203ac4f7800704da043407580de805b030c01680a50126129c0758599018e29a2052c007021a024e049803b000e029408980bb000e0594530411380a6276a052c1890b3202ec02c8903000224e2049c1190b3202bc4e8811b139d00b60038a15018604ac09480a5005a021c049800d12ca081c08a80e18002239a049c5990225021e0038232805b04a409580a50186001c54f8009078a000c01689ff046e2462016ca9f078a0024061802d01c208dc460402d81260e5c004812b0186001c0758087023600b2043c093072e002409580c3010e001c075802d805a155c10689d4825704a4075803b143504a60618007023a049c0028a1511ce289c0b4800b1245049e1368125830a082c03a83bd0b85030e5108125024e27cc02981290012030c4e6412980a627344b6813f040e24d408a800111f5049e09280eb00762992092c00714b6001c03b800504da03ac5328a6f031604bc0058934824716640578a72823b01a400640b381d602cc50040b1816203e44c540a5814a26b208cc007138d03e607c8052822f062448f410d81d62962085c11f00e904260d78a6280db170c036804c820f253c04a8a1a81ff001c0758969015e25aa07ac1850105025e2c580f480730c3c2d0403181d627744ed80af13bd003600389ed01d627bc00689f3006200e448b4031800e27b4006818913e5003600389ed001a245c01880f6801b03dc00088df001a01644f640318062025c4d84039800200e446f409793b2025c01b851d13f608844fe83d306fe0e0c1c0839701d627bc09a8917005e03fa04bc99101d627bc0058917015e27dc222851d012e27ea072c0e500a5040e0d98052812b08a4029407780d227ca01cc0c113fa276416c855313f60364197849f061601dc05789f6806300e405789f7020a27ec04a8313006103f6034823e81f308540718139029a108a070c00711c5026e00389da80fb001c4ff403f800e296200fc09b02b20e0c00f8a668063054403e848a803301a400c89b2805b283450b8169123500460298a02800f0e44008802d000e004c01180eb003e00ec4b589cb14ce290c0c988f8805b00c401f89f3005a079400689fb1322245c4ec80978352038c4f2403f8062001c46f80eb13de0e440068aa706fa245c1e283970aae0bec54189f7066a27f408d894313b203844fd403181d600c452180eb00620e4404b803f14cd025e0758069139603f41d38986806300c401fc007007d00c61c883a701f20aa4018897f1312067404b4031820600c4083800711fd041e07e80f9806201a400388d8806300c400b803f01f2040e0298a0a81f305d41c88011023a25bc16d82b903ae0452018c39106fe0f14034803106fa0e5c2ab82c7139e0b4c08782bd154a273207bc0eb13dd02ce02989dc813308d407a80f701f2045c04c81fb0165025609181a7012903fe081894281f709dc0958240819b13440a440bd92a2004c2cc894c8163069c07180188143001405040a98052008a052c0691375025e4ad8011130102360758001001a27bc4ec808d034e27ea046c009012e038c4c880a513e606bc04640a587a607ac4f64097821a2322046c9f913e216644f54087872601d2042c0eb14c9014e0758018806301a4121401994860064029800100b223ca00cc08500a624bc00c809d026e071c528810f14ad006600c8059010d006649781a5085204dc0aa8173040a062452285c3006203340e682e7073a0062043c8eb0312230a041c0a9009901be034806e80a728e45218087011a014c01681c500d2006c0ad809d03460794006847b048e020c0da81b902221c82029c08700d2023400d80970722014c04f83a7067625ec2b382c9016207c204bc0530212291a043c08d129500ce2258032810b01a44e240658462021a012c001046204c4107839f073600940428064810f029409883d1017a00940438064811b025c51c8391005a00342ba80070119025e51c80ff000e003401f8575072e01a402580fb02ea057c5208557149d00fe5538575072201d4034815b007e088c1718523012d03fe07f80bb020e000451a8a3101c22492083c0ff020e02ec0c68a34820f01a44de40ff8896003400381410aea0e44046c075072e02340da857101f7230c09b88ec811b01a44df88d70aae270200ec3a7074a))) (q (q (ReplayFast.packedGroup 6 0x140448017003e001400880eb01aa29a4015802713de079c03481910095005e002801f01d600ac50d894f012a27ba002c033007200c400b8005000e00ac00f8011129228d40778a328073001c002803f147100ce0188017000a0044019804900d2001c4f389e9007203bc4a14039800e01a40028042806700c400b80050066001c4ed801f015600fc03089428067005c0028053007e001c52e8051129900c6002800714c5005e00b8005000e016c4ff4017800a001c507400581d602bc0028031144a00cc4ea8069009200e408889450396005c00088e4802f01a4154801702ea0b6411380790e0d00e601880af007e2812018c039003e00ac018811d0092059401cc0af00a6277c019c03b0016001600280af126e2474494801f007e02ac0308906806300140198039002200c452a403980d200440058914806700141548011009200ec019803913c2023448a4039802200e402d8a06807305dc0088053007e1d744ab40338022288c52689f5007e02544a94005807200ec0198003006e0044526899b00820f4c00281eb11dd0106154808b065500e600180330022278401980030022014c5034033803e000c01b8011002a015c1e283d3046e29ba00ac0111351000e189857b06260ac400a851705ae0b64169803906260dfc1be840b091a06b401982f50006239400289b880070fb4008804108fa0f54012800f00062352019c31306fe00dc01940418882208c221804900d2001446d40338102010200ac2d7007200dc00a837f078a088c5418040802b00e416b82d9006e0dfc01983d3002a28941d3800e802b0b4c18980808007000c0028014806723444cb8005044200ca020ca1d07a6264a01cc31303520114062812f00f6175402781f30626127c16a82d70b0e06a403881e300fe15bc29e848a806f00e40158039003e0064008803b14aa02bc01b8a5080730064008800d00d2014c02f80e28033282c02080691376006418981ad093e239c2ca800312c90066515801181d6004400c803900d227ba01cc01101d6286c008800701d6296407580390022272c008801901d6011c07b813714cd011e0758011003202cc499801f074e0e0c533800101a223e201cc011003202cc00f811b01cd006601880890023004400c80318056007a008c01100de003200cc01101d6006402389af000e276c05d89e3006201dc01c800b122500c600381050061011e01d804700b209b4065809f0016062449640598076001402c80cb035e23aa02cc047094e00ec00380eb0182016406580f5148901660578047800e09b451b81af019628c2008c04700b2014c00389ff00220b64470805d140a02ec5048001123200e40828a028023011c02c805300ba281405d8a09000e27fc0678105078a004411b833312320364070405d808e016402980bb1412001c4ff81f5140611e406940598176011c003805900b600fc05780951299016e01f8947142a14fc51640598042289c010803f012a2552023c14b00760032021c9db007f008401f804100d201240138007008606dc01eca15015e289a013c01f00560e941d3821d0262011c01e835b01e2086c013806301f6076414a81bc808726640e3809d134e05ec0f64041803e00ac006403f803e0e9c1c1802114ea001c0568a62805f007c106815d11cd0086073801f805e007c01d800b004100d605f800e8043001c01a8021007e00bc00f826d0212296a010c041004200d402c800714c2007c017803b142a016c0218a5c80b704040ab404387a600141c0824511ed010601a8041000e296a020c0350042001c00f802f02b6010c02d821f0082284a02dc1af14bd010e17a800e808306a4188805b02ae01c414184750a4a010c17c823906620f6c0f1804080b3001c01a8a15005e007c01d80350042004c2c681c100e22982020c1cf0792121c2c1403580b2010401a801f015e00840c48a6c80b300d402c802f003e00ec23f80af000a23fc53680c101d90166017801f0076061400282a901d602ec0414035805e00d4020847910450106017801f024a00ea01bc1a9062604bc24582d3019900d60108035006e007c057803f11fe007c05a82d9015e0acc24f838306fe0f141e98133134a01040cf403f819600ba01bc01f005e001401d4035803e0084017803b000a00bc00f84530a3a02bc01a808f025e288a01ac02f003e00ec15480eb030a043c04140218042001c4984021803e016400f802f00760014462401f804203ac499800b003e00bc075804b0152003a010c0eb143603ac01f80eb005e00840b780eb03520c4c071819f134208d41e980968043021400f80eb139603ac009818914b1007e07580d5000e007c1038035047a008452c818901ae299201ac0d503f2008600f820701d603a4499401f805e0354033802103f201ac07589330002002447c801f12d500860178453006a1474003806701d629640f38a65031224cc000800911f225ac04c802103d100d606a80eb02aa069c534402f81d600d450d8067010e003401a80fd01d603e44d0810701ae00bc0a78932806b001c0338087001a00d4110842302e601b201ac087001a01a40338073042a00dc01a8a5c806f021c006806900ce00dc039805d01d602bc4d380b1144d017603483d30122037410a820d06fe0e041c183970362108c16480b7058e02e40bb832f06b2) (ReplayFast.packedGroup 4 0x286c009c00f0026003400ac16500a5004e00680690002243c003800d001e01a40098003138d004e07e800c801f0034008806913a2001c0008011001e247c0758a19142200644ca8013022e287a009c0a30009003e0078001002224e2007c007001a014c00f8001000a004407581dd14c2240c534803700ca0052006c00b0019002600282f50049000600280bf0002002400e80350009002e0158005001600a4007400b804600140c18024800b009c0028021002e002c00981ff0022278400389db000600fa009c013002e002c0028027004200cc46e40138072005c0094039804e0b6406780050022042a019c2190075005e00280270042014c00389ff0022005c470810b03d5005e002802100a6001c000803280170014010800b002e014c03e40178016004e01c80050042026a005c005004e0084009803900222784001800b055203ac01f801701060154116403f8002244a009c2a9000a009c01080530066004403a811f03d60004470400b80720014013802100d200444f0800b0026244c00189da8073009c01d800500220492019c005004e0084018c011140e27fc0018918804f00140138449002203ac015801f147e001c51785150b3228ec092804d00ea008c1ce8399071e00c41bc822a8063029c11240278166007c00bc0e7000b)) (q (ReplayFast.packedGroup 2 0x240068003005e036c0bb8a268013003400580150005000600080eb129e002406a400b800200444ab80111456002604a800c80070014000801b00d2002c05280010012006a000c013001a01a40008017001e03ac4db890d0006001c4da4017801a005c0038019002600bc01e401980260004018401781d6) (ReplayFast.packedGroup 0 0x9000200140018007017e002c01840038006052c01680048017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17993 : (runProg 6 (evenMask 217) (s17993,get4 s17993 0) p17993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h66 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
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
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s17993 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z6110,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u57 Z1267 57),(R (R Z7634 u85 85) u89 89),(R u57 Z1267 57),(R u57 Z1267 57)⟩,(R u48 Z2407 48),Z4775⟩,⟨⟨Z379,(R (R (R Z6492 u61 61) u85 85) u125 125),Z379,Z379⟩,(R u32 Z1632 32),Z2748,Z5104⟩,⟨⟨Z679,Z6874,Z679,Z679⟩,Z1911,(R u123 Z3045 123),Z5305⟩,⟨⟨Z1015,(R (R Z7361 u61 61) u125 125),Z1015,Z1015⟩,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3533,Z5724⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z6182,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1419 32),(R (R (R Z7666 u61 61) u85 85) u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2466 48),Z4875⟩,⟨⟨(R u66 Z500 66),Z6584,(R u66 Z500 66),(R u66 Z500 66)⟩,(R u96 Z1655 96),(R Z2782 u114 114),Z5143⟩,⟨⟨Z739,(R Z6978 u85 85),Z739,Z739⟩,Z1958,(R Z3184 u58 58),Z5420⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z7460 u61 61) u125 125),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,(R u123 (R u105 Z2229 105) 123),Z3710,Z5815⟩⟩,⟨⟨⟨Z267,Z6294,Z267,Z267⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7701 u89 89),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4981⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6719 u85 85),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1770,Z2827,Z5197⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7094 u61 61) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2006,Z3331,Z5537⟩,⟨⟨Z1148,(R Z7516 u89 89),Z1148,Z1148⟩,(R u112 Z2281 112),Z3859,Z5958⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6402 u85 85),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1556 96),(R (R Z7762 u61 61) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5065⟩,⟨⟨Z622,(R (R Z6818 u85 85) u89 89),Z622,Z622⟩,Z1854,Z2890,Z5260⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z7227 u85 85) u89 89),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,(R u48 Z2045 48),Z3437,Z5586⟩,⟨⟨(R Z1200 u85 85),(R Z7583 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2361 48),Z3883,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z6124 u85 85),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1321,(R (R Z7639 u85 85) u89 89),Z1321,Z1321⟩,(R u48 Z2411 48),Z4802⟩,⟨⟨Z401,(R (R (R Z6530 u61 61) u89 89) u125 125),Z401,Z401⟩,(R u32 Z1642 32),(R (R (R Z2755 u50 50) u53 53) u182 182),Z5110⟩,⟨⟨Z695,(R (R Z6900 u61 61) u125 125),Z695,Z695⟩,(R (R Z1923 u69 69) u97 97),(R u123 (R Z3049 u121 121) 123),Z5332⟩,⟨⟨Z1024,(R (R Z7387 u61 61) u125 125),Z1024,Z1024⟩,(R Z2162 u58 58),Z3614,Z5743⟩⟩,⟨⟨⟨(R u66 Z179 66),Z6196,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1430 32),(R Z7678 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2475 112),Z4910⟩,⟨⟨(R Z508 u73 73),Z6606,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1712,Z2795,Z5147⟩,⟨⟨Z745,(R Z6986 u89 89),Z745,Z745⟩,Z1972,(R (R Z3234 u59 59) u61 61),Z5454⟩,⟨⟨Z1105,(R (R Z7482 u61 61) u125 125),Z1105,Z1105⟩,(R u48 Z2249 48),Z3759,Z5849⟩⟩,⟨⟨⟨(R u66 Z286 66),Z6310,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7708 u89 89),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u113 Z2605 113),Z5007⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6751,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z2833,Z5217⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7118 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2018,Z3339,Z5547⟩,⟨⟨Z1164,Z7535,Z1164,Z1164⟩,(R (R Z2318 u41 41) u61 61),Z3863,(R Z5982 u85 85)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6436,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1575 32),(R (R Z7790 u61 61) u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2673,Z5069⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6829 u89 89),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,Z1865,(R u122 Z2985 122),Z5264⟩,⟨⟨Z980,(R (R Z7256 u61 61) u125 125),Z980,Z980⟩,(R u112 Z2058 112),Z3454,Z5649⟩,⟨⟨(R u32 Z1218 32),Z7592,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2375 112),Z4734,Z6050⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z6150,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1360,(R Z7647 u85 85),Z1360,Z1360⟩,(R u112 Z2432 112),Z4818⟩,⟨⟨Z471,Z6552,Z471,Z471⟩,(R u96 Z1646 96),Z2764,Z5122⟩,⟨⟨Z720,(R Z6959 u85 85),Z720,Z720⟩,Z1934,(R Z3077 u59 59),Z5362⟩,⟨⟨Z1037,(R (R Z7422 u61 61) u125 125),Z1037,Z1037⟩,(R u122 (R u105 Z2170 105) 122),Z3618,Z5749⟩⟩,⟨⟨⟨Z185,Z6216,Z185,Z185⟩,⟨(R u96 Z1445 96),(R Z7689 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2480 112),Z4926⟩,⟨⟨Z531,Z6656,Z531,Z531⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R Z2810 u51 51) u53 53) u183 183),Z5167⟩,⟨⟨Z761,(R (R Z7000 u61 61) u125 125),Z761,Z761⟩,Z1988,(R u48 (R u32 Z3274 32) 48),Z5484⟩,⟨⟨Z1121,(R (R Z7500 u61 61) u125 125),Z1121,Z1121⟩,(R u48 Z2259 48),Z3763,Z5871⟩⟩,⟨⟨⟨Z293,(R (R Z6348 u61 61) u125 125),Z293,Z293⟩,⟨(R u32 Z1523 32),(R (R (R Z7722 u61 61) u89 89) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u123 (R u113 Z2615 113) 123),Z5028⟩,⟨⟨Z590,(R Z6781 u85 85),Z590,Z590⟩,(R (R Z1817 u67 67) u97 97),Z2840,Z5236⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z7151 u61 61) u125 125),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,Z2024,Z3394,Z5562⟩,⟨⟨Z1180,(R (R Z7560 u61 61) u125 125),Z1180,Z1180⟩,(R u105 Z2334 105),Z3875,Z6006⟩⟩,⟨⟨⟨Z356,(R (R Z6452 u85 85) u89 89),Z356,Z356⟩,⟨(R u32 Z1580 32),(R (R Z7814 u61 61) u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2677 u114 114),Z5077⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6835 u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1869,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5272⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7286 u61 61) u125 125),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u112 Z2070 112),Z3462,Z5683⟩,⟨⟨(R u96 Z1236 96),Z7608,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2385 112),Z4757,Z6066⟩⟩⟩,⟨⟨⟨⟨Z158,Z6170,Z158,Z158⟩,⟨(R u123 Z1404 123),(R Z7655 u85 85),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u48 Z2458 48),Z4861⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R (R Z6568 u61 61) u125 125),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,(R u96 Z1651 96),Z2775,Z5137⟩,⟨⟨Z735,(R (R Z6971 u85 85) u89 89),Z735,Z735⟩,Z1951,(R (R Z3179 u58 58) u61 61),Z5389⟩,⟨⟨Z1041,(R (R (R Z7433 u61 61) u85 85) u125 125),Z1041,Z1041⟩,(R u123 (R u105 Z2218 105) 123),Z3675,Z5767⟩⟩,⟨⟨⟨Z247,Z6254,Z247,Z247⟩,⟨Z1477,(R (R (R Z7696 u61 61) u89 89) u125 125),Z1477,Z1477⟩,(R u112 Z2484 112),Z4953⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R Z6686 u61 61) u125 125),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,(R u66 Z1753 66),Z2820,Z5184⟩,⟨⟨Z777,(R (R Z7030 u61 61) u125 125),Z777,Z777⟩,Z1993,(R u112 (R u96 Z3300 96) 112),Z5511⟩,⟨⟨(R Z1144 u85 85),(R Z7506 u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u112 Z2273 112),Z3829,Z5895⟩⟩,⟨⟨⟨Z309,Z6380,Z309,Z309⟩,⟨(R u32 Z1533 32),(R (R Z7740 u61 61) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2645,Z5060⟩,⟨⟨Z616,(R (R Z6805 u61 61) u125 125),Z616,Z616⟩,Z1822,Z2864,Z5253⟩,⟨⟨(R u66 Z923 66),(R (R Z7169 u61 61) u125 125),(R u66 Z923 66),(R u66 Z923 66)⟩,(R u48 Z2035 48),Z3432,Z5580⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7577 u61 61) u85 85) u125 125),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2350 48),Z3879,Z6030⟩⟩,⟨⟨⟨Z365,(R Z6464 u85 85),Z365,Z365⟩,(R u96 Z1605 96),(R u113 Z2713 113),Z5091⟩,⟨⟨Z671,(R (R Z6855 u61 61) u125 125),Z671,Z671⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R u123 Z3031 123),Z5293⟩,⟨⟨Z997,(R Z7343 u89 89),Z997,Z997⟩,(R u105 Z2110 105),Z3509,Z5706⟩,⟨⟨(R u96 Z1245 96),Z7623,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2402 48),Z4768,Z6086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z6114,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z7635 u85 85) u89 89),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,(R u48 Z2408 48),Z4779⟩,⟨⟨Z380,(R Z6494 u89 89),Z380,Z380⟩,(R u32 Z1633 32),Z2749,Z5105⟩,⟨⟨Z680,(R (R Z6877 u61 61) u125 125),Z680,Z680⟩,(R (R Z1919 u69 69) u97 97),(R u123 (R Z3046 u121 121) 123),Z5306⟩,⟨⟨Z1018,Z7362,Z1018,Z1018⟩,Z2136,Z3538,Z5727⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z6184,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1420 32),(R Z7673 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2467 48),Z4900⟩,⟨⟨Z501,Z6586,Z501,Z501⟩,(R u96 Z1656 96),(R Z2783 u114 114),Z5144⟩,⟨⟨Z740,(R (R (R Z6981 u61 61) u85 85) u125 125),Z740,Z740⟩,Z1959,(R u122 Z3201 122),Z5422⟩,⟨⟨Z1095,(R (R Z7467 u61 61) u125 125),Z1095,Z1095⟩,(R u105 Z2230 105),Z3715,Z5816⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z6298,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R (R Z7704 u61 61) u89 89) u125 125),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u113 Z2602 113),Z4992⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6720 u89 89),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R (R Z1786 u33 33) u51 51) u163 163),Z2828,Z5198⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7106 u61 61) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2007,Z3333,Z5538⟩,⟨⟨Z1149,(R Z7517 u89 89),Z1149,Z1149⟩,(R u112 Z2287 112),Z3860,Z5962⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6404 u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R (R Z7765 u61 61) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2664,Z5066⟩,⟨⟨Z628,(R Z6819 u85 85),Z628,Z628⟩,Z1856,Z2891,Z5261⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z7234 u85 85),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R u48 Z2047 48),Z3439,Z5597⟩,⟨⟨(R u32 Z1209 32),(R Z7584 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2362 48),Z3885,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z6126 u89 89),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z1333 u58 58),(R (R (R (R Z7642 u61 61) u85 85) u89 89) u125 125),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u112 Z2428 112),Z4805⟩,⟨⟨Z403,(R (R (R Z6532 u61 61) u89 89) u125 125),Z403,Z403⟩,(R u96 Z1643 96),(R (R (R Z2757 u50 50) u53 53) u182 182),Z5111⟩,⟨⟨Z697,(R (R Z6945 u61 61) u125 125),Z697,Z697⟩,Z1924,(R u123 (R Z3051 u121 121) 123),Z5336⟩,⟨⟨Z1025,(R (R Z7391 u61 61) u125 125),Z1025,Z1025⟩,(R u122 (R u105 Z2165 105) 122),Z3615,Z5744⟩⟩,⟨⟨⟨(R u66 Z181 66),Z6202,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1431 32),(R (R (R Z7681 u61 61) u85 85) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2476 112),Z4911⟩,⟨⟨Z512,Z6608,Z512,Z512⟩,Z1723,Z2796,Z5152⟩,⟨⟨Z747,(R Z6987 u89 89),Z747,Z747⟩,Z1974,(R Z3236 u59 59),Z5455⟩,⟨⟨Z1107,(R (R Z7485 u61 61) u125 125),Z1107,Z1107⟩,(R u48 Z2253 48),Z3760,Z5859⟩⟩,⟨⟨⟨Z287,Z6326,Z287,Z287⟩,⟨(R u32 Z1520 32),(R (R (R Z7711 u61 61) u89 89) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u123 (R u113 Z2612 113) 123),Z5014⟩,⟨⟨Z567,Z6759,Z567,Z567⟩,Z1796,Z2834,Z5223⟩,⟨⟨Z883,(R (R (R Z7127 u61 61) u89 89) u125 125),Z883,Z883⟩,Z2019,Z3341,Z5548⟩,⟨⟨Z1167,(R (R Z7538 u61 61) u125 125),Z1167,Z1167⟩,(R u105 Z2326 105),Z3864,Z5990⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6446 u61 61) u125 125),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R (R Z7793 u61 61) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2674,Z5070⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6831 u89 89),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,Z1866,(R u122 Z2988 122),Z5265⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7264 u61 61) u125 125),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u112 Z2061 112),Z3455,Z5658⟩,⟨⟨(R u32 Z1219 32),Z7593,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2376 112),Z4741,(R Z6054 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z6154,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1362,(R Z7648 u85 85),Z1362,Z1362⟩,(R u112 Z2433 112),Z4828⟩,⟨⟨Z472,(R (R Z6565 u61 61) u125 125),Z472,Z472⟩,(R u96 Z1647 96),Z2769,Z5127⟩,⟨⟨Z721,(R Z6960 u89 89),Z721,Z721⟩,Z1943,(R Z3078 u58 58),Z5368⟩,⟨⟨Z1038,(R Z7428 u85 85),Z1038,Z1038⟩,(R u122 (R u105 Z2172 105) 122),Z3619,Z5760⟩⟩,⟨⟨⟨Z186,(R (R Z6230 u61 61) u125 125),Z186,Z186⟩,⟨(R u96 Z1458 96),(R Z7691 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2481 112),Z4927⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z6660,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z2813 u51 51) u53 53) u183 183),Z5173⟩,⟨⟨Z768,(R (R Z7008 u61 61) u125 125),Z768,Z768⟩,Z1989,(R u48 (R u32 Z3280 32) 48),Z5487⟩,⟨⟨Z1140,(R (R Z7501 u85 85) u89 89),Z1140,Z1140⟩,(R u48 Z2260 48),Z3764,Z5879⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6354 u85 85),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1530 32),(R Z7723 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u123 (R u113 Z2616 113) 123),Z5053⟩,⟨⟨Z591,(R (R Z6792 u61 61) u125 125),Z591,Z591⟩,Z1818,Z2841,Z5237⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z7158,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,Z2025,Z3395,Z5563⟩,⟨⟨Z1191,(R (R Z7563 u61 61) u125 125),Z1191,Z1191⟩,(R u105 Z2339 105),Z3876,Z6012⟩⟩,⟨⟨⟨Z357,(R Z6458 u85 85),Z357,Z357⟩,⟨(R u32 Z1581 32),(R (R Z7836 u61 61) u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2678 u114 114),Z5078⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6838 u61 61) u89 89) u125 125),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1870,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5277⟩,⟨⟨Z989,(R (R Z7319 u61 61) u125 125),Z989,Z989⟩,(R u112 Z2071 112),Z3463,Z5686⟩,⟨⟨(R u96 Z1238 96),(R (R Z7611 u61 61) u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2386 112),Z4758,Z6078⟩⟩⟩,⟨⟨⟨⟨Z159,Z6174,Z159,Z159⟩,⟨(R u123 Z1405 123),(R (R (R Z7659 u61 61) u85 85) u125 125),(R u123 Z1405 123),(R u123 Z1405 123)⟩,(R u48 Z2461 48),Z4862⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z6570,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,(R u96 Z1652 96),Z2776,Z5138⟩,⟨⟨Z736,(R Z6973 u85 85),Z736,Z736⟩,Z1953,(R (R Z3180 u58 58) u61 61),Z5393⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z7439 u89 89),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,(R u105 Z2219 105),Z3677,Z5785⟩⟩,⟨⟨⟨Z261,Z6276,Z261,Z261⟩,⟨Z1480,(R Z7697 u89 89),Z1480,Z1480⟩,(R u112 Z2485 112),Z4959⟩,⟨⟨Z544,(R (R Z6688 u61 61) u125 125),Z544,Z544⟩,(R u66 Z1756 66),Z2821,Z5185⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7033 u61 61) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1996,(R u112 (R u96 Z3306 96) 112),Z5524⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z7511 u61 61) u85 85) u125 125),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u112 Z2275 112),Z3830,(R (R Z5951 u61 61) u125 125)⟩⟩,⟨⟨⟨Z310,Z6384,Z310,Z310⟩,⟨(R u32 Z1534 32),(R (R Z7747 u61 61) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2646,Z5062⟩,⟨⟨Z617,(R Z6806 u85 85),Z617,Z617⟩,Z1828,Z2865,Z5257⟩,⟨⟨Z936,(R (R Z7187 u61 61) u125 125),Z936,Z936⟩,(R u48 Z2038 48),Z3433,Z5581⟩,⟨⟨(R Z1197 u85 85),(R Z7578 u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2351 48),Z3880,Z6034⟩⟩,⟨⟨⟨Z374,(R Z6476 u85 85),Z374,Z374⟩,(R u32 Z1627 32),(R u113 Z2719 113),Z5095⟩,⟨⟨Z676,(R (R Z6862 u61 61) u125 125),Z676,Z676⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R u123 Z3032 123),Z5298⟩,⟨⟨Z999,(R Z7345 u89 89),Z999,Z999⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3510,Z5707⟩,⟨⟨Z1255,(R (R Z7626 u61 61) u125 125),Z1255,Z1255⟩,(R u48 Z2403 48),Z4769,(R (R Z6098 u61 61) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z6118,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1307,(R (R Z7637 u85 85) u89 89),Z1307,Z1307⟩,(R u48 Z2409 48),Z4789⟩,⟨⟨Z383,(R Z6498 u89 89),Z383,Z383⟩,(R u32 Z1636 32),Z2750,Z5106⟩,⟨⟨Z693,(R (R Z6880 u61 61) u125 125),Z693,Z693⟩,(R (R Z1920 u69 69) u97 97),(R u123 (R Z3047 u121 121) 123),Z5309⟩,⟨⟨Z1019,Z7366,Z1019,Z1019⟩,Z2154,Z3542,Z5728⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z6186 u85 85),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1425 32),(R Z7674 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2468 48),Z4904⟩,⟨⟨(R u66 Z503 66),(R (R Z6598 u61 61) u125 125),(R u66 Z503 66),(R u66 Z503 66)⟩,(R u96 Z1657 96),(R Z2786 u114 114),Z5145⟩,⟨⟨Z741,(R Z6982 u89 89),Z741,Z741⟩,Z1960,(R Z3208 u125 125),Z5436⟩,⟨⟨Z1101,Z7474,Z1101,Z1101⟩,(R u123 (R u105 Z2231 105) 123),Z3735,Z5832⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6302 u85 85),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z7706 u89 89),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u123 (R u113 Z2603 113) 123),Z5001⟩,⟨⟨(R Z561 u73 73),(R (R Z6730 u61 61) u125 125),(R Z561 u73 73),(R Z561 u73 73)⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z2830,Z5203⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7112 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2013,Z3335,Z5541⟩,⟨⟨Z1160,(R (R (R Z7521 u61 61) u89 89) u125 125),Z1160,Z1160⟩,Z2295,Z3861,Z5970⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6410,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1573 32),(R (R Z7775 u61 61) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2671,Z5067⟩,⟨⟨Z634,(R Z6823 u85 85),Z634,Z634⟩,Z1860,Z2892,Z5262⟩,⟨⟨Z967,(R (R (R Z7237 u61 61) u85 85) u125 125),Z967,Z967⟩,(R u48 Z2048 48),Z3451,Z5603⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7587 u61 61) u89 89) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2363 48),Z3886,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6134,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u122 Z1353 122),(R Z7643 u85 85),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u112 Z2429 112),Z4814⟩,⟨⟨Z405,Z6536,Z405,Z405⟩,(R u96 Z1644 96),(R (R (R Z2759 u50 50) u53 53) u182 182),Z5114⟩,⟨⟨Z706,(R Z6947 u85 85),Z706,Z706⟩,Z1930,Z3052,Z5337⟩,⟨⟨Z1031,(R (R Z7394 u61 61) u125 125),Z1031,Z1031⟩,(R u105 Z2167 105),Z3616,Z5745⟩⟩,⟨⟨⟨(R u66 Z183 66),Z6210,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1432 32),(R (R (R Z7684 u61 61) u85 85) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2478 112),Z4916⟩,⟨⟨Z518,(R (R Z6626 u61 61) u125 125),Z518,Z518⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),Z2797,Z5160⟩,⟨⟨Z748,(R Z6988 u89 89),Z748,Z748⟩,Z1976,(R Z3261 u125 125),Z5459⟩,⟨⟨Z1114,(R Z7489 u85 85),Z1114,Z1114⟩,(R u48 Z2254 48),Z3761,Z5865⟩⟩,⟨⟨⟨Z289,Z6334,Z289,Z289⟩,⟨(R u32 Z1521 32),(R Z7718 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2613 113),Z5015⟩,⟨⟨Z573,Z6760,Z573,Z573⟩,(R (R Z1814 u67 67) u97 97),Z2835,Z5224⟩,⟨⟨Z894,(R (R Z7136 u61 61) u125 125),Z894,Z894⟩,Z2022,Z3392,Z5550⟩,⟨⟨Z1168,(R (R Z7545 u61 61) u125 125),Z1168,Z1168⟩,(R u105 Z2328 105),Z3873,Z5994⟩⟩,⟨⟨⟨Z353,(R (R Z6448 u61 61) u125 125),Z353,Z353⟩,⟨(R u32 Z1578 32),(R (R Z7807 u61 61) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2675 u114 114),Z5071⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6833 u89 89),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1867,(R u122 Z2991 122),Z5266⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7271 u61 61) u125 125),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u112 Z2064 112),Z3456,Z5671⟩,⟨⟨(R u32 Z1221 32),(R (R Z7596 u61 61) u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2377 112),Z4751,(R Z6058 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R Z6166 u61 61) u125 125),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1374,(R (R (R Z7651 u61 61) u85 85) u125 125),Z1374,Z1374⟩,(R u48 Z2456 48),Z4848⟩,⟨⟨Z475,(R (R Z6566 u61 61) u125 125),Z475,Z475⟩,(R u96 Z1649 96),Z2770,Z5128⟩,⟨⟨Z723,Z6966,Z723,Z723⟩,Z1948,(R u123 (R u122 Z3080 122) 123),Z5374⟩,⟨⟨Z1039,(R Z7429 u85 85),Z1039,Z1039⟩,(R u122 Z2182 122),Z3620,Z5764⟩⟩,⟨⟨⟨Z187,Z6238,Z187,Z187⟩,⟨Z1466,(R Z7692 u89 89),Z1466,Z1466⟩,(R u112 Z2482 112),Z4932⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R (R Z6670 u61 61) u125 125),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z2815,Z5178⟩,⟨⟨Z773,(R (R Z7015 u61 61) u125 125),Z773,Z773⟩,Z1990,(R u48 (R u32 Z3283 32) 48),Z5505⟩,⟨⟨(R Z1142 u85 85),(R Z7502 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2261 48),Z3827,Z5883⟩⟩,⟨⟨⟨Z300,Z6362,Z300,Z300⟩,⟨(R u32 Z1531 32),(R (R (R Z7726 u61 61) u89 89) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2617 113),Z5058⟩,⟨⟨Z593,(R Z6794 u85 85),Z593,Z593⟩,Z1819,Z2847,Z5242⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z7162 u61 61) u125 125),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,Z2027,Z3397,Z5564⟩,⟨⟨Z1193,(R Z7572 u85 85),Z1193,Z1193⟩,(R Z2345 u125 125),Z3877,(R (R Z6026 u61 61) u125 125)⟩⟩,⟨⟨⟨Z359,(R Z6460 u85 85),Z359,Z359⟩,⟨(R u32 Z1582 32),(R (R Z7839 u61 61) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2680 u114 114),Z5083⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6844,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1871,(R u122 (R Z2998 u114 114) 122),Z5280⟩,⟨⟨Z992,(R (R Z7332 u85 85) u89 89),Z992,Z992⟩,(R u112 Z2073 112),Z3465,Z5692⟩,⟨⟨(R u96 Z1242 96),Z7618,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2387 112),Z4760,Z6080⟩⟩⟩,⟨⟨⟨⟨Z160,Z6178,Z160,Z160⟩,⟨(R u123 Z1406 123),(R Z7661 u85 85),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u48 Z2462 48),Z4863⟩,⟨⟨(R u66 Z496 66),Z6578,(R u66 Z496 66),(R u66 Z496 66)⟩,(R u96 Z1653 96),Z2780,Z5139⟩,⟨⟨Z737,(R Z6976 u85 85),Z737,Z737⟩,Z1954,(R (R Z3181 u58 58) u61 61),Z5394⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R Z7443 u61 61) u89 89) u125 125),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,(R u123 (R u105 Z2227 105) 123),Z3684,Z5810⟩⟩,⟨⟨⟨Z262,(R (R Z6290 u61 61) u125 125),Z262,Z262⟩,⟨Z1483,(R Z7699 u89 89),Z1483,Z1483⟩,(R u112 Z2487 112),Z4969⟩,⟨⟨Z545,(R (R Z6698 u61 61) u125 125),Z545,Z545⟩,(R (R Z1759 u97 97) u114 114),Z2822,Z5186⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7067 u61 61) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1997,(R u112 (R u96 Z3309 96) 112),Z5528⟩,⟨⟨(R Z1146 u85 85),(R Z7512 u89 89),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u112 Z2279 112),Z3831,Z5954⟩⟩,⟨⟨⟨Z320,(R (R Z6398 u61 61) u125 125),Z320,Z320⟩,⟨(R u32 Z1535 32),(R (R Z7758 u61 61) u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2647,Z5063⟩,⟨⟨Z618,(R Z6807 u89 89),Z618,Z618⟩,Z1834,Z2866,Z5258⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R (R Z7201 u61 61) u125 125),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,(R u48 Z2039 48),Z3434,Z5583⟩,⟨⟨(R Z1198 u85 85),(R Z7579 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2352 48),Z3881,Z6036⟩⟩,⟨⟨⟨Z377,(R Z6480 u85 85),Z377,Z377⟩,(R u32 Z1628 32),(R (R Z2731 u85 85) u125 125),Z5097⟩,⟨⟨Z677,Z6870,Z677,Z677⟩,Z1899,(R u123 Z3035 123),Z5303⟩,⟨⟨Z1001,(R Z7348 u89 89),Z1001,Z1001⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3512,Z5712⟩,⟨⟨(R u57 Z1258 57),(R (R Z7629 u61 61) u125 125),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u48 Z2404 48),Z4773,(R (R Z6100 u61 61) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z6122 u85 85),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1315,(R (R Z7638 u85 85) u89 89),Z1315,Z1315⟩,(R u48 Z2410 48),Z4799⟩,⟨⟨Z386,(R Z6516 u89 89),Z386,Z386⟩,(R u32 Z1638 32),Z2754,Z5107⟩,⟨⟨Z694,Z6895,Z694,Z694⟩,(R (R Z1922 u69 69) u97 97),(R u123 (R Z3048 u121 121) 123),Z5330⟩,⟨⟨Z1022,(R (R Z7369 u61 61) u125 125),Z1022,Z1022⟩,(R (R Z2159 u41 41) u58 58),Z3566,Z5733⟩⟩,⟨⟨⟨(R u66 Z178 66),Z6194,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u32 Z1426 32),(R (R (R Z7677 u61 61) u85 85) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2471 48),Z4906⟩,⟨⟨Z504,(R (R Z6600 u61 61) u125 125),Z504,Z504⟩,(R u96 Z1658 96),Z2787,Z5146⟩,⟨⟨Z742,(R Z6984 u89 89),Z742,Z742⟩,Z1971,(R (R Z3233 u59 59) u61 61),Z5453⟩,⟨⟨Z1102,(R (R Z7478 u61 61) u125 125),Z1102,Z1102⟩,(R u48 Z2248 48),Z3758,Z5836⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z6306 u89 89),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z7707 u89 89),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u113 Z2604 113),Z5002⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6747 u61 61) u125 125),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z2831,Z5211⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7117 u61 61) u85 85) u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2016,Z3337,Z5543⟩,⟨⟨Z1161,(R (R Z7530 u61 61) u125 125),Z1161,Z1161⟩,Z2304,Z3862,Z5974⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6414,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R (R Z7786 u61 61) u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2672,Z5068⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z6828 u61 61) u85 85) u125 125),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,Z1863,(R u122 Z2984 122),Z5263⟩,⟨⟨Z969,(R Z7243 u89 89),Z969,Z969⟩,(R u48 Z2050 48),Z3452,Z5624⟩,⟨⟨(R u32 Z1216 32),Z7591,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2364 48),Z4733,Z6048⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z6146,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1354 u89 89),(R Z7646 u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u112 Z2430 112),Z4817⟩,⟨⟨Z459,Z6546,Z459,Z459⟩,(R u96 Z1645 96),Z2763,Z5116⟩,⟨⟨Z719,(R (R Z6958 u61 61) u125 125),Z719,Z719⟩,Z1931,(R (R Z3075 u58 58) u59 59),Z5342⟩,⟨⟨Z1036,(R (R Z7410 u61 61) u125 125),Z1036,Z1036⟩,(R u122 (R u105 Z2168 105) 122),Z3617,Z5746⟩⟩,⟨⟨⟨Z184,Z6212,Z184,Z184⟩,⟨(R u96 Z1444 96),(R Z7688 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2479 112),Z4921⟩,⟨⟨Z519,(R (R Z6628 u61 61) u125 125),Z519,Z519⟩,(R (R (R Z1734 u2 2) u33 33) u162 162),Z2807,Z5164⟩,⟨⟨Z749,(R (R (R Z6991 u61 61) u89 89) u125 125),Z749,Z749⟩,Z1977,Z3264,Z5480⟩,⟨⟨Z1119,(R Z7490 u89 89),Z1119,Z1119⟩,(R u48 Z2255 48),Z3762,Z5870⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z6346 u61 61) u125 125),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u32 Z1522 32),(R Z7719 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2614 113),Z5016⟩,⟨⟨Z588,(R (R Z6778 u61 61) u125 125),Z588,Z588⟩,(R (R Z1815 u67 67) u97 97),Z2836,Z5230⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R (R Z7144 u61 61) u125 125),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,Z2023,Z3393,Z5558⟩,⟨⟨Z1173,(R (R Z7556 u61 61) u125 125),Z1173,Z1173⟩,(R u105 Z2332 105),Z3874,Z5998⟩⟩,⟨⟨⟨Z354,(R (R Z6450 u85 85) u89 89),Z354,Z354⟩,⟨(R u32 Z1579 32),(R (R Z7811 u61 61) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2676 u114 114),Z5072⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6834 u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1868,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5267⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z7282 u61 61) u125 125),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u112 Z2067 112),Z3460,Z5679⟩,⟨⟨(R u96 Z1232 96),(R (R Z7604 u61 61) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2378 112),Z4754,Z6062⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6168 u61 61) u125 125),Z141,Z141⟩,⟨(R u123 Z1395 123),(R Z7654 u85 85),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u48 Z2457 48),Z4854⟩,⟨⟨Z478,(R (R Z6567 u61 61) u125 125),Z478,Z478⟩,(R u96 Z1650 96),Z2774,Z5133⟩,⟨⟨Z724,(R (R Z6970 u61 61) u125 125),Z724,Z724⟩,Z1950,Z3158,Z5381⟩,⟨⟨Z1040,(R Z7430 u85 85),Z1040,Z1040⟩,Z2189,Z3654,Z5765⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6248 u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1474,(R Z7693 u89 89),Z1474,Z1474⟩,(R u112 Z2483 112),Z4942⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R Z6672 u61 61) u125 125),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,Z1749,Z2819,Z5183⟩,⟨⟨Z774,Z7023,Z774,Z774⟩,Z1992,(R u48 (R u32 Z3284 32) 48),Z5508⟩,⟨⟨(R Z1143 u85 85),(R Z7503 u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u112 Z2269 112),Z3828,Z5887⟩⟩,⟨⟨⟨Z308,Z6366,Z308,Z308⟩,⟨(R u32 Z1532 32),(R (R (R Z7729 u61 61) u89 89) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2628,Z5059⟩,⟨⟨Z614,(R Z6795 u89 89),Z614,Z614⟩,Z1821,Z2862,Z5247⟩,⟨⟨Z920,(R (R Z7166 u61 61) u125 125),Z920,Z920⟩,Z2028,Z3399,Z5565⟩,⟨⟨(R Z1195 u85 85),(R Z7573 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2349 48),Z3878,(R (R Z6028 u61 61) u125 125)⟩⟩,⟨⟨⟨Z360,(R Z6462 u85 85),Z360,Z360⟩,⟨(R u96 Z1600 96),(R (R Z7845 u61 61) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2708 113),Z5089⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6847 u61 61) u125 125),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R u123 Z3030 123),Z5287⟩,⟨⟨Z993,(R (R (R Z7342 u61 61) u85 85) u125 125),Z993,Z993⟩,(R u112 Z2074 112),Z3467,Z5704⟩,⟨⟨(R u96 Z1244 96),(R (R Z7622 u61 61) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2389 112),Z4763,Z6084⟩⟩⟩,⟨⟨⟨⟨Z161,Z6180,Z161,Z161⟩,⟨(R Z1407 u89 89),(R Z7662 u85 85),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2465 48),Z4868⟩,⟨⟨(R u66 Z499 66),Z6580,(R u66 Z499 66),(R u66 Z499 66)⟩,(R u96 Z1654 96),(R Z2781 u114 114),Z5141⟩,⟨⟨Z738,(R Z6977 u85 85),Z738,Z738⟩,Z1956,(R Z3182 u61 61),Z5414⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z7452 u61 61) u125 125),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,(R u105 Z2228 105),Z3708,Z5813⟩⟩,⟨⟨⟨Z263,(R (R Z6292 u61 61) u125 125),Z263,Z263⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7700 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2511 113),Z4971⟩,⟨⟨Z548,(R (R Z6700 u61 61) u125 125),Z548,Z548⟩,Z1765,Z2823,Z5189⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7081 u61 61) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1999,(R u112 (R u96 Z3310 96) 112),Z5534⟩,⟨⟨Z1147,(R Z7513 u89 89),Z1147,Z1147⟩,(R u112 Z2280 112),Z3858,Z5956⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R (R Z6400 u61 61) u125 125),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1548 96),Z7759,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2648,Z5064⟩,⟨⟨Z621,(R (R Z6817 u61 61) u125 125),Z621,Z621⟩,Z1844,Z2867,Z5259⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R Z7214 u61 61) u125 125),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R u48 Z2044 48),Z3436,Z5585⟩,⟨⟨Z1199,(R Z7582 u89 89),Z1199,Z1199⟩,(R u48 Z2360 48),Z3882,Z6038⟩⟩,⟨⟨⟨Z378,(R (R (R Z6490 u61 61) u85 85) u125 125),Z378,Z378⟩,(R u32 Z1629 32),Z2734,Z5100⟩,⟨⟨Z678,(R (R Z6873 u61 61) u125 125),Z678,Z678⟩,Z1905,(R u123 Z3044 123),Z5304⟩,⟨⟨Z1005,(R (R (R Z7352 u61 61) u89 89) u125 125),Z1005,Z1005⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3528,Z5720⟩,⟨⟨(R u57 Z1261 57),(R (R Z7633 u85 85) u89 89),(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u48 Z2405 48),Z4774,Z6102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17993 ok17993)
