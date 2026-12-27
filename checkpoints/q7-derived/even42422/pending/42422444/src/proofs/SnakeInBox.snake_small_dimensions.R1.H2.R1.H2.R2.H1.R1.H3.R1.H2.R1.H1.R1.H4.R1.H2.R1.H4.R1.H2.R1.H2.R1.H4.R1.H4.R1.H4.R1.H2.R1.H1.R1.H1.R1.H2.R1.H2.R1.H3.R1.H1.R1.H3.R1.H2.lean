import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s16170 : Store4 := (node (node (node (node (node (node (lf 1237135) (lf 9372081008709192351820) (lf 1237135) (lf 1237135)) (lf 12684992669) (lf 136904835915977) (lf 7822320286348798918672)) (node (node (lf 102265185861787) (lf 17248977012) (lf 102265185861787) (lf 102265185861787)) (lf 119860593524939) (lf 136905641074869) (lf 9371702679952213475356)) (node (node (lf 1044936279962468516) (lf 1098962981541019670) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 12544308438262509879364) (lf 115457138711704186097745982) (lf 7379481348182792060968)) (node (node (lf 12416622757) (lf 127557442535506) (lf 12416622757) (lf 12416622757)) (lf 14832853205) (lf 3391829) (lf 9371900848231422787630))) (node (node (node (lf 112161730035853) (lf 9298239994716249522262) (lf 112161730035853) (lf 112161730035853)) (lf 17114325179) (lf 15772262573) (lf 6715317487938654404632)) (node (node (lf 122606218076303) (lf 11006148616) (lf 122606218076303) (lf 122606218076303)) (lf 13758931085) (lf 136905775440087) (lf 9371864809538799108124)) (node (node (lf 1433647) (lf 1126010967584358422) (lf 1433647) (lf 1433647)) (lf 12618104422856315822102) (lf 2105599) (lf 9298059825442386935848)) (node (lf 135802505322675) (lf 8523603999) (lf 3457393) (lf 9372026952319524274228))) (node (node (node (lf 12147990681) (lf 2105484) (lf 12147990681) (lf 12147990681)) (lf 1564861) (lf 132507192058031) (lf 9371765728147973521432)) (node (node (lf 3489988645) (lf 107761670127684) (lf 3489988645) (lf 3489988645)) (lf 7583965263) (lf 136905775554777) (lf 7379454321087469649950)) (node (node (lf 7583703085) (lf 130852890460196) (lf 7583703085) (lf 7583703085)) (lf 8120901705) (lf 3424537) (lf 9372026945722454507560)) (node (lf 8120639513) (lf 729169) (lf 3383707) (lf 9371900852629469298742))) (node (node (node (lf 14429659287) (lf 1157522971909570598) (lf 14429659287) (lf 14429659287)) (lf 5637767237) (lf 16577896691) (lf 9298239960631389061144)) (node (node (lf 127005875364007) (lf 1261710) (lf 127005875364007) (lf 127005875364007)) (lf 1728595) (lf 9372081034555501002938) (lf 7896134291938117009438)) (node (node (lf 102816619602099) (lf 130853829984306) (lf 102816619602099) (lf 102816619602099)) (lf 122610245066907) (lf 3424567) (lf 7600896323561772761134)) (node (lf 138001528610971) (lf 1990891) (lf 8855139796094808195088) (lf 9298086864632337252424)))) (node (node (node (node (lf 22541666230281) (lf 9298239990318203011150) (lf 22541666230281) (lf 22541666230281)) (lf 4228341815) (lf 132506789159081) (lf 9371846788543219826704)) (node (node (lf 1279072875734892573) (lf 1157555961688080488) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1679437) (lf 1117027414004367540) (lf 7379517370382741323804)) (node (node (lf 483375) (lf 7231925400095752077334) (lf 483375) (lf 483375)) (lf 14295916741) (lf 140204578889919) (lf 9150368779262130241576)) (node (node (lf 16443220149) (lf 134155988795496) (lf 16443220149) (lf 16443220149)) (lf 16980353237) (lf 3539285) (lf 9298140893534214635566))) (node (node (node (lf 11745353871) (lf 9372063014101892137072) (lf 11745353871) (lf 11745353871)) (lf 17114325167) (lf 138554573144268) (lf 7379409281792660979736)) (node (node (lf 8191210140627843072142) (lf 11945787400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1504262754990161999) (lf 9372063017957968363702) (lf 9298086840443081441308)) (node (node (lf 131403519221927) (lf 11141333030) (lf 131403519221927) (lf 131403519221927)) (lf 122609976631447) (lf 3416479) (lf 7896134297435675148328)) (node (lf 7010591510958326464662) (lf 14967070879) (lf 3408249) (lf 9371783759039157452854))) (node (node (node (lf 12080873624) (lf 2105486) (lf 12080873624) (lf 12080873624)) (lf 1548473) (lf 8855513644349823500462) (lf 8855337958876459368472)) (node (node (lf 11544101029) (lf 801723206439682070) (lf 11544101029) (lf 11544101029)) (lf 5436416017) (lf 9445854496202495295672) (lf 8855193846986918133790)) (node (node (lf 11879702701) (lf 107763280150566) (lf 11879702701) (lf 11879702701)) (lf 16711885015) (lf 3391773) (lf 7896107278036934131756)) (node (lf 12416622761) (lf 1827033) (lf 3506559) (lf 9372062982216054931510))) (node (node (node (lf 118209782210711) (lf 1157559255793827878) (lf 118209782210711) (lf 118209782210711)) (lf 14228750533) (lf 16846348531) (lf 6715326497336932417564)) (node (node (lf 57727112241189) (lf 11946541106) (lf 57727112241189) (lf 57727112241189)) (lf 6040502355) (lf 2072701) (lf 8855392005370522796062)) (node (node (lf 133053390684339) (lf 1126010969463406642) (lf 133053390684339) (lf 133053390684339)) (lf 120410684874907) (lf 3440961) (lf 9297996778346138517550)) (node (lf 1126004373065261210) (lf 15638257831) (lf 7822131135164449013776) (lf 9298113886230101524552)))) (node (node (node (node (lf 39585103151113) (lf 8855401042256591503444) (lf 39585103151113) (lf 39585103151113)) (lf 4228309023) (lf 1117020816129196200) (lf 8855391997673941401616)) (node (node (lf 8117414157133615939724) (lf 1157560360137310318) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13758980293) (lf 69827109511255) (lf 9297978754052024352796)) (node (node (lf 97318390243469) (lf 9224254824853300346902) (lf 97318390243469) (lf 97318390243469)) (lf 14832804037) (lf 9445881521099733975230) (lf 7822239234749645635624)) (node (node (lf 30239992635415) (lf 135256305746036) (lf 30239992635415) (lf 30239992635415)) (lf 6376087639) (lf 3408225) (lf 9372062977818008420398))) (node (node (node (lf 1225023081257508872) (lf 141302814277665) (lf 1225023081257508872) (lf 1225023081257508872)) (lf 516129) (lf 138554572898476) (lf 9371657641756916432920)) (node (node (lf 270353) (lf 1654792) (lf 270353) (lf 270353)) (lf 131406606491791) (lf 9372058511608756486326) (lf 8855401011470265925660)) (node (node (lf 855780697969049742) (lf 91270471270436) (lf 855780697969049742) (lf 855780697969049742)) (lf 1108007568621101206) (lf 3547567) (lf 7896161319033439420456)) (node (lf 3825655861) (lf 17114587343) (lf 3375485) (lf 9371846809433940754486))) (node (node (node (lf 1237015) (lf 141304022548602) (lf 1237015) (lf 1237015)) (lf 2105529) (lf 13577380161132323012656) (lf 7822347312344609701912)) (node (node (lf 30239724216359) (lf 11007000612) (lf 30239724216359) (lf 30239724216359)) (lf 16174948559) (lf 68727731871803) (lf 7600878300367170224158)) (node (node (lf 11879653521) (lf 130853024677926) (lf 11879653521) (lf 11879653521)) (lf 14564368537) (lf 3440927) (lf 9372062976718496792620)) (node (lf 16711622825) (lf 1810641) (lf 7600743184681767469072) (lf 8855364999165921312826))) (node (node (node (lf 84628054252200188107210760) (lf 1157559256599134258) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12101532535098593320968) (lf 16846315699) (lf 9297870667660967264284)) (node (node (lf 97318121824421) (lf 15570419816) (lf 97318121824421) (lf 97318121824421)) (lf 119861130461395) (lf 14020102025499227422780) (lf 9298122870339612098590)) (node (node (lf 11363464596172608782372) (lf 130855037943876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8191345281055680184474) (lf 3408201) (lf 8855337970971087274030)) (node (lf 8389107757) (lf 1108016365787996326) (lf 8855193839290336739344) (lf 9298239987019668127816)))) (node (node (node (node (lf 112711552966797) (lf 9298239993616737894484) (lf 112711552966797) (lf 112711552966797)) (lf 8523341855) (lf 1925323) (lf 9372026932528314974224)) (node (node (lf 87421577519247) (lf 1163272) (lf 87421577519247) (lf 87421577519247)) (lf 14027432133) (lf 69277286588470) (lf 7896107269240841109532)) (node (node (lf 12684992677) (lf 130851950936086) (lf 12684992677) (lf 12684992677)) (lf 1761367) (lf 1056895) (lf 9371765736944066543656)) (node (lf 93694038668630720082395158) (lf 8523604055) (lf 3514795) (lf 9371864822732938641460))) (node (node (node (lf 114908697059469) (lf 141302814277640) (lf 114908697059469) (lf 114908697059469)) (lf 1056825) (lf 62129856700463) (lf 7895981166252251250712)) (node (node (lf 1319057) (lf 16375513096) (lf 1319057) (lf 1319057)) (lf 1071978771065200782) (lf 113643749955258445950943288) (lf 9372026939125384740892)) (node (node (lf 1450033) (lf 107763145932836) (lf 1450033) (lf 1450033)) (lf 8120901719) (lf 3457297) (lf 8855401018067335692328)) (node (lf 3825639449) (lf 778329) (lf 3473789) (lf 9371873831031705026614))) (node (node (node (lf 47832447049751) (lf 1157560354231730198) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 16175194289) (lf 8855392002071987912728)) (node (node (lf 100617059377319) (lf 14094008402) (lf 100617059377319) (lf 100617059377319)) (lf 14027432081) (lf 138005018534075) (lf 7822320294045380313118)) (node (node (lf 32439284441139) (lf 9076680887656518287410) (lf 32439284441139) (lf 32439284441139)) (lf 1794139) (lf 3457325) (lf 7896026214343152943150)) (node (lf 103916399648923) (lf 2105553) (lf 6198808649475800924176) (lf 9298239979323086733370))) (node (node (node (lf 102815008792731) (lf 1654945) (lf 102815008792731) (lf 102815008792731)) (lf 118761216090308) (lf 68727597867061) (lf 7600815248872875294748)) (node (node (lf 128105521160357) (lf 16778379386) (lf 128105521160357) (lf 128105521160357)) (lf 1744981) (lf 2089087) (lf 9372062969021915398174)) (node (node (lf 12685058227) (lf 15570911336) (lf 12685058227) (lf 12685058227)) (lf 8389369941) (lf 3457357) (lf 9298086850338686091310)) (node (lf 12685107357) (lf 62129453998121) (lf 9371756716550672252944) (lf 9371873843126332932172))))) (node (node (node (node (node (lf 1368207) (lf 8855392031758801862734) (lf 1368207) (lf 1368207)) (lf 16980091053) (lf 136904835915945) (lf 7896107262643771342864)) (node (node (lf 119857371906203) (lf 17248993398) (lf 119857371906203) (lf 119857371906203)) (lf 128656686547147) (lf 139104664330421) (lf 7822203199355556839452)) (node (node (lf 1044936280432255142) (lf 90170020102166) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 12544308438262711230532) (lf 115457138711701987074490430) (lf 7822203205952626606120)) (node (node (lf 134702591025317) (lf 130855977467986) (lf 134702591025317) (lf 134702591025317)) (lf 14832853197) (lf 3424597) (lf 9150548926545760272430))) (node (node (node (lf 10671497359) (lf 9372062999808240975958) (lf 10671497359) (lf 10671497359)) (lf 12819292319) (lf 16980517069) (lf 7822122132363240767512)) (node (node (lf 7010483411371519295630) (lf 1044925280483049480) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14832738445) (lf 136905775440055) (lf 7822347314543632957468)) (node (node (lf 3288719399) (lf 8560235088593331830806) (lf 3288719399) (lf 3288719399)) (lf 135804250415315) (lf 2105597) (lf 9371846801737359360040)) (node (lf 135801968418983) (lf 14967070935) (lf 3482023) (lf 9372062981116543303732))) (node (node (node (lf 14295474329) (lf 141303619879028) (lf 14295474329) (lf 14295474329)) (lf 1564857) (lf 140203773452495) (lf 7600959361861928157208)) (node (node (lf 3490021413) (lf 1163404) (lf 3490021413) (lf 3490021413)) (lf 5436465169) (lf 136905641238745) (lf 7600815249972386922526)) (node (node (lf 3288670225) (lf 134151425392676) (lf 3288670225) (lf 3288670225)) (lf 5973286937) (lf 3490073) (lf 9372062974519473537064)) (node (lf 12416639157) (lf 663585) (lf 3408255) (lf 9150666024534118629430))) (node (node (node (lf 118209782161559) (lf 17248337958) (lf 118209782161559) (lf 118209782161559)) (lf 117111747322053) (lf 16846332147) (lf 9372026936926361485336)) (node (node (lf 1035927981531660455) (lf 11007016996) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 50033618231379) (lf 9372081034554964132026) (lf 9298086841542593069086)) (node (node (lf 133602945179827) (lf 134152364916786) (lf 133602945179827) (lf 133602945179827)) (lf 138003676356811) (lf 3522871) (lf 8043618181331607306286)) (node (lf 138001260109979) (lf 16242262246) (lf 9297861653864642740240) (lf 9371873840927309676616)))) (node (node (node (node (lf 40133852274697) (lf 9372026966613175435342) (lf 40133852274697) (lf 40133852274697)) (lf 4228341807) (lf 1117024664621465800) (lf 9371864802941729341456)) (node (node (lf 1279072875734892573) (lf 1157559260223012968) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1495245659191222340) (lf 1135041812513849524) (lf 7822239228152575868956)) (node (node (lf 3892690988) (lf 97866601611286) (lf 3892690988) (lf 3892690988)) (lf 16443416787) (lf 140204578824415) (lf 9297942731852075089960)) (node (node (lf 16443154597) (lf 135255500439656) (lf 16443154597) (lf 16443154597)) (lf 16980353229) (lf 3359063) (lf 9371927869829187059758))) (node (node (node (lf 13892837519) (lf 9372081028500401651824) (lf 13892837519) (lf 13892837519)) (lf 17114325151) (lf 138554573144236) (lf 7600770210677578252312)) (node (node (lf 270367) (lf 111062620192776) (lf 270367) (lf 270367)) (lf 114912858300559) (lf 9372063017957968232630) (lf 7896161312436369653788)) (node (node (lf 131403519221903) (lf 11946639410) (lf 131403519221903) (lf 131403519221903)) (lf 135804116164759) (lf 3449251) (lf 8855364989270316662824)) (node (lf 9076653869361651925158) (lf 14967038159) (lf 3424633) (lf 8855337975369133785142))) (node (node (node (lf 14228357272) (lf 141303217242222) (lf 14228357272) (lf 14228357272)) (lf 1548465) (lf 9372026984762365821102) (lf 9298059816646293913624)) (node (node (lf 12080971941) (lf 882787999732498454) (lf 12080971941) (lf 12080971941)) (lf 7583965201) (lf 2056315) (lf 9297915704756752678942)) (node (node (lf 11879686313) (lf 13557350438) (lf 11879686313) (lf 11879686313)) (lf 14564384921) (lf 3473693) (lf 9150485875051465343020)) (node (lf 12416622745) (lf 1827025) (lf 3539327) (lf 9372080996614564446262))) (node (node (node (lf 963870386419859607) (lf 1157560355305472038) (lf 963870386419859607) (lf 963870386419859607)) (lf 1646665) (lf 16577880275) (lf 7822131141761518780444)) (node (node (lf 57727112241161) (lf 13154500676) (lf 57727112241161) (lf 57727112241161)) (lf 120410953392339) (lf 68727731888189) (lf 9298113863140357341214)) (node (node (lf 133053390700723) (lf 13557596228) (lf 133053390700723) (lf 133053390700723)) (lf 138003407855771) (lf 3473729) (lf 9371783754641110941742)) (node (lf 4094124085) (lf 16577847527) (lf 7379454313390888255504) (lf 9371900862525073948744)))) (node (node (node (node (lf 95118293082253) (lf 9298122900026426048596) (lf 95118293082253) (lf 95118293082253)) (lf 8523341879) (lf 1117024664621220008) (lf 9298113855443775946768)) (node (node (lf 10551960982613844549654) (lf 1157560360539963508) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 14832738507) (lf 69827109511223) (lf 9371765730346996776988)) (node (node (lf 11879686309) (lf 13557219350) (lf 11879686309) (lf 11879686309)) (lf 16443482325) (lf 9445881521099197104318) (lf 8855256902879259574312)) (node (node (lf 65424633258023) (lf 1126015369120530514) (lf 65424633258023) (lf 65424633258023)) (lf 6376087631) (lf 3440993) (lf 9372080992216517935150))) (node (node (node (lf 1225023082331373585) (lf 141303619682337) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 499769) (lf 1957999) (lf 8855193843688383250456)) (node (node (lf 1319071) (lf 14093533192) (lf 1319071) (lf 1319071)) (lf 1071978771065200842) (lf 2039929) (lf 9298122869240100470812)) (node (node (lf 1071961176731410598) (lf 7748380198661611896868) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1777753) (lf 3383707) (lf 8855392010868080934952)) (node (lf 3825655849) (lf 14966972575) (lf 3391869) (lf 9371864823832450269238))) (node (node (node (lf 30238650343447) (lf 1157516373765963798) (lf 30238650343447) (lf 30238650343447)) (lf 2105521) (lf 111225898279995991730552880) (lf 8855364980474223640600)) (node (node (lf 3087335463) (lf 11141218342) (lf 3087335463) (lf 3087335463)) (lf 14027448465) (lf 69827243499579) (lf 7822239229252087496734)) (node (node (lf 16174686377) (lf 134151559610406) (lf 16174686377) (lf 16174686377)) (lf 16711885001) (lf 3490079) (lf 9371756733043346669614)) (node (lf 16711622809) (lf 2105565) (lf 7822104113566684741648) (lf 9371873833230728282170))) (node (node (node (lf 10330573028833030774792) (lf 1157560356110778418) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 128107132035269) (lf 16309182643) (lf 9371657643955939688476)) (node (node (lf 101716168335525) (lf 15973073006) (lf 101716168335525) (lf 101716168335525)) (lf 133055269994707) (lf 14020102025498824769596) (lf 9371909846634584522782)) (node (node (lf 11363716799950966136882) (lf 134153572876356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 9224371956933029609626) (lf 3490121) (lf 9150485876150976970798)) (node (lf 8389107741) (lf 1908841) (lf 9297915697060171284496) (lf 9372026963314640552008)))) (node (node (node (node (lf 94568470151309) (lf 9372026969911710318676) (lf 94568470151309) (lf 94568470151309)) (lf 12819325111) (lf 16846282987) (lf 9372062961325334003728)) (node (node (lf 105014032031895) (lf 10066509832) (lf 105014032031895) (lf 105014032031895)) (lf 114912724033677) (lf 65978684325942) (lf 8855337961075482624028)) (node (node (lf 11611185293) (lf 134150485868566) (lf 11611185293) (lf 11611185293)) (lf 48934106587159) (lf 1056893) (lf 7600959370658021179432)) (node (lf 93696104730989123407757334) (lf 6376054815) (lf 3375473) (lf 9371873829932193398836))) (node (node (node (lf 7674638256168252850316) (lf 141303216979976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 401441) (lf 69826438094895) (lf 7379517368183718068248)) (node (node (lf 1351717) (lf 16509747208) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 113643749955258445145505848) (lf 9372062967922403770396)) (node (node (lf 3288719401) (lf 13557334052) (lf 3288719401) (lf 3288719401)) (lf 5973385289) (lf 3490065) (lf 9298122875837170237480)) (node (lf 8120639541) (lf 778321) (lf 3506557) (lf 7896161326730020814902))) (node (node (node (lf 10671562903) (lf 2105498) (lf 10671562903) (lf 10671562903)) (lf 46734412161093) (lf 16175145169) (lf 9298113859841822457880)) (node (node (lf 11745435815) (lf 15973056622) (lf 11745435815) (lf 11745435815)) (lf 16174948553) (lf 138004481663163) (lf 7896107270340352737310)) (node (node (lf 3624304691) (lf 13557448754) (lf 3624304691) (lf 3624304691)) (lf 67626341195859) (lf 3391797) (lf 9150404811357684154414)) (node (lf 138001394393243) (lf 9445732885817342951584) (lf 7379400270195359711248) (lf 9372062984415078187066))) (node (node (node (lf 120407194837147) (lf 2105546) (lf 120407194837147) (lf 120407194837147)) (lf 127557846040777) (lf 68727329169461) (lf 7822176177757792567324)) (node (node (lf 828759099802173604) (lf 137452510625914) (lf 828759099802173604) (lf 828759099802173604)) (lf 64327135158341) (lf 69827243729007) (lf 9372080983420424912926)) (node (node (lf 12148170917) (lf 15973564526) (lf 12148170917) (lf 12148170917)) (lf 6241820701) (lf 3359055) (lf 7896161322331974303790)) (node (lf 12685058221) (lf 66527500509225) (lf 9297978747454954586128) (lf 9371900864724097204300))))) (node (node (node (node (node (lf 1368215) (lf 9298122896727891165262) (lf 1368215) (lf 1368215)) (lf 16980091037) (lf 128108608430249) (lf 8855337954478412857360)) (node (node (lf 119859250954395) (lf 17249026170) (lf 119859250954395) (lf 119859250954395)) (lf 128657491853515) (lf 1135043461982863572) (lf 7895990175650529263644)) (node (node (lf 1044936280432255140) (lf 7748371183765775745046) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 14564368595) (lf 140204578889967) (lf 7895990182247599030312)) (node (node (lf 16443187381) (lf 134154512400466) (lf 16443187381) (lf 16443187381)) (lf 14832853149) (lf 3473749) (lf 9298122879135705120814))) (node (node (node (lf 11745239183) (lf 9372081014206750490710) (lf 11745239183) (lf 11745239183)) (lf 17114325175) (lf 16174915757) (lf 7895909108658213191704)) (node (node (lf 8191210140627843104918) (lf 11140382728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8117504253868195217548) (lf 135805995245751) (lf 7896134290838605381660)) (node (node (lf 61026184060967) (lf 9224470997635414523926) (lf 61026184060967) (lf 61026184060967)) (lf 119311441748119) (lf 2105593) (lf 9371864816135868874792)) (node (lf 135801968418967) (lf 14967070927) (lf 3506545) (lf 7600896327959819272246))) (node (node (node (lf 14295670937) (lf 141298385403942) (lf 14295670937) (lf 14295670937)) (lf 1564849) (lf 9372026984762366017742) (lf 7822320290746845429784)) (node (node (lf 99517413531813) (lf 13557153932) (lf 99517413531813) (lf 99517413531813)) (lf 7583965261) (lf 9445854497302812229816) (lf 7822176178857304195102)) (node (node (lf 7583703081) (lf 135250937036836) (lf 7583703081) (lf 7583703081)) (lf 8120901657) (lf 3522841) (lf 9372080988917983051816)) (node (lf 12416639145) (lf 106390194915959185433296928) (lf 3441023) (lf 9298239977124063477814))) (node (node (node (lf 12282224791) (lf 1157552658723962918) (lf 12282224791) (lf 12282224791)) (lf 13691846853) (lf 16443662547) (lf 9372062965723380514840)) (node (node (lf 1384489) (lf 1071946880798015524) (lf 1384489) (lf 1384489)) (lf 5772050515) (lf 9298289549712696230074) (lf 9371873817837565493278)) (node (node (lf 102266796671155) (lf 135251876560946) (lf 102266796671155) (lf 102266796671155)) (lf 138003676356763) (lf 3375425) (lf 8855274920576303972398)) (node (lf 855787295844221082) (lf 16040927463) (lf 6198817656675055681552) (lf 7896161336625625464904)))) (node (node (node (node (lf 40134926016521) (lf 9372062995410194464846) (lf 40134926016521) (lf 40134926016521)) (lf 4228341791) (lf 1117024664621465768) (lf 9298086833846011674640)) (node (node (lf 10537361549) (lf 1157562558757945448) (lf 10537361549) (lf 10537361549)) (lf 14027432139) (lf 1135043461982617780) (lf 7896026204447548293148)) (node (node (lf 1417261) (lf 107762206408726) (lf 1417261) (lf 1417261)) (lf 14564368581) (lf 140204578824383) (lf 9371729708147047514152)) (node (node (lf 9002857885867424759972) (lf 134156391448686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832738461) (lf 3424599) (lf 9150666020136072118318))) (node (node (node (lf 13892968591) (lf 9372081032898448162936) (lf 13892968591) (lf 13892968591)) (lf 516157) (lf 131957100478636) (lf 7822131139562495524888)) (node (node (lf 270365) (lf 1044932977064558600) (lf 270365) (lf 270365)) (lf 122609439694991) (lf 9150697582724241866934) (lf 8855392004271011168284)) (node (node (lf 131403384938639) (lf 1654938) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568621101266) (lf 3482023) (lf 9298086847040151207976)) (node (lf 9076653869361651925142) (lf 17114587351) (lf 3449251) (lf 9150485880549023481910))) (node (node (node (lf 14228553880) (lf 141303619895412) (lf 14228553880) (lf 14228553880)) (lf 2105533) (lf 9372026984762097385646) (lf 9371846792941266337816)) (node (node (lf 12081004709) (lf 10067476502) (lf 12081004709) (lf 12081004709)) (lf 14027448525) (lf 69827377979483) (lf 9297942726354516951070)) (node (node (lf 11879686289) (lf 115459861659686) (lf 11879686289) (lf 11879686289)) (lf 14564368585) (lf 3490077) (lf 9371846803936382615596)) (node (lf 16711622837) (lf 2105567) (lf 5756068777307456864272) (lf 9371846811632964010042))) (node (node (node (lf 1253401) (lf 1157552659529269298) (lf 1253401) (lf 1253401)) (lf 57729259970569) (lf 16577880243) (lf 7895918118056491204636)) (node (node (lf 57727112224777) (lf 1654926) (lf 57727112224777) (lf 57727112224777)) (lf 133605361361107) (lf 14020102025499227619420) (lf 9371900839435329765406)) (node (node (lf 1482805) (lf 115461874925636) (lf 1482805) (lf 1482805)) (lf 138003407790235) (lf 3522881) (lf 7600959373956556062766)) (node (lf 8389107771) (lf 16040911015) (lf 7600815242275805528080) (lf 8855401035659521736776)))) (node (node (node (node (lf 112710479126669) (lf 9371909876321398472788) (lf 112710479126669) (lf 112710479126669)) (lf 4228243487) (lf 1958123) (lf 9371900831738748370960)) (node (node (lf 1288081174635479071) (lf 1157562559563251828) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 121509793849485) (lf 66528440148023) (lf 7600959364060951412764)) (node (node (lf 11879686285) (lf 115458787917846) (lf 11879686285) (lf 11879686285)) (lf 16443416773) (lf 9445881518900173848766) (lf 9150404808059149271080)) (node (node (lf 65424633258007) (lf 1126034060818202740) (lf 65424633258007) (lf 65424633258007)) (lf 6376087583) (lf 3473761) (lf 9371765743541136310324))) (node (node (node (lf 10035389090458612408328) (lf 17248141320) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 1056829) (lf 69826572574799) (lf 9297915701458217795608)) (node (node (lf 1319069) (lf 15570108424) (lf 1319069) (lf 1319069)) (lf 999913480378728590) (lf 66528440393833) (lf 9371909845535072895004)) (node (node (lf 1071961176731410574) (lf 7231925407792333471780) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973401685) (lf 3408145) (lf 9298113868637915480104)) (node (lf 3825655833) (lf 17114587295) (lf 3416479) (lf 7822347328837284118582))) (node (node (node (lf 47830836387863) (lf 1157522970835828758) (lf 47830836387863) (lf 47830836387863)) (lf 2105505) (lf 13577380161131920359472) (lf 9371873814539030609944)) (node (node (lf 3624206375) (lf 11946524722) (lf 3624206375) (lf 3624206375)) (lf 14027432137) (lf 140204578857147) (lf 9297978755151535980574)) (node (node (lf 16174686353) (lf 107764085456946) (lf 16174686353) (lf 16174686353)) (lf 14564270233) (lf 3522847) (lf 6863008546213539004462)) (node (lf 1531963) (lf 1777873) (lf 7895891089861657165840) (lf 9371900854828492554298))) (node (node (node (lf 12416393367) (lf 17248583748) (lf 12416393367) (lf 12416393367)) (lf 128107668906181) (lf 2007157) (lf 6715371533333206204444)) (node (node (lf 128104984289447) (lf 16375726196) (lf 128104984289447) (lf 128104984289447)) (lf 133055538430163) (lf 16980599029) (lf 9298239963929923944478)) (node (node (lf 11363716799950966136868) (lf 135253084520516) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6241869909) (lf 3539273) (lf 9298059828740921819182)) (node (lf 12685107381) (lf 66528037642313) (lf 7379481334988652527632) (lf 9372062992111659581512)))) (node (node (node (node (lf 112160656195725) (lf 9372062998708729348180) (lf 112160656195725) (lf 112160656195725)) (lf 12819325103) (lf 16040943819) (lf 9372080975723843518480)) (node (node (lf 122606218076311) (lf 1261576) (lf 122606218076311) (lf 122606218076311)) (lf 14027432077) (lf 69277219209270) (lf 9298059818845317169180)) (node (node (lf 12684992653) (lf 135249997512726) (lf 12684992653) (lf 12684992653)) (lf 52232641470487) (lf 1056889) (lf 7896107275837910876200)) (node (lf 135802102669491) (lf 8523604047) (lf 3408241) (lf 9371900851529957670964))) (node (node (node (lf 936845490254913678) (lf 10805788812) (lf 936845490254913678) (lf 936845490254913678)) (lf 1056817) (lf 140203907735783) (lf 7600878297068635340824)) (node (node (lf 28590255439909) (lf 16778215432) (lf 28590255439909) (lf 28590255439909)) (lf 5436465229) (lf 113643749955257345633878072) (lf 9372080982320913285148)) (node (node (lf 7583703087) (lf 115459727441956) (lf 7583703087) (lf 7583703087)) (lf 8120901717) (lf 3522833) (lf 9371909852132142661672)) (node (lf 3825541145) (lf 778273) (lf 3539325) (lf 8855392018564662329398))) (node (node (node (lf 118208171548823) (lf 17248632986) (lf 118208171548823) (lf 118208171548823)) (lf 5100863557) (lf 16175145137) (lf 9371900836136794882072)) (node (node (lf 127005338443943) (lf 135253487353974) (lf 127005338443943) (lf 127005338443943)) (lf 14027399313) (lf 9372081034555501134042) (lf 8855337962174994251806)) (node (node (lf 3892740147) (lf 115460666966066) (lf 3892740147) (lf 3892740147)) (lf 121510733373595) (lf 3424565) (lf 9297978763947629002798)) (node (lf 105015911276699) (lf 1925351) (lf 7822122127965194256400) (lf 7822347338732888768584))) (node (node (node (lf 120409073885339) (lf 17248878696) (lf 120409073885339) (lf 120409073885339)) (lf 1044953874766045380) (lf 68177774944340) (lf 7895963154052764991516)) (node (node (lf 8560118009301034123428) (lf 882790199426842646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12544200349672429731908) (lf 69827243728991) (lf 6715398561528040243240)) (node (node (lf 134702322573477) (lf 16376217716) (lf 134702322573477) (lf 134702322573477)) (lf 8389369933) (lf 3457359) (lf 8855392014166615818286)) (node (lf 12685058205) (lf 65977744687144) (lf 9371765723749927010320) (lf 9372026965513663807564))))) (node (node (node (node (node (lf 11141300366) (lf 9371927887421373104206) (lf 11141300366) (lf 11141300366)) (lf 1564735) (lf 136905372803273) (lf 9298059812248247402512)) (node (node (lf 119859250970779) (lf 1157552661676752978) (lf 119859250970779) (lf 119859250970779)) (lf 128657491869899) (lf 1135043461982863540) (lf 9297942725255005323292)) (node (node (lf 385069) (lf 7748380190965030502422) (lf 385069) (lf 385069)) (lf 14832804051) (lf 140204578889951) (lf 8855220874082240544808)) (node (node (lf 12685058213) (lf 135254024044626) (lf 12685058213) (lf 12685058213)) (lf 14832804045) (lf 3490133) (lf 9371909855430677545006))) (node (node (node (lf 13892722831) (lf 9372063002007264231514) (lf 13892722831) (lf 13892722831)) (lf 12819226783) (lf 16980222125) (lf 8855139800492854706200)) (node (node (lf 8191210140627843104910) (lf 882803388063301640) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1504262754990161999) (lf 9372063017957968363734) (lf 8855364982673246896156)) (node (node (lf 7449468967) (lf 11007115300) (lf 7449468967) (lf 7449468967)) (lf 135804653068499) (lf 2105585) (lf 7822347321140702724136)) (node (lf 135801968320663) (lf 17114587355) (lf 3539313) (lf 8855274924974350483510))) (node (node (node (lf 14295670941) (lf 141299190710322) (lf 14295670941) (lf 14295670941)) (lf 2105535) (lf 9372026984762366017710) (lf 7896107267041817853976)) (node (node (lf 98967590600869) (lf 134149949194356) (lf 98967590600869) (lf 98967590600869)) (lf 7583965257) (lf 9445854497302006923448) (lf 7895963155152276619294)) (node (node (lf 7583703057) (lf 137449960325156) (lf 7583703057) (lf 7583703057)) (lf 14564384981) (lf 3375389) (lf 9371765739143089799212)) (node (lf 12416639129) (lf 1827037) (lf 3473791) (lf 9372026953419035902006))) (node (node (node (lf 14429708439) (lf 1157555957258895398) (lf 14429708439) (lf 14429708439)) (lf 14228717765) (lf 16443662515) (lf 9372080980121890029592)) (node (node (lf 22542605918217) (lf 1071947980309643302) (lf 22542605918217) (lf 22542605918217)) (lf 6040485971) (lf 9372076526007534436538) (lf 7896161313535881281566)) (node (node (lf 133053122248883) (lf 137450899849266) (lf 133053122248883) (lf 133053122248883)) (lf 138003407855819) (lf 3408193) (lf 9150422825756193669166)) (node (lf 1126004373065261234) (lf 16577798375) (lf 7379409277394614468624) (lf 8855392028460266979400)))) (node (node (node (node (lf 40134926082057) (lf 9372081009808703979598) (lf 40134926082057) (lf 40134926082057)) (lf 4228309039) (lf 1080992019110232232) (lf 9371873810140984098832)) (node (node (lf 14832345243) (lf 1157559260625666158) (lf 14832345243) (lf 14832345243)) (lf 114912724082829) (lf 2023543) (lf 8855256896282189807644)) (node (node (lf 1351112876781576228) (lf 9076680872263355498518) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 16443449557) (lf 140204578693311) (lf 7379517376979811090472)) (node (node (lf 1499191) (lf 135255903092846) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3375457) (lf 9298239972726016966702))) (node (node (node (lf 927837191354318991) (lf 2105377) (lf 927837191354318991) (lf 927837191354318991)) (lf 516153) (lf 138554170245292) (lf 9297870665461944008728)) (node (node (lf 270361) (lf 13153894408) (lf 270361) (lf 270361)) (lf 131405532717199) (lf 9372063017957162926262) (lf 9371900838335818137628)) (node (node (lf 131404458745999) (lf 15973171310) (lf 131404458745999) (lf 131404458745999)) (lf 999917878962176150) (lf 3514795) (lf 9371873823335123632168)) (node (lf 9076653869361651826838) (lf 14967038111) (lf 3506553) (lf 9298059833138968330294))) (node (node (node (lf 14228553884) (lf 141303754113142) (lf 14228553884) (lf 14228553884)) (lf 1515697) (lf 9372022478413690945710) (lf 9371864807339775852568)) (node (node (lf 1368103) (lf 1261708) (lf 1368103) (lf 1368103)) (lf 14027448521) (lf 69827377979451) (lf 7379517371482252951582)) (node (node (lf 16174686381) (lf 127554489745446) (lf 16174686381) (lf 16174686381)) (lf 16711885013) (lf 3359007) (lf 7896161321232462676012)) (node (lf 12416524441) (lf 1810649) (lf 7379382255796850196496) (lf 9371864826031473524794))) (node (node (node (lf 10330573028833030774806) (lf 1157555958064201778) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 12101532535098593321028) (lf 16846315731) (lf 8855148809891132719132)) (node (node (lf 89464347826477860678582280) (lf 14094024786) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 133605361377491) (lf 14020102025499227619388) (lf 8855401012569777553438)) (node (node (lf 64324987412517) (lf 127556503011396) (lf 64324987412517) (lf 64324987412517)) (lf 9224371956933029675210) (lf 3547567) (lf 7822320302841473335342)) (node (lf 8389107765) (lf 16577781927) (lf 7895963147455695224848) (lf 9298122893429356281928)))) (node (node (node (node (lf 112711552868493) (lf 9371927890719907987540) (lf 112711552868493) (lf 112711552868493)) (lf 8523341871) (lf 2056427) (lf 9298239956233342550032)) (node (node (lf 10551960982613844549654) (lf 1146888) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 13758980237) (lf 69826975031351) (lf 7822320292945868685340)) (node (node (lf 103915460010125) (lf 127553416003606) (lf 103915460010125) (lf 103915460010125)) (lf 9003002018649834406084) (lf 2105473) (lf 9297978760649094119464)) (node (lf 65424633159703) (lf 6376054863) (lf 3490145) (lf 9371846808334429126708))) (node (node (node (lf 97316511015053) (lf 2105352) (lf 97316511015053) (lf 97316511015053)) (lf 466993) (lf 69826572574767) (lf 9371702677753190219800)) (node (node (lf 1319065) (lf 15972810760) (lf 1319065) (lf 1319065)) (lf 8781650092566125297806) (lf 66528305946681) (lf 9298239962830412316700)) (node (node (lf 8781505959783715618958) (lf 97867541135396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5973401673) (lf 3440913) (lf 9371900844932887904296)) (node (lf 8120639543) (lf 778333) (lf 3441021) (lf 9298086854736732602422))) (node (node (node (lf 47832447000599) (lf 17248206870) (lf 47832447000599) (lf 47832447000599)) (lf 9445588753034933305504) (lf 16175194345) (lf 7896161310237346398232)) (node (node (lf 3624255527) (lf 1654924) (lf 3624255527) (lf 3624255527)) (lf 16174948557) (lf 140204578660539) (lf 9371765731446508404766)) (node (node (lf 1466419) (lf 909834888814297138) (lf 1466419) (lf 1466419)) (lf 16711884953) (lf 3522857) (lf 7822239238048180518958)) (node (lf 8254873651) (lf 2105561) (lf 9297843639466133225488) (lf 8855419042361449857082))) (node (node (node (lf 972878685320454294) (lf 1157559257807093828) (lf 972878685320454294) (lf 972878685320454294)) (lf 1044953874766045380) (lf 68727597867093) (lf 7379454319987958022172)) (node (node (lf 128104984289445) (lf 16509943926) (lf 128104984289445) (lf 128104984289445)) (lf 133055538446547) (lf 9445872513900345000124) (lf 9372026940224896368670)) (node (node (lf 12416622771) (lf 1126010970671366212) (lf 12416622771) (lf 12416622771)) (lf 8389369947) (lf 3391821) (lf 9371846805035894243374)) (node (lf 12685107373) (lf 66528037642281) (lf 9297942718657935556624) (lf 9372081006510169096264)))) (node (node (node (node (lf 112161729937549) (lf 9372081013107238862932) (lf 112161729937549) (lf 112161729937549)) (lf 12819325087) (lf 16846250187) (lf 5829873772398985314328)) (node (node (lf 105014032031887) (lf 127553684439048) (lf 105014032031887) (lf 105014032031887)) (lf 14832738501) (lf 140204444672231) (lf 9371846795140289593372)) (node (node (lf 846773498580074636) (lf 137449020801046) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426781003799) (lf 1056881) (lf 8855337967672552390696)) (node (lf 105015642841239) (lf 6375989279) (lf 3441009) (lf 9371909858729212428340))) (node (node (node (lf 936845490254913676) (lf 1319052) (lf 936845490254913676) (lf 936845490254913676)) (lf 96718788214909369626001440) (lf 132507192058063) (lf 9297978751853001097240)) (node (node (lf 2953117733) (lf 1099005860212703240) (lf 2953117733) (lf 2953117733)) (lf 5436465225) (lf 136905775554793) (lf 6420223629252828135454)) (node (node (lf 3288702993) (lf 127554355527716) (lf 3288702993) (lf 3288702993)) (lf 5973385241) (lf 3408153) (lf 9298239969427482083368)) (node (lf 8120639529) (lf 761945) (lf 3359103) (lf 9298113876334496874550))) (node (node (node (lf 12282175639) (lf 1157552658589745188) (lf 12282175639) (lf 12282175639)) (lf 5637734469) (lf 9445818464106941382832) (lf 8855401009271242670104)) (node (node (lf 12282355879) (lf 10067492886) (lf 12282355879) (lf 12282355879)) (lf 16174948497) (lf 9372081034555501134010) (lf 9371846796239801221150)) (node (node (lf 3892756531) (lf 127555295051826) (lf 3892756531) (lf 3892756531)) (lf 138003542139035) (lf 3359031) (lf 9371765740242601426990)) (node (lf 138001528610995) (lf 1990887) (lf 7895909104260166680592) (lf 8855365006862502707272))) (node (node (node (lf 120409073901723) (lf 17248927854) (lf 120409073901723) (lf 120409073901723)) (lf 120410416455883) (lf 134706483601589) (lf 9297915703657241051164)) (node (node (lf 1044931881915957412) (lf 10335993878) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12544308438262711230546) (lf 115457138711704186634616894) (lf 6862972514117985091624)) (node (node (lf 16443154611) (lf 16778870906) (lf 16443154611) (lf 16443154611)) (lf 8389369885) (lf 3375445) (lf 9298113871936450363438)) (node (lf 16980091061) (lf 136905372803303) (lf 7600959357463881646096) (lf 9372062994310682837068))))))
set_option maxRecDepth 524288 in
private def p16170 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ec32080410f2915760f9837f097a13cc2d481258b6a16ca05ec5210a4a1f2405e8719037e0b84293852302e610a421587b30f96145c09287c10aba1b5c25e84790f2a1d7c20285fd00120114320440587b2095412984048ebf149c29288390612269a36bc5170a4614843e585250f921ecc17080bd0e3206fc09287c10a4e05cc21483d907ae0d044f487b08abb148429387c7028a148c0b9842908561ecc28b83d904aa094c2d5852b0b3e115416585fd080b005c01f412588ee0cf41bc84bd05fe277c2d440bd817a11944d040bd8a42101429380e50a4605cc215810d0f660944092879513a6031423983e30aba02f442f455d8a4605cc293842b04a20fa44fb41258a4214943e487b10682149c3e382c70a461ecc3e5851704a6091c23c81bb111612f420583e907ca16ac434888f0a56167c22a812502661d7a202c5270a4605cc214842b0a4214943e487cb04a20934123888d0aba10141f1847308de274c3ca847910e21b5a2aec52102e6149c2918429111a1ecc29287c90f96222c23c855d0f292236292852307b20f5c232848507c6098c20282768f67148429387c70a4a1f241fa87b107e61ea61ec83d704f51576293852304a609444de842a8ab316b42db45458a621512226c0c501f9108620c83dd0a4e149429183d9081a102c06289eb086105ce29085250f92148c3e5851702e602ec2268795019a11e40f781bb084205d43d9855d06fa14ac2db84f2889b05cc2268559082e10641ee85210a4a1f2429387c70a461f2c1ec824d048e05ec0f387a910e211dc3e0888d13d610c40628719081a0fdc43b488d8a42091c12681e70f5214943e485270f8e1ec420583f510ef21b40eb888c889b0f8415bc5250a4607a60c5848682e7105c1f085210a4a1f2429187cb0a2e093412382b703d21e54243847903de06ec44a844d08421ecc1be84f30b6e14ac2ae817302ae075c36bc1e70f51113629085250f92148c3e582b703d21e5423c83e1090e149c3e38431136e0a24150888b07ea21da15bc41907c2149c292852307b20f4c129824d023e10c415282b7062a121215bc44d108507a620b8419082a0f84292852307ae094412682470dae1214226818d111e05ac15b81e9011a012c3a3c001137d1b5e2908045008e1b5c320444d8a4214943e485230f960f6412a825304a211dc23c87c10f2a011402386410d2602bc0e0834506fe07cc04485490a5214fc03986d7089a00fc08285fd00121c6236bc5210a4a1f241a281c1015e148c3e5869306fe07cc04485490a5214fc03985910a4e1f1c28b83d904aa094c3a384210f660074162803d078a009c01187b9073e1b5a3a3c5270a4614841ec83d704a6094421889b7054209f408287b1001e1c622acc4170a4214943e485270f8e148c3e5824d048e02ec08d8747019a05040f8810f02f615640f3852d0f52152c43884770f82011402386410d2602bc1bf808a90e322540eb8870936f11341f985210a4a1f2429187cb0a4e145c3a3842b086207c41ee83e105120a84205826b140221dc2428487008a011c3208693015e07041a2837f097a022c4db85a890ef097443b4a018a4214943e485230f960f5c23b89f50f81113629085250f92148c3e5852707b20f4c129824d023e10ac21883dd07c2106420582a504c612143e084771085112e22683dd08950ade29085270f8e0f641e68253048e10cc09a82b70ebe10e43dc49ff88e2078c0b5499d88ce26724fec5270a46105421449fb811a0264041413184a6091c0028001026127e629083b107b506c610781b1047d27de0a580c501f5147628e833907220f124fac2d513d10dd61ba808a8e930f34290874893e7091c1e680a693e30f1427f85bf0b1d27be238816693db118c1f149e984c609e24f0c2cf074a27a44f083db04fe0d3413449eb84c60e1c15249e987020e0c13449e78ace08fa4f0c2cf056915962b2823e937b0314082474b895626f4254846b065d1d2615a82b9083a111a257c9bd094d12ae25583df095d1bf6236816886eb0f142a485b50b21085e38c82170df908261ba820886371d243a5851d063508261c889e082b308240ac49e581b604c24f1c0b5071a006404849e1866a0b8c1e282fd0b22277e2da85808b2f14bc2cb83c48acb15942dfc5c10b7d05660f581b102b208fc0b8855b0b6a159a4eec353098d276e20b842e937726ec2ac49d9882e10b24ebc14b03f6031408f40b7816e26fc1eb825693ab11a41f149d3818a27460fd818c939f046c00d49cd882e0f8a4e5c1c7009127260c080f30195270602489c1009d271e06589c5839e27024e1c17b02d127061a889be86ab02dc1aa8076937f02dc03b40a38166087c05149bd87de001a4dcc1f313710c761f583e286370c7418d83c49377168c2a545038a32140a4dcc51b06fe08fc0458567136f16d42a449b588da0f8a2c5c5c10b1526ce2cd857b8b8215ea4d8c18b019926a623589a88f87149c29283f907f61f0a4d5c5270a4626aa4d7c2fb05cd224e1ef85250a460ba4173831905f212140af85250a42063c0c984ab112526b623c815c93570a4421449a98a4a14841288247094e12a419581a8934f0f641eb8279082526960c9815e934705bc0ae49a18a4a148c1858484933f125c3c8499d8a4a148c0be8486933705fc2434999824e21fa4cbc1271111) (q (ReplayFast.packedGroup 6 0x2c401f861a81271494290848d05f2099c12d82a107ae09440f683b907820cd419f88230cca26fc29085250a4e20a428b83d907ae0954129805100c6017401f827b017a1be430d83f30422051c22a8093045b166c104c5c10a9d07b6246825b052209641bc851703da08b410487fb0789082612d8259052212340f682f904ce0a841e98255049a0eec1178091041108be29285210a4e0f641eb83cd045e209c17e86f9073e203415982b5082a00b422383e504f50bf61eb825100f6012c171c05b137d08be292852107b20f341c98395101a1be401582b484130de429285210a2e0f4c1e68209104e0dc41b982e109960bf427885590b05082617c85250a42145c1e68255048e08241ca88230df2029402e804a845b0de429285210a2e0f5c1e983cd0b1e16442c985330a5214ac2a785490b0216cc2a0830305fa13c423d82e109961e8c1b7882709a20b8c1ad87db0112217441186bb00f20cbc02086f900a21994049822f00dd07b6292852106f2145c1eb83cd049a08b40f981ed03e21aec3ed875113c601f403c88270df20e543fd83c50412163c2c888230a6614a42a7858101260bf402882e1065d1fee29085250a4e20a41ec83cd05820b2c406861b004e0ad2246c2f904b60a8429385250a46094c126847711021234242818b07c2047c215425b85f209a40df85230a4e004c21483dd110211dc29f825b10e914fe293852507b20f5c29f425b8a4a14841ec83d704b2096c13b87f48ff320dc136887c83d30f5c1ec82790a4e1494291841308161e641ef81e88f93075c0ae47258a4a148c39244af87f61d020dfc1bf0a4e148c21483e1095d19361fb87228c6f149429180430082123213ec3d907ae09f429385250a42198c33285fd0c9916a600688388abb14942918521105a125441244af8a4a148c2438047090906fe0df87950a4e149429183d907ae094c12884af0316270424380cb000a0f7c081853f84f2102a257c4af0a461484292882d0a4e20ac1ec83d704aa094c3af803d0e8a009401383f704f21e4c225880f082610e444441bf87b209541298251049a091c0df804b009e062c05b8001007a12be00e85a8837f06fc29f447f84a609441268247000a02da0dfc30b0f2a11d4292852107ae0f341298251048e062c0bf804508fe06fc0028003065e12bc0d680bd0aba1e64082455d87ae0f6413c85270a4a148428b84130f9e0d040db85fd0e461a7c2ae864c8bfb0fd443e43418a4a0f5c1ec82790a421fd43328743001e20da0dfc5270a4a0f641eb825304a203ec0df89a704f906fe128825301f6149c292852108261f3c0df87f50cca1d0c1fc87c8837f094412980fb0f9e149c29284130a42145c1a087230d3e19340df855d87ee17f21a0c25104a603ec290851706820fd442f88651072039c3408637038215723e7c5270a4a104c29088290cc61d043f983fb0f93003c41c47b187ba10a23ccc5270a4a0f641eb825304a203ec13c83e908151e5618a82688ebf0f6412a825304a21d7c07d472588ce266a350c5310a79193e00488388c17094c1238133000604d2210c0470041004e29285210ffe149c3fe852304a60934123843100261a84210842907ba105c08f89d7081a267439281e707ee21dc3e744218026148c293843104a609343ca811f0a4214943ff8523100211dc3fd80130d42149c29184310852108429285210ffe1ff4062872507ee0f6412a8253007e20e43058009008a193a3cac6a10026148c29384310a4214943ff87fd0b520314392842907ee0f74206888a8d43004c29185210a4a1ffc40087990a7e11e442145a98a46149c2d484308a7f149c2928523090e0f8421440138a4a14843ff85231002149c3fe801308f21e643ca853f07ee1c92009c5230a4e10c408d85250a421ffc3fe825304a2004c082872507ee222c21483e10f62121a009c5230a4e10c429087fd0a2e0fcc3e486a10026182c0588147059611542d2852f0a7600ca3e4c5210a46200428b87188f63148c29384310a4a14843ff88010ffa145c0df814507ee1ec400986a106fe07cc2ae84f3078216e422a87b38a5a16823d8c5250a421ffc29387fd07ee05140df85170c16007416584550b3e14ac2d584bd067a011c3fd453f8a46149c29085250ffe20043fe851707b2095412984770ff6011c02286a10c9e02b41bf81f301160d140e085490a5214fc2ce80730f2a1c940a2800908aa182c160803d004e1fe23cac5210a46200429287ff08ee1fec12885270862011c1ec825504a627dc00e875f800600f22fec3450ab916a6129824d023d155e1298251020509be2938525018a104a131c5310aad05ce29385250a4612141ef840a817b1ecc0b985210a4a1f2429387c70a461f2c28b83d707a610ac21480bd04de0efc1e0833d06820d143e087b10c82098c18b847500861a4c0f984f30b6614a4202859d0bfa15c60a3845484df02f4293852302e610a43d985210a4a1f243e583d707a616a423a847708f21f043ca8317008a011c12c82630c821a4c3d880af06fe07cc13785290a920222137c5210a4e1f1c163857104dd16a629085230f96145c2d486930e3302b41bf81f309e616ec297854d011516a6293852302e610a421587b30a4214943e487c70a2e16a425e85ab0a56167c20285fd0daf051c16584548b6b07bc27945a98382) (ReplayFast.packedGroup 6 0x8bc293852107da04b4223406387b2094c1eb801304f6149c290825100c6105422283ed045d018e01d801307b20f5c13d826704a6095413282a1007e05cc29385250a4614841288063020a040c43e81750fe621fc21c877701ba03644408479096a1e5c44180c5016e12a20bac5270a420fd430c85270a42220441b847900161e84022866282e7149c29087e31016183c1fa88391116002c23c8655008a1e6a031c3d907ae09ec10640138076149c29283d9079a094c128824700260994205841300f60a441f283e9056627dc099806302b3091c12981330a42220443f886308f2049c3a940638a4e14942908829101a1e4421c887e802700c429385250a4614841eb8013103a27d4214841910f5004e1f9803b0062149c290851707b20f5c12a825304a205cc0ac81a700260a844fa803f1036205430a80b10596051c22a859d0b3e1684294852b0a5a16cc2a085ab0ad605d43ce81bb03d206fc0e081b70cba02f403189be837f148428b83d7079a12ec247833100a201bc0df865c83d3148428b83d704a20d1425b865d137e06fe020805d00c61abc37680bd03e6084411f41bb8a42145c0ba879d037e13cc11981f3097a1abc1a281ba837f148428b83bf06fe12f435781c10377010432e417588f206ec0ba83bf0979069e1f982590076149c292852307b20f3412a8253051210c4134842913fa0c241ee8419056610340f481eb0a52167441781a7007e275c0df820b88f222020dfc5270a42145c2fc85710f41069e2918527051210c41be85250a42145c1eb83cd04a6094408d828b01f615e4296854b0b7205d404481bf065e0cb40d384a8837f1e7c02386b482b300c401d817307e6096429385250a460f641eb83d3079a095412981bf13ea0c240098431085227f41be83dd082e1064159840d06de07a40f585290b2216740ac803f02361d7a0acc3390a4e148428b8159072e0f14058823b08aa18620acc8070c1e02c40ac41eb83d20df42bb828a83d3149c29082c5057a202a0dfc3190a4e148c290851707b20f4c1e6825504a6206c1348291054200fc30a80b10596051c22a859d0b4214a429685490b2a056440b82f306de0dc420b84df00fa1abc1bf808983e602220b9c3f30a4e149429185210a2e0f5c12883df07c21034214842b135627d4202881b0c2a02c4165814708aa16742cf85a10a5214ac29685b30b5616540df881502b205cc40b84cb08e213644e987d50f3a07ac23c84ee837f148428b83d7079a09440df832d091e11b425289d3017a1e740db8479097106fe290851704a20bbc239881713a60ddc3ce817588f216d20b9c5210a2e0f4c1e682510672056440b836f08e6274c3ce8479037612f20acc3770a3900ee01885270a4a148c290851707b20f5c1e983cd04aa094c0df803b062a0a44150826710362074242803f04f6118423184650c2a0fcc196836f01620b2c0a38455102a205c2d083770a5a165428e403b8a4a14841ec83d704f207a4049803b0fe9024e3fc8874807707a41eb83d904f21c940df84750a4e148428b825304a2093412387f30076041408180bb03160adc066879708c610140dd81ef02ea079c304855b0f9a02c40a3852902b2159c05e823f01b2082c3bb403b87ae0f6413c81e9041900c6018803b08ee0be4049884d0a4e14942918485016f0f84215409387b2094c12a8031007a024c1eb827900760be412880b708fe05cc117c103041b21f40f6c5270a4207b41fa84ae83db149c290864d0fe505ce23b82f902e6220205bc3d707b209e42938525009a02dc209826f0f3102de1eb83d904f2148413e80b70f9e17f430480950e4502de1298251137902561fb864e806300ec049825b05f2149c292852107b20f5c1e9825504a6094412682470002000c13c80b70096013401882a5007e106404a89f70f9e104c2fe86090e460fdc41c800904f902562938523085500c61298247049a094405b83d707b209e42908019002a01ec13e81030f9e17f430482cb006101ee29385250a46102c1ee842a806302c419e84770a4e14840e0807b006200cc00581470fe501ee05883790a4a145c1eb83cd0a6a14dc29c85290a5614b42c085b30a82165417f84f300e601bc17081f100160cbc18d403b8126096c1bc82f90a4e149429083d907ae20a40f6822f0cca0cfc025804d060600ec14b8019002a02343a8861b028201ec001835b04f20d042ab83dd081501ee29285210a2e0f641e6825513e60ad437c880d073e0f1401982fd0b2900ee18185250a42145c1ec83d304aa0934152809108320d6c01d8287101a01ec03e86f90fb60e7c10683c5012a0dce104858e8077148429285271052145c1ec83cd04aa091c13f88270076186c0a382b9086611442d0852d0b2a0f141c8839510461be403380a886b7149c291825100060d044fb842a80770f6412a825300750c0e29085250a4e20a41ec825504a60b0416587fb101a186c14b803b804e00ea171c5410b5a164a117c1ed0a4a14840498379045e1aec0f982e285fb14b429c42e38a4a148435d85271052145c1ec83d704a60944126824705c61be413c80b70fea018419d82c710460e6c1ba42e387ae0944171422f8a4a148431b80410f4611ec44041ed8a4a148405680af0d76199431b8041106611ec3d1409384b6149429083d904aa094c150848d0126))) (q (ReplayFast.packedGroup 6 0x6bc00088488063094c123825b0266216c43d83d7079a00c40008331004a07ac441403187ba0f641eb83cd1096211442782b9024e07ac06f82868027093412381e704b61484128801307de0b8c01880e1035a0004425884f108e01dc27d81d70ed500c643d825b10b6093412381e700260b8c1f78031017a000c1298247026a048c42740bd84b6093412381e700260b8c018800300ef0f641e682b9108e075c15e40318006212a009c24d048e079c12d85270a420f641e68253026621fc4428013021e000442282b9108e049c0eb876b0eca10d43b0401390f6096c42d824d048e079c129813310fe221405e83e70062149c292825500261d9c3b283f70aae1bfa009c3dd0a4e148c03b8013099e1e3c3c4843505161de2009c3dd0a4e1494291852107b20f5c009879107ea0b1212ac5210a4a02f4255887b04b6216c126824703ce094c099887f110a0f9c01885270a460f5c1e68127108a21840eb82df086e1f6426687d706d2000419740318a4a148c290886d10ca00c40eb876b0ed21d9c266876306d2221c4d68892817b21ec12d885b049a091c0f382530266221443f825107e206ac1f980bd024621cc0eb82b304f9048e1eb83cd09f607ac06f8254817b091c12881ab04a6096c099824d03ce216c43d826f024e13ec4228861056e02f40eb81950246214c13f8099010d0b16162877685c7000c42842c5858a10a216fc3f30a4a14841ec83d700261f6c15b83f50f9a0b161488276857b08cc29385210fa210dc3e942b787ba149c291842885670f7429385230a421dac3b484cd0ec60a2e13f84288247091c12881ab0a4209f4137812310ce13ec11987d284fb149c29285210ec21dac3b387650eaa124c21a88908247091c12881ab0a4e145c1378127024621bc0c980bd0f4e1e9427e82c108a609e64d982a684b70fb41f583e51092218c3d4855710fa220c12d81970002215a12dc251048e096c293852504f21f0c3d583f70f5909e629385250e261c541fa870e83d7149429081eb04f2124c248875884f3148429281eb017a12543c3426f9122049c435425b800206ba03bc4d309a201da12ac52100ee1e2c268876a846710ec21c8012845f1db43f184370fbd083605681bd00e5082e28f814507f211520f7c3a70a2907b61d6832c83d71d6c4cf878283830b7c0aa803c83770b541c183da8373147c22941b1827a11420d4c483071213da0acc1f309e104de1da822b0a2a144c23483e7139902de20a844e812b0f141b9809680df0f14171806e80ef01dc04a85230a420f641eb8253048e000c13c87f7012602dc09980250f2501de12a8251012a00041eb8077000604dc2938525079a094c1238159035206bc1f3846d081a06e407d832f02f60c2402641a98a42148c12a8251012a00041eb80770cce04dc29287cb0362149429083d7079a0cbc198847307ce12a20acc5210a460954128809500020f5c03b8667000604dc1f98525105a0f3412381a90f96056402b8825065e0cc41f389a882b30d140e080af0a2e01bc42a88530a86064c2cc85af097504de43e85230a421494416801307b20f5c1fa827b0fed04c629e856f0ae9037e1b4832c81b716942cc857304e1025600985230a42149441680950fee0fd443e83d904a602542938525079a091c20980b70572037c06d813681bf148c290880f00261e4c21c8158812b149c1ec83d7012a06ec13d83e50e92149c29283d907ae094c123827b13ca103204ac5210a46203c06f80950262056629085270896212a04ac5230a42203c06f81590c3a149c12a83d704a201dc33388351096002422580950e8907a62d281bf8b3214ea0acc25507b2094c01e40df8a461484009852507ae0f341298247086610e43c9813708fe037c00286670f961d2c0ac41bb87b20f3415c41b98a4a14841f384a682b30cc40ac41b7862a099a0d8c4ab02b1069e230817587ce0f8a0acc5230a4215740ac882482e716642a6417188c20f8a0acc05710b105062988554825b062c08f410f84a2091c0d483ef035904160f9837f011702b404540dd8b5a150206cc569047d02de293852507ca102a04ac253048e2792009c5210a4e148c009882a811314bc2c3407b8a62158a031c5c10abd00ee09e84548063265c43240259332218a009c5270a4a148c290851707b20f5c1298251048e00ec0098279004a0fcc205841300f60f741f283e907ce1e6421489f7017604cc202803100c620a430d87a30f220b1c058814703de11542ce85a10a5214b42ad856b036202f40d581af02ae05c40dc805f0cc9018e1f283e902b100c612382530266149429087f50f2e1ddc23c8869024e223a012c3d707b2004c13c803b0062149c292852104aa094c04987f30fea1fac0448831111611e43cb8047008a1a7c13e81c100c61c8c0a280950c1200f44dc8023004a1b7c10a877680c7004c049825304a2018a044c01307ae14841ec8279012614943fa825304a207b4031c1050a4200c41eb83d9002609e43f585250fea00ec031820b0f2d018e05d85210a4e1fcc02380c50d3e1d34056837f03e6050408789bb0111004e29385250a420f641eb825504a60944009827b04ca0a8401f806310521fd430d80b70e86040c41b85250a42002c23f8664816f0fe42d4406387b20f5c009827b04ca0a441e6825304a2018c15a82b3082a) (q (ReplayFast.packedGroup 6 0xa24142433d8a3e0cf21a0c0b1068111160558444827b04f429f4529852214a2264c41b099114b628d871885bf0b2c16f4101883214b207fc101049e03fa224c4150891133620f84cc894f11a4253415986fe056229ec2210a7905361a7814c814708ac0514133844204ca2a4c47302d5151e23981688a8711b40d281668a83046c064453f887206e229ec4d7074e04d2039c073006914ee24f83e285df0dfc177453988c20c7219ec2cb067a094218ec415063914de1f783e28a6b105422b83e5088d14ce20a844e8a570abc29542df828e0b7a1a0c14705960d02298c419052e0a1221bc3a1086d1206236816a83b307640b44385870a02420a6c1cd090207aa01fc14d007d14be1a883168a5b0a4414244f3850a0b34143443f882e118c27a84e485a310fc168823e8847046c29182a1085a108c21744e180ee0da4262c3e105ed11be10d80cd09e6032a225c2cd08de1314237844b09c20bd2192c305064a0bc2295c41d050d14a613783a50509048643c812104fe02e441f4121806220fa05cc0b9016a0072085c1210215022e04580970412151a293c46702cd1496136825e8a47046c066452182f6032a08cc147059606e2053c215012d028e1da80a880d311cc034816b0146087c0538329023101a6239822300d2029c08cc3a905ed044e08c811304ad07fe088811704ad06a60ff81a88a3b13d426f45178316032a28ac3e9081d144e20e82af05050ae616983a5057114460468080803f0a5c08d801e8a0308ac1da80a689ff0be40264133874e135c09941c9819a072406444fd84da097227cc2db047d13de19382f689e707142784069844601a41d780a889e3052c0fb825689df26c418b44ed88e60bca211c1ff084606a413444eb885610b40ff838b8716048a271c3dd085e10ac16b823e89c30d1c26cc3ab07b5129e1f58505094d134e1a481ae89a30cac23582f284df0a4413744cf81d60ff2266c36705091326234831c898f0a84132444987ca115c22444c587060e1c17a44bd804200740a6803c89770c1c25cc04f0096072c4df447b88ae10b2009c01308f50df6009837c878b004c1e241bb802606ea25bc01313c10f6e00983da84af004c12b44af88e60bda222c3a1043227c221bc21906110f6617d82e480a719b40298624879b19a402a862085d30dac0414131826209c215ac31f05d109f61b48284805b0c2c179402583ae057a009c445004a0f641e68437002600b415a40138026149c290827c894b063c0b68166893710541f144458832149c2918429052e210221bc60b00490f5e09380d28467049412d422f824e035a0d8c9bf009902f609e81b10b3616942d385bf017a165c2758308804b009443d40938f66171a039c53701ba01ca018c419052e0a0a012c437004a0f5c1ec822f04ee111443f80930a4e148401882330ee210d43bb4437845e004c29f4025879a0f6422282b9045e00940018556804b0f5c1ec8277079a111415c8003012610dc431849b004a21f224dc83b111203ac433443787ae0f6413b85270a421c04391871f086e21fa012c1270049111600985270a421054223427d882a1112137c419050508de058827d04de0bf406e8035046e01ca0fec09103fa013224ac4711385124e237836b05e9124609289e6891b065c06a448386d6112a23fc19502bd11ee0fd814904ad11e615489b3037111de0c9845f81aa03940ad80ca88ab1594184418381f2060c065422589ca137c11281ee88a703ac06a445183a206b2227c3e507c5112e23782f6881b00dc00d437d811a037c041804b009e076c0f080b306f9056e0b6815a880b13a427c84e307c213821fdc19701ad0fde1a481ac87eb05bc0ad43f181ce034a1e2c1db07890f4e16c803c878b078412b43bb86ae01321cac18701990e4e11180a8872305b40ae40d9827a03621bec1cb04ad0dde25a849a86eb0234010437388e2078c0b4435b88f605721a2c08d009d0d0616f833d8f6609f209bc521026d0ce605689b8841b0cfc10641b18a3e06c20acc51b02b100ee28f803a8637146427f43098a321402019c0b100650c0e28f845480e702bc0394071815e01c2177c51b09e50b8e28d84ec85bf147c22842c78b3215ca162c5990aa50af62d1857c856f16b42c642b38b5a160a145c5ad0ac109f62ca83c484df164c1e2425b8b220f1212ac58f078900d60588034812f02ac04b420b858e082a0f7c52103dd06a629181a884a714944ee42518a3e1b5a126c1c913ed091e0e489d2807f02e401f403d817200f2048c0b5012102a605980a8814b02cc052423f8a4e117a117c419135507ae29284c88383148428a41af8a4a131a0d6c5250989029e05980a6826b148428941338a421442091c52309ed043e05c81c081c308044f140df811a021205ec23f0ade15b203bc369050d0096292802501be1c241fa87008063149c290822e804b149c29280768027004c012852107be0f7429180bd09bd009612380250a420f7c1ee85230026137c26e852507ae0f3412681e506d62124000810f065e12aa012c025006102f60f1885a8027004c012c0031091004e12d885b002621ec0188849017a063c01280d710c502f61ef83dd0a4a14841eb83cd0956059c000832f06d20a1c05e82f481bf0fdc1fc8772817b00ac023808280ef1e3438383fb0ee100c612382510062) (ReplayFast.packedGroup 6 0x4cc26f843d06e2138c14b843307da1164220838501fa0484103821f03e20e8421bc37b06f21aca1d0c43705fd07c63bd853910261b9c40a87310cae1d3c09d81f1074206f422a44378afe02242df85bb05c61bc421b882489c715c411f443d80fa012a099c41709ea10ac099843d09c514a62568189082e13d42158463090a073426e843f0442048422c853b03810b4e2b9841709ea10ac16b8463090a12b40e683c905a61374287850b08ba0482169c3c90ae6105c27a842b05ae118c24284ad039a0d941d384df07c60ffc0d7857103710b3e1b081a485230b4c179426f852209bc294826904ca0b3c1de44d1831e13422b7c08d0035157e27a842a863b11ac18e455b8c82016431845558592096a2a1c68b0d56125c3574539815602bc316450b8a0e142c0d7824f047d149e076855482a708540a040fd82a603f2282c13b001200d222ac51908a913e61cb83990e5d074e1ab81d3035d085e10b8213041e1c32274c4e90a721802274c00d0012191210cc21906350cbe1e583d5065d12b6231855e892b12540bd846f13dd12ae2a484ad09560fac29e44dd88c6105c26e4489883201da11dc18b1362145c11d8488826b12b425482210269106e121824902ee079a13dc3e704f50d6e274841b08d214142a184df06b207541ad82e6876b0ebc1da44e184f20a0a268c16d0a4d133e0bf8526885b05ec37e41c382fe070a111c21b04460202113c553044e02021fec18702410abe20a8031052e046c00f82af021e10b2094c1f502510e961d282cd03490d3e1a7856e80bf0ebc1d984e0809b119c24481b7009a059c0e9805f06a9058e25a83fc82c305840b18224899b03a4060447984da133a1edc083076a02121a1c24b049e0632195c26d11650b7601c801c83fb07f402542d38ab6012a13cc08d05a502e625784cd09b101a605c806909a1029611580a4847b0e64195422d85ba00f20cdc1b301a2066a037c0af06f601ba077c20b001a0fe40774141874210ec0a0413d827a08541164239858211e20f5c2c1087209e409e407184220e7c04b400b801606d41a1807083d3086c1ed4119823207a40f54237846e08e411e8072805b119401642ef83e60bba119c0ad06fe08cc0ac440982a6102427c4253880e094a2c1c4c303490b0e05582c30acf0e7c04a455983a60d5c4df43b5843e02a2052c3b5014913de16c803e835b0d5c0e981ac8657125c18d42a9872e0aa206cc51f01b1022e1cd8059011507ae165832a820711ac27b40ff83d603fc081814b1361154e0fa821d02410f0e236831c820309bc08083c30aa5155e1f28566845b08b404b455581d22292195c147006906761b589ff033a0dca05cc4d1065602e403f84ae83f3020c0fc81e682df22fc451816f115905a60fa8120816702cc0b443bd81660ef2266c0b3099913c60598586896f02cc2c14129816604a2118c0b304610a76059829c86cf02cc1b3428f81660a3a240c0b30aa907fe05981fe822702cc089446f816611ba1edc0b309e1004e0598012878b02cc1e241bb816606ea1e1c0b3096d095e05989f8834b02cc1ed41218166095a05cc1a5090100fe00b803e80a7014c34640b587d610744da40b3817202cc05a8121010502e641e83c30171154e148826489b7136c4f644cf896a133a2a1c4690aad14e600785d287870a5c43c43bd861a0c441ed429588da059a11dc1d10296040a118c0cb09e20332100c1a30ab215da0e1c46d0aa506e629c823e826304c401a4093878608ec11883bd086a06e404983088123080408f4015802a02420cec16109b2011c042412983860a52036c19d02ee059a008c01100da097a07ac12901ea038a26cc47305e9133626684d889a3134419581a50a860114035448b88da068c1f784b0871b0204111816a82fb11cc0b3407b80f6172a048c38d012105a6233817d02ce11bc0b4438988c6122c2428353039a06ba169c01d05a6009c25e420388ae10b421482030712048a2c3c3df07ba0a1417a82f7070e13661a384d88aaf106c2ab458387020d1c1d183da87770eec24442db85b610a22c0c1e7043e020a2bec02b010d152e157854a8af30234010433d81620cf21a0c51f0681111628c844486cf107c1b3457788d6154a09ec2c1027914a620c8528817b146c05e44ff83960632024c08d009101b603684fe8aeb07dc0f244dd89ea13722b9c4f513b5102e22b840a8ae309140f24287883e0a1a0afc19102be042608480d682b7056c24543e787ce27522b7c347095915b615784488ad710640d344bf88c212fc242453788c214da271c3df09ea10fc26f84e30ad309140f7456788ae103a269c4f509a610fa2afc4f50915140e0b6855f091104d61d681348283140c04b81410b95134e26e82210381117e0c8845e85470734269429d853a0a8a2b2c36d0a61158e10f80a48a8b0f2405442638a8a16f2077c0ef04c6169a063c103018d0a1e1b682868ac3039c060455f89660ff22a5c54b050515761e383cf065d0a8e15183da87a70234025402180360f4c010455b83960d2c4df455983ea152214ac21b04ad0a3e147829489b30a1c27984d88aaf141426e4555823a045412b45538346059a1fdc12707f513361c083870509112e030804c86cf0d9c266844b050d153e1ac82e68a9b0d642984295852a0f6a2a5c28904c114fe173826106b2)))) (q (q (ReplayFast.packedGroup 6 0x540fd812c80af13d420b8429095a00540fd8463090a1304045805700f602f614e812c80f712b423184f5090a073400a84170a6e10a4260808b00ae11340fd81210a12137c0f080e109ba0e0c1d2821f0aa604a4103848f08ea132c1c783a3017a04fc0d98097027601ec028855880f70cd409980ad06f601ec0a386fb1056147c1608566828f0adc18d407b8f6e203c3bc831b00f6066a09dc33504aa16c42df858b063604ec0a380590641051e28d86730dee0524372413b8a361ee434981490f8d025e0fd81cd0242081c23a855900a204ec12a85b10b7e082418d80970de504ee3c286f1104a054c40240ef828e03ba019c2550a5a16e434285df0d320bf409d82c9006506ce0fd81cd0242081c23a80d903761b9c40988110f761aac055851b05de05140d981f30921036610881b304320c6c3578781103e206c0f9819b051602b406c42198b861714092828b03361a0c0ac877e84231f04369875702a61ed20ddc1fb039a048410384750316047c00b82d300b206cc2f4866b0dd61ba40a38338827f06ec39887110d8a016409f41bb82960c6c2e185c9024a0b1412a873b0e2e1b2c396805900e1052e39e87450e5e1d0434083350a3605261608232827f1cdc362870302a61c9a05ec4ad08c613d4242801503f6073420b84290982022c02b81210a1212b423184f5090a073420b84df002a07ec09081e101c2012a045c28d052606941b1850709b9015e00a824508c613d424284c1082e10a42568057053e0a640d2850709be13741b2825280af118c27a8485082e015c29d84de80ff0cd4107405788c6105c1f1807f011600540a58149022a118c27a84850982123c20b842908ea132c24f84a30942137402b821906be01f41d282a5057602f440987ef104a10dc19d8444817b02ac296867d0d321a9434686ab0d621a1435a81b306760e7c1088439017901fe0458015022a118c27a84850982105c21484cb027e127c25084dd00ae08641af807f00fa0e9415286ef0dc219b437986db0de21b9c15d851f073a041619d82328117118c27a8485082e10a418c82190a76005423184f5090a124c0a581490272130420b848f085211d426584dd02d20d7c1b2807d034a0e940dd82bb0116128c1f1408b84f60cd40458239046a0414109823d0b86171c09282bd04aa1b34371843b055108e619a80ab0736016410787af0e2e1edc3ae87c50f9610ec1fc823881170cd4045810501560e6c10787b70eba054c3e54105820a19a2045c08b046a084c11e8399066a0ade2e282b7064109561bc82e2846b1bec296867281170cd4055839b0422083c04b813304120dec045823504a909ee13d839b05a6016410880970aa20b1414585c9047a1cdc0cd878085a71a2c29687be84f719ac29686ea841f146c1bc820e8433005408a824508c613d424284170aea13b44da8219093e137213bc24504a5096e1e783d50549015e02b82d505b5094e0bf857484330e0c1b883cb0549083e12d812505c507f605883370aa907c61e3838309a506e602c813c833306cc068820f03310626114801281df06cc06880ee82e7105c27a8463029e0f1409084e509be1434287850906be05cc1ea845b035d05ce2c1823e82d3105c27a846309be13741c183a900fe0dc20a0c3830746069202bc35304ed014e26e843f0a1e05a200ac41709ea10ac2318485002a0ffc4e64015895a05fc00a404180a60f3402c80570c3d00562b9804109ba0e0c00a841709ea10ac16b81a508c6121425681cd035e0d9426484df03ea138a099c6a90d7a19c434386910426050200ac46309ea12142b9804109ba105c26f801505c2105c21582d706ae0f241c1813306e20a5c0fe413f882e27b2020c573082e13d421582d708c6121425681cd027e0e0c020413f8ae6105c27a842b05ae0734231843f03ea0884090845d08b204fc29d84d2802b105c231801507c504fe1e4850a82670d9403e81a506ae012a020c3a7034a130c26080410a1a11640c48120808315a411f4015882e13d42158463090a0ffc00a84e509be127c099401588c613d4242841708560ffc2b982d7095a07d40bf801506ae074c24f81b909ba09141c181a506ca079200ac0150632118c17984ad031607d427a8485082e10ac1ff857305ae07340b684cb0082091411081e1043e08fc0dc82d109ba0fb40d7838307920dc414b838504360c64035813f120a248c2668906808312b40bf81f508c613d4242841708560ffc0e6812108b205cc02084dc82e710f40f2413f86660d4c09f805900ae18ac314861f01fa18ba09fc3cd020a0e6c02a855b0c7618f431f8519057e08ca082c6d10d9e1b5407ec397057e146c1194041893e06bc1e484d2802b105c27a842b08c6121425681cd031203f4199801509ba10fc110812108ba14ec0d7401581fa0efc1dc8333095a06242b9841709ea10ac16b8463090a073423a84cb070606941d383a90746005440986e7102a0b8c1f185b107fe16fc0d7848f0431005616b8333070606941d1836507820efc23a84cb06760cfc0f882e30b6e16e42dd82b305fa05cc1808259020a094c02080150c72175409f803284a71a64203827683e307343f7827b04a503f6256817f03120b4c256818b02fe06242b9841709ea10ac16b8463090a073423a84cb0a520e0c0d284c306ae0d2426082f307c6) (q (ReplayFast.packedGroup 6 0x13d420b8429002a13dc02c84750a5900fe27a84170852118c2428009098612fc01d8017002a13dc299803f005e23da019c01509ea105c21480530266002425f803b08c6121426181a506c60e9c037838f095a073400b800f09ee016428d83e307d214cc00c84010096002c23a84cb036e0a9424081150a5a081c02088bb0a8609541bc80330b7204940a487b3041607f42f0404188ea0104028806b00e6036409d809680e714b42a18255006616e40a487b3041600342f040418a5a00bc2ac804111bd014e27a84170852118c2428009098612fc01d84ad039a00540d283e308021374029850f022a04a427a84170852118c2428009098612fc01d8017095a00540fd828702fe0792037c4630a6604dc1d484dc80b312b423184f5090a073400a800f082e002425f83e307d214cc00c84010852130c01d80170096002c03f8059034a0e3c037405989ea105c2148463090a002426184bf0076005c25680150096002c1f18401039a0fa42998019001e01fc1f982bb07960a34269803f09ae00bc03988210f1e1f1437a882b00b2125c0a94073828a01ec18185a5058e01cc049c4390232239c0c580e711c901fe3f087b70ef21834077880880df002423184f5090a105c1f184010852130c25f803b002e012c00583f300de1fc430b881906760afc0068143026101be23184f5095a105c24281cd001212fc1f183e90a6600642008429098600ec00b804b00160fcc037807b8bf617dc068843912a101be0a280550b4a0b1c2cd857b058201bc039c77f0f0a1dd419a800d04e101be1608439054d015e27283a709bd015616083028097105c231840307c500ee23185330095005e16683a504ae1372005c46309ea121400484c3097e0fcc20b8429095a00540fd81cd08ea132c00b83e30a660fa420080190096015426f84dd001e04cc0a083a305760b6419880510076017410f81210272002c02b87350e8a1c8438b867f0c6a146419d81b50e5a0e74037405784aa0bbc33d400b8b6e16e406e87b306061c7c31985f100161c4a02ac3f3099604dc0c483ad03da0694198849305760b6402880e1007701541db803b0b3a0494171872d073e1b2a01dc03b073e17b4128872a80771b2401d86be80ab015433c871b0bda1cac393872d06fe0cec19e405580ae015439f870b027a1b2a02bc6c50e0604f4399405580ae095410785b10676082436080a70e01005e004846309ea121420b801708020f8a00bc46309ea121400484c3097e105c2148015095a07342ab804b002e0a3414381a506c6014c13b843e802f118c27a84ad082e12140e68009097e14542ab801907e610a400a8475099600fc00b82bb05b201540c4805700f61ca4363871d0e621cec1cf807280f701ec1cb839b0d8501ee03d807f0e5a1cfc0f5870a80f71c4436287030e4e06e43994057815602c42f24055802e0aec02a80090aae00fc23184f5095a105c24281cd097e145400c83f30852005423a84cb09be003c099821700f613e409f80570a36024c24b86750e1e0414388409382961cda03dc7290e7a1c74398873b0e72024c1ce80738676083a00bc0090aae00fc0db805509ea105c21484bf0096118c2568485039a145400c84c307e6005423a84cb034a0e3c1d3836509be03840078217027e0a94240801703be00bc03987290d8e1c1439c88e9028e04f2039c0570a5a1a0424b867480af1d1424b871680ab00242ab84f5082e10a425f804b08c612b424281cd002a137421f84d304420f2c24081288097105c23181f0807f002427a84170852118c09b82f302d100660b08225043606aa007c21d0025002627a8417085212b400a81fb08c612140e684750996015c0d781d305460e241ea83c9066601ec0c4804b00320a5c14380e1007e00244eb80fd08660704122812c801303840048055015e003c04a807301b602941cb82bf041e056c30b40a58d4e0294404415b815e0e5c10786b706f608da06dc6b110420296106826302b101ce30886ad1032204440182c90a3601ca04ac00f07f2227a02ac15b0592015431186590cb6195c328851f00e70e5c1194055859202c402a86610cbe06543294055801a0b241fc80db04150026070800902b6191432586470c92190c058819a801302bc07081b3001202940008500801300243f386010fca1f743f4876f0db2147c1bf805480130dec00486050fda1fc43ef87710dba146c02ac21500aa0b0a004c51f001217d42ff85e70582085430180af072e015404a4009828a06f400482cb00e506ce2ed869b0d2a1a6434e869703370b2c0cac39700fd03f60d980fd0bd61c8438e871f0e360dfc0ca40fd81fa066c164851b05de08cc2dc87b305be1ce41cb872a81fb17bc2f680fd0be506ce33c86770bb219ec33e867f072e0afc058820e83371cd439d872d0e7e0dec0cac3970681056e2ea85cd0ba2173c07e85d6809713d402b8389095a118c24281d3039a06bc20b842902b6139413f8019802a06dc12d80190095056e03d846309ea121425681cd00ae06bc1e482210382110c24d41498d12125c34f4147832a056a099c07d01c101ee27a841708c6137c26e8485095a073402b81af07aa0f3c1c482a30852005403d8245022a094c1b68129836e0a9203dc4f5082e118c26f84dd07920f3c2568485039a0f1403d829701170bcc1b8407b895a) (ReplayFast.packedGroup 6 0x70c1e9808d069e020c1ae8316817b03640b888f711e6019447c84fb035e0c7c1ec849d017a23d201ac03502410366475810111d9019603288e081530ea405440918122047c124817880970a84025407988ae105403c842b09d60e2c10280d882e305c447141b9843e060a0b8c17111d106de1e984ff068906d614b84e082e305c447641af800a237a0b8c1af11f2075c00288df036a05c423f88f682e30fbc0b841b5835e23e40eb89a311e9052e18a81b7068a052c1e941b388ca0c2c02741b186d2019c046808300be0f6a0d7c8ed1186159447041ab851213f20d4c34506a201220cdc36d050e020c1d983da83330004053400b830a002a045c08b121904d617c82fb026906561508794831302841b7418383ce07d406c414f829e24ca0bec3cf07920dba053c36905ea0bdc1a3833107561222033c369011a0c94041805f00ce0a3c0534171883205c20bcc179138105ce29288a0812b106402e809482d3093c2bc40b986d202e20a8c151004105860eb89a482b706040654159822a08b2076c3fd0199036e076826d01b5054e232818b03060c2c02981b0824b03dc2bc408f879e023a01dc1b700750156121805480c71064031405180a212ba053c369014d034e20b855e802b0bac00a4065824a0192036c46d00d902ee05d80d2811f023c25d414f81a624f20a5c18506a905262468964828f03a404b41458002242206ec8b1023225ea069c137025a037400088b101a6244a0a1c511027b008c2b740dd825a04f406e81311155037606e88b082830004489413f86ca0284041413d825a24b209dc08d06d6120c17480df00ce0ed209cc34500920a842974137825a23b207ec0fd094d04d6004897c8267057c48a413181ce025a096c12d0aca249c09688e1113a0464039892e825b233c461812511aa057c094c001119904961b6828703c615f206ec0dd06e501961b68287083e019423881e3024a0ec4273412593fe078c1c9808680cb0db44ff81e300ca021a08cc12707e1041e1508268820b11b407a404b809609a207fc46d026a05aa069c19101a503f6259847c8077099c01d8557061a114207ac0e701a6030625280c081e7119c24d40f183ae268a077c10d0185038607480d481bb05b42b04017802e105421140db84be0be428180c081b309244e040d381ce0352068c0e701aa13442b040bd831e133a05bc17b02fa11bc2a340b183f2021a057c2450496079a056c1f503cd02ae3e48956814f131413e405d8556017204ac0950505028e20c8284801f028c00740a586d213c204bc0d3020e02fa04ac293051a0692049c0f101e60482045c91b05f62452020c17f008102260bc81d880ff0c7c1ec407b8696050203cc41508f501ce14b851280e300bc000856300f20072037c4b50931018e27982850526069202ec2ad0349016607583d680af064c1fa4045808a06041aa8266809f0a44027403382f610b429082950066033202ac245044d014e18783ba80a311ac255404d83a203fa025c4150405010618a804c807f07741c6403b87ca102a01ac3e901e900ce0e281e880330e0c1d24017898e0a8408d85410a4610244ec80c904d209940d48431085e10542044015865e12da007c4b10952157419783af06920692006c30f0011002e27a84868013118c27a8417090a0054004814f00160f8c1ff82d08017005400484ad03f6118c27a8485039a053c09080170442137420b800f02e60064005800c803312b400a81fb08c613d424281cd0012053c0908017044213741ff84da802f105c27a846309be1424286801707fe0f8a00bc23f07aa06ba007c229043a137a005c0b707d606bc15183cf0792002a006c015001212b40fd846309ea12140e6814f024205cc20b83e307fe08fc1e883cb07aa06bc28484a109ba002e0fd818b05e6047c01883708013118c27a84ad082e121400484bf0a6610a4261800b00ae139426f81ef048a00540fd80bc8017118c004853309ea12fc20b8033001613741d684d2801700cc23184f5090a12b40e6801503f6105c2148009098612fc01d8017001e13dc1f183e90a660064200804b00160fcc23a84cb02820e8c26b813305760cb419882e109260144006803500fe014c1bd803f00ba015417f85890b0a1a843d980410c2e1e3c282866080ab0cfc19d864a807f00bc01f40538fd220643df861301de1dfa01fc0ad08ea0dec01f814500aa169404482ff06761dd40498606807f1bd43f8878f1056085419d85190acd00d6028837f02b216c42db85b90412018c15987b3006a010401f82ff07720cec3b880a70db900fe40186e900e21ef201ac05100ba087c0908139060615d40ab80350efa06643de403585fe0cfc19d8648801b014423a803f00ba087c0908139006a1a9c35b86b90d3617843568627073a0cec0068379046d00d6181859b0b4a16742df81bf024a00d412a805300fd00d62ee84e90069014e35e869104260e7421a8308807f11d4017803f00a601fc2f186b701261a1a029c2e304aa0edc35686a30d0604f4335403f8b6216e410487b3007e01060a28302807f1a9c34780710cdd00ce23184f5090a12b40e68015082e10a400484bf0076003c27b83e307d214cc00c83f308ea132c02c803305760f2c14684d309ae04cc01f80410a8609542dc87b301160f1409c83030d721a3c24b86b08083))) (q (q (ReplayFast.packedGroup 6 0x5c0194029809a0024014801712b224d445380e7091a0512014c017006611cc025401180da11ac1b480110112023425780df020604840418323006e00a4015828f00e10136004801712aa24e4235804b81ea22ba01dc023003900ce0048938802b1074227401188e606840ee816a8013004405b800912b6007c46a4009809a004400a8009016a117c0eb89a50076016200ac01700660024008804d02a601a400a845f1222075c47e89a5121e012c02e80ed01e202341b080531381017600b88ca806700cc048804d80020052019c009002200cc00a804d01da03c41b08069000202344e080530096117c05a81611239014e0468001011e0f741f0804f060a069401c856f003a091c16a82d7081d013600880150002023c0198069009a012c22f805308ee2372029c001014a0da403b827d0a560174144830504ba0bc413583f70822246407283d6809b106406e4015802a2382025c46b02e9005602580150022002406780c701e20da4476404b802a046c03f4015802200240678015118900ee18e891c8067054c185818b089600b200ac369000e0c9403183690652017c17880b1010e020c10d803a8023004400b896d0156012c00880330166005c00a8973121a25d41fd8197063e25c41bb88eb017a25ba00ac0f7002300440258015009a00cc4598987130224540cb8452809b012c00880ab0a42039447783d7017a260a00ac0150023012c0558053002200040598017019e148401980e507ae03544d7804d032e0d64295898e802302cc0bd88b900f200444c440798166000448d803313220fec05e898c80a7033c003804b0166226447a82fb0a4a23c403c88e08097012c4ae804b00a600040994053809623ba026c9190116001c20e854a8097012c05580530316148c07c851701ca033c02681491191014e025818b00fa148c0af88cc809b26c428b818b08c215ac0298419047601341898487000e0174213828280fb012c0c5852300f9012e051804b01e6028c004801701fa03ac22f891081d7002400b81d7004a05740c8816d01d623f207ec15f119503ce00b80a30156000400f88c08147028c46a896301da00244d780f3125503e600088e8814702ac05180f90156057c004801701fa15344d740fd924a24040eb839101d503e605180ed0002002447a89af06b203c447040a382be04a446382fb135e09841ac82890145031e1258249030e045c06340bd817a15b2055c0ab1362046c46b40eb868a01241a8831707020e1c078811706e902ae46b80ab02f6148a055c0ab11ae148c0b687c912b502ae004899311ae02ac0048995001225a4004845f135e24b447d80eb124103ce1ac80f1811a160406f40ed830e045c06640eb86b227ea055c8d7002e00244bb852302da05ec0554027802e23aa00fc0f30062009c00f400980120d9c00480eb033a24b2075c95b01bb117c0a088ec80131254004406f82420f14022c09f0a210026022800900de037407680ea81bb105c06e800107ce258448583fb12c903b64af80d9115206ac28940eb8012256a037c00911d1012e00b8954808b002400b849512a90046075826d002100260228017019e0024078804b12da261c4c0898508f222ca025c0cf008a00240788017009603b407c845f123a246c4d2819300dd03e622f891681db11dc4ba404b8012012a037c1d500dd012e000804a801300240af89150012005600088ee801311a402280cf0012011400b80f901fa117c48d801501d903f64868191045e13244b840f981f2000407988c281f303dc02280f9026a149445840f9800223c207bc017000223aa079c2af0062007c15c853081e3118c004c517031613d40048487061e0132037c2fb096a26bc037847d06b21012076c15f00b1037603480dd0a1a044c06480cd01ee0ff206ec535017b01a4097812b022603b2022c045017a107c0af800107ce11dc48e40bd88be0502022c8ed083e0f9c0254017808a005c05d812d1275024622f88fe809711dc47b404584de23b400b8495000202f2021c1070542046c2108522806b0004046813f00820ef401a404185360b7201dc04300d500d61e980450689005e137801704de010401a803b12fa256c078897e8083065446b403584de00d401d814712f100d6137803b009600d444b80e707ae236a01ac07d008200d4461407d8002230a025c0410096037200bc01711ad01e6034817b00fa03340b2819f022500ee137893a806b00d402583c3007609cc13a80790122069409582b10891016648b889b00b2246206cc95f115201644b040bd92b6117c48940b5923e117c4b3407d82f6077403e40a78002240a03fc1250191002e231800a80fb08c4034c0f902b50196001800e80a3071c4e04047898e0a84046801d02b20dd201ac29f062209a200ac2fb05ca0d6c18c80fc801f05c400780510aee08040d18549002a23840ee803500a2003c0b8857700d2238419381a30a9211cc023401582e2003c02881a30a9201a4239807f11c20054032405182e2003c47088ed08e600140534047808e005600a807d009d00d62768051039a00d40a64047808e136203fc1a30a9212bc29e848a80cb13642bb8103008f011c1ed400f91da23bc00780d9035e05c403288f5016a01fc47b406587da03ca007c0d904b205c405e83ef08da00140d1800f00ca03fc2ac88c311c2) (ReplayFast.packedGroup 6 0x4e003802106ea15bc1a2804903520e1c0d280a1013a00f412789be8017002c06f81e103b6001c2b78019007e004c090818d02aa034a009c00702d1002e0468083027a001e01f80070482002c06f81e101e1002e02e801900ca002c1d4851103aa252c009805d002a0a24150834505f209844b54015800e002c1d4851103aa0f241e5805d00320234121801500921d1c25e401580ca05b44a5815d0021002e00583cf07a20e041c1808d0972000425e401387220042005c05d000e090400981e1082e144404f822b008e002c231851c8017090c1208019000a00fc0c6805a800f00fc0468007002a014c0fb81e7033600540468007007e0064032805303ee002c0f340158032001c0164013800a00fc1b780f0801700a44a540078002002c0fd8019007e02340038511030604fc009804102960ef40db4013811a001c041803f0a22060c1af8005001605b4086801301860052009c3d5007212e400e8317059a0614009802e802b02340038083007e14440c1835f027e0d640028019001607ec0d2800d036e0be400f4007811a0054003803a802b028400c8065011a005c02680150972069417c804100720074144893b017609844a44015802e0064032803f001609340fd816d011a120400681cd036e0be41a6803b082e04340028019084a104c00d801500460d6406f802b088e13541f1402b800a0064011835901be075408540238186007e03282e7029d006e00c8005007e006c0ea80c301be153c49e401b80ca030c498815d01b1005e0508005007e002c0fd80f106de00ac018400b807e02341a280490352006c189800113821564124800b03ce144400b80a10129006e0008005011a047400d80070271006e1a2803f011a007401c801b077a008c09f81e70a21006e046801d068a00140d483170702008c0414019807e023400c801b01be020c04f80990306007c08881ff06fa06044e38048803f006c06f808d0032020c04f803f0132060c0ed8035000a0dd420689b1000e04840c0805a80370064002808d00360f2408d83750002010c019401b8032023400d83cf0702000425c401b80aa0dd400c804f006e006c00f800506de06940d48181078a01140ff40558032013c01b801f000a0e0c27b836f01da0724037404f811a273a00dc019000a02341e883d5008200e400e8001059a12e400d83170092271428b404d80560a1a00dc08d003600640c081ff013e01540174033800e13bc25c4019811a046c2a081510add005e00280df0a220e040c44007879e0e1c25c4005807e0234002836706d2019c06f81b9010500160468005060e0c140038033003a005c050829c802f02340028307060a001c019801d000200fc28882e901060064017821d0305003e06f81f501e1001e0078005000e04ec1858305060e00fc0468017021a046c08e811511c603c4091836105da0bac14e801d021e08b43d8804d0486026c11180fb0a2201ac11084b1035a104c06180bf0a4e05bc073894e809b046c016c8e3022a0474086812100ea01240b680c2802f04ec01f83750af20a741228361013a02c2007c00f002e046c1228578804315bc16c8374800b0d141e981cb092600fc04680050ade0dd402b82d90a22020c03d80ad03ea00b412281b700420024001894a800b00fc002800300be0132002c34507a6072c0468061001e001406281ff009e088c02a83df01c5018601f834503f60f4c0038061005a06dc02fc009129500fe01f805d883206d202dc3450a5e012202bc05b011a15bc0118021137e09142a2403f80ae00fc4a5405780ae0192026c34507a6072c02681b713a201660fa814280af02340bd80cb009203340e781ff03ba088c0b24053810a02a4040405182ba2552025c00f1186007c47640179392044c00b403f82ae0042014c009026d005e00b80c8804f002409640178126044c1ca4015802a005c1f6894b04de0056013801500120fac1f28945028e262a013c0150022064c08489a4802b009c00a83ed12920fb41f2894f07be0f74014835912960a1414484fd114900a64a782e705f208ec49880db1149009e1f6894c802b0fb400a894d07da00541f2894f1292254c17d8525114900561f28009002a24e40a3896e802b00541f280091286051c4c44015802a009c0a382fb001205ca013c01500120fac49e898701d20cac0b1401587ca0fac004893f1316015c008c0150022009c4b081191151009e025801511d201cc46a40158022009c025803f00a2034400a84cf031e035c09388b6802b03442338015005222d2028c051083214fa028c2fb026222e201fc0110096014404b80e7113a22cc23981b100ce00fa028c0110096014423680f5112d014646788d9118611cc0cc404b8022025c07388b0802300240138937002224f447180511286133c0bf892700962342028c00900a2234417d89af04c20d64144892704f20a02028c0091275004600488e30002002449b88e3120624ec4688927017210744a0801107f62512026c08d000206ca01fc08d011200fc02681771396059a026c9c1024205b4077840c80970234024800100a100ce0118039059e020a014c0e901820382013c027005200cc00b8131114d00ce0148009002e24d2014c029002e00cc0258971024e0fc4457404b809625d44b5896d0a560d6400082b51219012e08288ae8067)) (q (ReplayFast.packedGroup 3 0x840058005001a01240098511015e00f400082430e8d000600680070ade02340098021007e002c28880af007a00040c1400d800a002c003802106ea15bc01f800d070606941d48511083602b4122800f0e8e00f2007c00b007e00340038021000a0dd41c181a50752144400c841b03ea06340ea816d05120f4c17c831504c20142002c1a9000a0036005803f001d0016002800700160dd414b817c80170064002800b06da0d6400682f900ca007c05d894a801b006401f800700420dd4005838306ca06940068015035201640db4015800e0dd400c800b00420e0c1b281a5035200fc00683430af1002e04680830016) (ReplayFast.packedGroup 2 0xc03280070002000c032800480030004005400791a6000446b40038006002400640018002001c0088009004e251c0128191014d001e0988027002222f40a381d7134622e420c89a5000d000647080011185003600288d2801700044964007916a069c45d4005800224a2001c0030095000601f80070ade)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16170 : (runProg 6 (evenMask 217) (s16170,get4 s16170 0) p16170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u132 := (R Z3351 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have good : Claims4 f s16170 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5816,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u96 Z1559 96),Z2662,Z4861⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6592 u35 35) u99 99),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R Z1919 u69 69) u97 97),Z2988,Z5087⟩,⟨⟨(R Z1039 u68 68),(R Z7304 u13 13),(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R Z2161 u10 10),Z3235,Z5330⟩,⟨⟨(R u74 Z1347 74),(R (R Z7776 u35 35) u99 99),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2375 112),Z3708,Z5571⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5858,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1602 96),(R u118 Z2770 118),Z4909⟩,⟨⟨Z765,(R (R (R Z6797 u35 35) u68 68) u99 99),Z765,Z765⟩,(R u118 Z1969 118),Z3033,Z5164⟩,⟨⟨Z1148,(R Z7376 u37 37),Z1148,Z1148⟩,(R Z2214 u35 35),(R u112 (R u96 Z3300 96) 112),Z5380⟩,⟨Z1399,(R u48 Z2411 48),Z3829,Z5649⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R (R Z6068 u6 6) u35 35) u99 99),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1643 96),Z2820,Z5001⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z6891 u6 6) u7 7),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2038 48),Z3081,Z5198⟩,⟨⟨(R u32 Z1216 32),(R (R Z7535 u35 35) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2259 48),Z3434,Z5414⟩,⟨(R u32 Z1432 32),(R u48 Z2465 48),Z3881,Z5692⟩⟩,⟨⟨⟨(R u67 Z547 67),Z6408,(R u67 Z547 67),(R u67 Z547 67)⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R u113 Z2921 113),Z5052⟩,⟨⟨Z980,(R (R (R (R Z7073 u7 7) u13 13) u35 35) u99 99),Z980,Z980⟩,Z2083,Z3154,Z5286⟩,⟨⟨Z1281,(R (R Z7701 u35 35) u99 99),Z1281,Z1281⟩,Z2334,Z3575,Z5534⟩,⟨Z1508,(R u113 Z2515 113),Z4764,Z5766⟩⟩⟩,⟨⟨⟨⟨Z158,Z5833,Z158,Z158⟩,(R u32 Z1573 32),Z2673,Z4867⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z6660,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1924,(R Z2996 u114 114),Z5128⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z7343,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,(R u74 Z2171 74),Z3250,Z5337⟩,⟨⟨(R u74 Z1352 74),(R (R Z7784 u35 35) u99 99),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2386 112),Z3715,Z5579⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5870,(R u67 Z343 67),(R u67 Z343 67)⟩,(R u96 Z1607 96),(R u118 (R Z2781 u114 114) 118),Z4927⟩,⟨⟨Z775,(R (R (R Z6830 u35 35) u68 68) u99 99),Z775,Z775⟩,(R (R Z2002 u7 7) u35 35),Z3047,Z5170⟩,⟨⟨Z1181,(R (R (R Z7414 u13 13) u35 35) u99 99),Z1181,Z1181⟩,Z2228,Z3331,Z5391⟩,⟨Z1407,(R u112 Z2431 112),Z3859,Z5662⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R (R Z6136 u7 7) u35 35) u99 99),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u96 Z1648 96),Z2836,Z5017⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6921 u6 6),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2048 48),Z3104,Z5204⟩,⟨⟨(R u96 Z1229 96),(R (R Z7588 u35 35) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2274 112),Z3452,Z5467⟩,⟨(R u96 Z1450 96),(R u112 Z2473 112),Z3885,Z5706⟩⟩,⟨⟨⟨Z557,Z6440,Z557,Z557⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u113 Z2930 113),Z5061⟩,⟨⟨Z993,(R (R (R Z7119 u7 7) u35 35) u99 99),Z993,Z993⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3158,Z5294⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7711 u37 37),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2339,Z3616,Z5540⟩,⟨(R Z1516 u85 85),(R u113 Z2605 113),Z4777,Z5772⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5839,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,(R u32 Z1578 32),(R Z2678 u114 114),Z4885⟩,⟨⟨Z721,Z6696,Z721,Z721⟩,(R u118 Z1956 118),Z3005,Z5136⟩,⟨⟨Z1133,Z7361,Z1133,Z1133⟩,(R u74 Z2180 74),Z3260,Z5356⟩,⟨⟨Z1374,(R (R Z7794 u35 35) u99 99),Z1374,Z1374⟩,(R u48 Z2402 48),Z3759,Z5585⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u7 7),Z5930,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,(R u32 Z1630 32),(R u118 (R Z2786 u114 114) 118),Z4936⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R Z6848 u35 35) u37 37) u68 68) u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2023,Z3051,Z5179⟩,⟨⟨(R Z1195 u85 85),(R (R Z7492 u35 35) u99 99),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2240 u99 99),Z3339,Z5397⟩,⟨(R u32 Z1414 32),(R u112 Z2435 112),Z3873,Z5671⟩⟩,⟨⟨⟨Z512,(R Z6168 u7 7),Z512,Z512⟩,(R u96 Z1654 96),(R Z2864 u54 54),Z5029⟩,⟨⟨Z941,(R (R (R Z6950 u6 6) u35 35) u99 99),Z941,Z941⟩,(R u112 Z2064 112),Z3115,Z5250⟩,⟨⟨(R u96 Z1244 96),(R (R Z7601 u35 35) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2281 112),Z3463,Z5507⟩,⟨(R u96 Z1457 96),(R u112 Z2478 112),Z4743,Z5728⟩⟩,⟨⟨⟨Z590,Z6524,Z590,Z590⟩,(R Z1843 u35 35),(R u113 Z2937 113),Z5071⟩,⟨⟨Z1016,(R (R (R Z7139 u7 7) u35 35) u99 99),Z1016,Z1016⟩,(R (R Z2131 u73 73) u97 97),(R Z3182 u54 54),Z5301⟩,⟨⟨(R Z1328 u10 10),(R (R Z7737 u35 35) u99 99),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2343,Z3653,Z5547⟩,⟨(R u32 Z1534 32),(R Z2626 u99 99),Z4795,Z5784⟩⟩⟩,⟨⟨⟨⟨Z293,Z5848,Z293,Z293⟩,(R u32 Z1582 32),(R u118 (R u113 Z2713 113) 118),Z4900⟩,⟨⟨Z761,(R (R (R (R Z6739 u7 7) u35 35) u68 68) u99 99),Z761,Z761⟩,(R u118 Z1962 118),(R (R (R Z3021 u51 51) u57 57) u187 187),Z5151⟩,⟨⟨(R u118 Z1139 118),(R (R Z7366 u35 35) u99 99),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2189,(R u48 (R u32 Z3274 32) 48),Z5362⟩,⟨Z1381,(R u48 Z2407 48),Z3763,Z5624⟩⟩,⟨⟨⟨Z383,(R Z6008 u68 68),Z383,Z383⟩,(R u32 Z1638 32),Z2797,Z4960⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6853 u35 35) u68 68) u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2028 u99 99),Z3074,Z5189⟩,⟨⟨Z1201,(R (R Z7522 u35 35) u99 99),Z1201,Z1201⟩,(R u48 Z2248 48),Z3395,Z5404⟩,⟨(R u32 Z1425 32),(R u48 Z2457 48),Z3877,Z5686⟩⟩,⟨⟨⟨Z531,Z6288,Z531,Z531⟩,Z1712,(R u118 Z2870 118),Z5038⟩,⟨⟨Z967,(R (R (R Z7002 u6 6) u35 35) u99 99),Z967,Z967⟩,(R u112 Z2071 112),Z3150,Z5270⟩,⟨⟨Z1255,Z7695,Z1255,Z1255⟩,Z2295,Z3531,Z5526⟩,⟨Z1498,(R u112 Z2484 112),Z4752,Z5748⟩⟩,⟨⟨⟨Z647,(R (R (R Z6570 u35 35) u37 37) u99 99),Z647,Z647⟩,(R (R Z1866 u68 68) u99 99),Z2959,Z5080⟩,⟨⟨Z1030,(R (R (R Z7144 u7 7) u35 35) u99 99),Z1030,Z1030⟩,Z2136,Z3211,Z5311⟩,⟨⟨(R u74 Z1339 74),(R (R (R Z7770 u35 35) u37 37) u99 99),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u48 Z2360 48),Z3675,Z5564⟩,⟨(R u96 Z1548 96),Z2647,Z4837,Z5795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5819,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u96 Z1560 96),Z2663,Z4862⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6596 u35 35) u99 99),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z1920 u69 69) u97 97),Z2991,Z5108⟩,⟨⟨(R Z1040 u68 68),(R (R Z7311 u35 35) u99 99),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R Z2162 u10 10),Z3236,Z5333⟩,⟨⟨Z1348,(R (R Z7778 u35 35) u99 99),Z1348,Z1348⟩,(R u112 Z2376 112),Z3710,Z5574⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5861,(R u67 Z331 67),(R u67 Z331 67)⟩,(R u96 Z1604 96),(R u118 Z2774 118),Z4914⟩,⟨⟨Z771,(R Z6800 u68 68),Z771,Z771⟩,(R u118 Z1970 118),Z3034,Z5165⟩,⟨⟨(R u21 Z1149 21),Z7377,(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2218,(R u112 (R u96 Z3306 96) 112),Z5381⟩,⟨Z1401,(R u112 Z2428 112),Z3830,Z5651⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6092 u6 6),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1644 96),Z2830,Z5013⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z6892 u6 6) u7 7) u35 35) u99 99),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2039 48),Z3092,Z5200⟩,⟨⟨(R u32 Z1218 32),(R (R Z7536 u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2260 48),Z3437,Z5416⟩,⟨(R u96 Z1440 96),(R u48 Z2469 48),Z3882,Z5702⟩⟩,⟨⟨⟨Z548,(R (R Z6416 u35 35) u99 99),Z548,Z548⟩,Z1749,(R u113 Z2924 113),Z5053⟩,⟨⟨(R Z984 u81 81),(R (R (R Z7086 u7 7) u35 35) u99 99),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2084,Z3155,Z5290⟩,⟨⟨Z1284,(R (R Z7702 u35 35) u99 99),Z1284,Z1284⟩,Z2335,Z3579,Z5537⟩,⟨Z1511,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4766,Z5767⟩⟩⟩,⟨⟨⟨⟨Z159,Z5834,Z159,Z159⟩,(R u32 Z1574 32),(R Z2675 u114 114),Z4875⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z6664,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,(R (R Z1950 u6 6) u54 54),(R Z2997 u114 114),Z5131⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R Z7344 u35 35) u99 99),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,(R u74 Z2172 74),Z3251,Z5338⟩,⟨⟨(R u74 Z1353 74),(R (R Z7785 u35 35) u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2388 112),Z3716,Z5580⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5871,(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1608 96),(R u118 (R Z2782 u114 114) 118),Z4929⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6831 u37 37) u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2007,Z3048,Z5172⟩,⟨⟨Z1184,(R (R (R Z7435 u13 13) u35 35) u99 99),Z1184,Z1184⟩,Z2231,Z3333,Z5393⟩,⟨Z1408,(R u112 Z2432 112),Z3860,Z5668⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6156 u7 7),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1649 96),Z2837,Z5019⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6922 u6 6),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2050 48),Z3105,Z5206⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7597 u35 35) u37 37) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2275 112),Z3455,Z5470⟩,⟨(R u96 Z1451 96),(R u112 Z2474 112),Z3886,Z5707⟩⟩,⟨⟨⟨(R Z561 u73 73),Z6444,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1818,(R u113 Z2933 113),Z5066⟩,⟨⟨Z999,(R (R (R Z7128 u7 7) u35 35) u99 99),Z999,Z999⟩,Z2110,Z3168,Z5296⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R (R Z7733 u35 35) u37 37) u99 99),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2340,Z3617,Z5541⟩,⟨(R u32 Z1520 32),(R u113 Z2612 113),Z4789,Z5773⟩⟩⟩,⟨⟨⟨⟨Z287,Z5841,Z287,Z287⟩,(R u32 Z1579 32),(R Z2680 u114 114),Z4887⟩,⟨⟨(R Z747 u13 13),Z6704,(R Z747 u13 13),(R Z747 u13 13)⟩,(R u118 Z1958 118),Z3006,Z5137⟩,⟨⟨(R u118 Z1134 118),(R (R (R Z7362 u35 35) u37 37) u99 99),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u74 Z2181 74),Z3261,Z5359⟩,⟨⟨Z1375,(R Z7802 u37 37),Z1375,Z1375⟩,(R u48 Z2403 48),Z3760,Z5586⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z5942,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,(R u32 Z1632 32),Z2787,Z4948⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6849 u35 35) u68 68) u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2024 u99 99),Z3052,Z5181⟩,⟨⟨(R Z1196 u85 85),Z7494,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2242,Z3341,Z5399⟩,⟨(R u32 Z1418 32),(R u112 Z2436 112),Z3874,Z5679⟩⟩,⟨⟨⟨Z518,Z6244,Z518,Z518⟩,(R u96 Z1656 96),Z2865,Z5032⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R Z6962 u6 6) u35 35) u99 99),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R u112 Z2065 112),Z3121,Z5251⟩,⟨⟨(R u96 Z1245 96),(R (R Z7602 u35 35) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2285 112),Z3465,Z5520⟩,⟨(R u96 Z1458 96),(R u112 Z2479 112),Z4744,Z5731⟩⟩,⟨⟨⟨(R Z591 u10 10),Z6528,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1856,(R u113 Z2939 113),Z5072⟩,⟨⟨Z1017,(R (R (R Z7141 u7 7) u35 35) u99 99),Z1017,Z1017⟩,(R (R Z2133 u73 73) u97 97),(R Z3184 u54 54),Z5302⟩,⟨⟨(R Z1330 u10 10),(R (R Z7738 u35 35) u99 99),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2345,Z3658,Z5548⟩,⟨(R u32 Z1535 32),Z2628,Z4797,Z5785⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5849,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1599 96),(R u113 Z2718 113),Z4902⟩,⟨⟨Z762,(R (R (R Z6770 u35 35) u68 68) u99 99),Z762,Z762⟩,Z1963,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5153⟩,⟨⟨(R u118 Z1140 118),(R (R Z7367 u35 35) u99 99),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2193,(R u48 (R u32 Z3280 32) 48),Z5374⟩,⟨Z1385,(R u48 Z2408 48),Z3826,Z5631⟩⟩,⟨⟨⟨Z403,(R Z6016 u68 68),Z403,Z403⟩,(R u32 Z1639 32),Z2807,Z4992⟩,⟨⟨Z883,(R (R (R Z6854 u35 35) u68 68) u99 99),Z883,Z883⟩,Z2030,Z3077,Z5191⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7531 u35 35) u37 37) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2253 48),Z3397,Z5406⟩,⟨(R u32 Z1426 32),(R u48 Z2458 48),Z3878,Z5687⟩⟩,⟨⟨⟨(R u67 Z543 67),(R (R (R Z6316 u13 13) u35 35) u99 99),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1723,(R u118 Z2878 118),Z5040⟩,⟨⟨(R u67 Z968 67),(R (R (R Z7005 u6 6) u35 35) u99 99),(R u67 Z968 67),(R u67 Z968 67)⟩,(R u112 Z2073 112),Z3151,Z5271⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R Z7697 u35 35) u37 37) u99 99),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2307,Z3564,Z5529⟩,⟨Z1502,(R u112 Z2487 112),Z4758,Z5751⟩⟩,⟨⟨⟨Z648,(R (R (R Z6572 u35 35) u37 37) u99 99),Z648,Z648⟩,(R (R Z1869 u68 68) u99 99),Z2965,Z5081⟩,⟨⟨(R Z1036 u68 68),(R (R Z7151 u7 7) u37 37),(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z2144,Z3222,Z5312⟩,⟨⟨(R u74 Z1341 74),(R (R (R Z7772 u35 35) u37 37) u99 99),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2361 48),Z3680,Z5566⟩,⟨(R u96 Z1556 96),Z2648,Z4847,Z5801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5826,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u96 Z1561 96),Z2664,Z4864⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6600 u35 35) u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z1922 u69 69) u97 97),(R Z2993 u114 114),Z5109⟩,⟨⟨(R Z1041 u68 68),Z7313,(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u74 Z2166 74),Z3248,Z5334⟩,⟨⟨(R u74 Z1349 74),(R (R Z7779 u35 35) u99 99),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2378 112),Z3712,Z5575⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5862,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u96 Z1605 96),(R u118 Z2776 118),Z4915⟩,⟨⟨Z773,(R (R (R Z6809 u35 35) u68 68) u99 99),Z773,Z773⟩,Z1972,Z3041,Z5166⟩,⟨⟨Z1155,Z7396,Z1155,Z1155⟩,Z2219,(R u112 (R u96 Z3309 96) 112),Z5389⟩,⟨Z1402,(R u112 Z2429 112),Z3831,Z5655⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6120 u7 7),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1645 96),Z2834,Z5014⟩,⟨⟨Z920,(R (R (R Z6893 u6 6) u7 7) u37 37),Z920,Z920⟩,(R u48 Z2044 48),Z3101,Z5201⟩,⟨⟨(R u32 Z1219 32),(R (R Z7537 u35 35) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2261 48),Z3439,Z5417⟩,⟨(R u96 Z1444 96),(R u48 Z2471 48),Z3883,Z5703⟩⟩,⟨⟨⟨(R u67 Z555 67),Z6428,(R u67 Z555 67),(R u67 Z555 67)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u113 Z2927 113),Z5055⟩,⟨⟨Z989,(R Z7091 u7 7),Z989,Z989⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3156,Z5291⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7703 u35 35) u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2337,Z3614,Z5538⟩,⟨(R Z1513 u85 85),(R u113 Z2602 113),Z4768,Z5768⟩⟩⟩,⟨⟨⟨⟨Z160,Z5836,Z160,Z160⟩,(R u32 Z1575 32),(R Z2676 u114 114),Z4881⟩,⟨⟨(R u74 Z702 74),Z6672,(R u74 Z702 74),(R u74 Z702 74)⟩,(R u118 Z1953 118),(R Z2998 u114 114),Z5132⟩,⟨⟨Z1095,(R (R Z7353 u35 35) u99 99),Z1095,Z1095⟩,(R u74 Z2177 74),Z3252,Z5339⟩,⟨⟨Z1355,(R (R Z7791 u35 35) u99 99),Z1355,Z1355⟩,(R u112 Z2389 112),Z3719,Z5581⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5872,(R u67 Z345 67),(R u67 Z345 67)⟩,(R u32 Z1627 32),(R u118 (R Z2783 u114 114) 118),Z4930⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6833 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2018,Z3049,Z5174⟩,⟨⟨Z1193,(R (R (R (R Z7453 u13 13) u35 35) u37 37) u99 99),Z1193,Z1193⟩,(R Z2236 u99 99),Z3335,Z5395⟩,⟨Z1409,(R u112 Z2433 112),Z3861,Z5669⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6160 u7 7),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1651 96),Z2838,Z5020⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z6923 u6 6) u35 35) u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u112 Z2058 112),Z3108,Z5233⟩,⟨⟨(R u96 Z1241 96),(R (R Z7598 u35 35) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2279 112),Z3456,Z5472⟩,⟨(R u96 Z1452 96),(R u112 Z2475 112),Z4733,Z5716⟩⟩,⟨⟨⟨Z565,Z6512,Z565,Z565⟩,Z1834,(R u113 Z2934 113),Z5067⟩,⟨⟨Z1005,(R (R (R (R Z7137 u7 7) u35 35) u37 37) u99 99),Z1005,Z1005⟩,Z2115,(R Z3179 u54 54),Z5297⟩,⟨⟨Z1307,(R (R Z7734 u35 35) u99 99),Z1307,Z1307⟩,Z2341,Z3619,Z5543⟩,⟨(R u32 Z1523 32),(R u113 Z2614 113),Z4791,Z5775⟩⟩⟩,⟨⟨⟨⟨Z288,Z5842,Z288,Z288⟩,(R u32 Z1580 32),(R u118 (R u113 Z2708 113) 118),Z4888⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z6708,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,Z1959,Z3009,Z5149⟩,⟨⟨(R u118 Z1137 118),(R (R Z7363 u35 35) u99 99),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u74 Z2182 74),Z3262,Z5360⟩,⟨⟨Z1376,(R Z7816 u37 37),Z1376,Z1376⟩,(R u48 Z2405 48),Z3761,Z5597⟩⟩,⟨⟨⟨(R Z378 u7 7),(R (R Z5960 u7 7) u68 68),(R Z378 u7 7),(R Z378 u7 7)⟩,(R u32 Z1635 32),Z2795,Z4950⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6850 u35 35) u68 68) u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R Z2025 u99 99),Z3054,Z5182⟩,⟨⟨(R Z1198 u85 85),Z7512,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2243 48),Z3393,Z5401⟩,⟨(R u32 Z1419 32),(R u112 Z2437 112),Z3875,Z5680⟩⟩,⟨⟨⟨Z519,Z6252,Z519,Z519⟩,(R u96 Z1657 96),(R Z2866 u54 54),Z5035⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R Z6983 u6 6) u35 35) u99 99),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,(R u112 Z2067 112),Z3144,Z5256⟩,⟨⟨(R u96 Z1247 96),(R (R Z7688 u35 35) u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2286 112),Z3467,Z5521⟩,⟨Z1466,(R u112 Z2481 112),Z4745,Z5737⟩⟩,⟨⟨⟨(R u74 Z594 74),(R (R Z6536 u35 35) u99 99),(R u74 Z594 74),(R u74 Z594 74)⟩,Z1858,Z2946,Z5076⟩,⟨⟨Z1022,(R (R (R Z7142 u7 7) u35 35) u99 99),Z1022,Z1022⟩,(R (R Z2134 u73 73) u97 97),(R u118 Z3189 118),Z5308⟩,⟨⟨(R Z1333 u10 10),(R (R Z7739 u35 35) u99 99),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2349 48),Z3660,Z5549⟩,⟨(R u96 Z1546 96),Z2645,Z4816,Z5787⟩⟩⟩,⟨⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5851,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1600 96),(R u113 Z2719 113),Z4903⟩,⟨⟨Z763,(R (R (R (R Z6784 u13 13) u35 35) u68 68) u99 99),Z763,Z763⟩,(R u118 Z1966 118),(R (R (R Z3025 u51 51) u57 57) u187 187),Z5155⟩,⟨⟨(R u118 Z1141 118),(R (R Z7368 u35 35) u99 99),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2202,(R u48 (R u32 Z3283 32) 48),Z5376⟩,⟨Z1390,(R u48 Z2409 48),Z3827,Z5637⟩⟩,⟨⟨⟨(R Z404 u68 68),(R (R Z6042 u6 6) u13 13),(R Z404 u68 68),(R Z404 u68 68)⟩,(R u32 Z1640 32),Z2818,Z4994⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z6855 u35 35) u68 68) u99 99),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,(R u48 Z2032 48),Z3078,Z5192⟩,⟨⟨(R u32 Z1210 32),(R (R Z7532 u35 35) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2254 48),Z3399,Z5407⟩,⟨(R u32 Z1430 32),(R u48 Z2460 48),Z3879,Z5689⟩⟩,⟨⟨⟨Z545,(R (R Z6320 u13 13) u37 37),Z545,Z545⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R u118 Z2879 118),Z5041⟩,⟨⟨Z969,(R (R Z7014 u6 6) u37 37),Z969,Z969⟩,(R u112 Z2074 112),Z3152,Z5273⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z7698 u35 35) u99 99),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2330,Z3566,Z5530⟩,⟨Z1504,(R u113 Z2511 113),Z4761,Z5761⟩⟩,⟨⟨⟨Z654,(R (R Z6580 u35 35) u99 99),Z654,Z654⟩,(R Z1870 u68 68),(R (R (R Z2967 u50 50) u57 57) u186 186),Z5082⟩,⟨⟨Z1037,(R Z7297 u13 13),Z1037,Z1037⟩,(R Z2158 u10 10),Z3223,Z5328⟩,⟨⟨Z1342,(R (R (R Z7773 u35 35) u37 37) u99 99),Z1342,Z1342⟩,(R u48 Z2362 48),Z3684,Z5568⟩,⟨(R u96 Z1557 96),(R (R (R Z2652 u50 50) u51 51) u180 180),Z4848,Z5813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z5831,(R (R (R u67 Z139 67) u68 68) u99 99),(R (R (R u67 Z139 67) u68 68) u99 99)⟩,Z1572,Z2671,Z4866⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6632,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1923 u69 69) u97 97),(R Z2994 u114 114),Z5113⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z7325,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,(R u74 Z2169 74),Z3249,Z5336⟩,⟨⟨(R u74 Z1350 74),(R (R Z7780 u35 35) u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2385 112),Z3713,Z5576⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5867,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1606 96),(R u118 Z2780 118),Z4917⟩,⟨⟨Z774,(R Z6829 u68 68),Z774,Z774⟩,(R (R Z2001 u7 7) u37 37),Z3046,Z5168⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z7402 u13 13) u35 35) u99 99),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2227,(R u112 (R u96 Z3310 96) 112),Z5390⟩,⟨Z1406,(R u112 Z2430 112),Z3832,Z5659⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6128 u7 7),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1647 96),Z2835,Z5015⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6898 u6 6) u7 7),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u48 Z2047 48),Z3103,Z5202⟩,⟨⟨(R u32 Z1221 32),(R (R Z7538 u35 35) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2269 112),Z3451,Z5453⟩,⟨(R u96 Z1445 96),(R u112 Z2472 112),Z3884,Z5704⟩⟩,⟨⟨⟨(R u67 Z556 67),Z6436,(R u67 Z556 67),(R u67 Z556 67)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u113 Z2928 113),Z5056⟩,⟨⟨Z992,(R Z7103 u7 7),Z992,Z992⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3157,Z5292⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z7704 u35 35) u99 99),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2338,Z3615,Z5539⟩,⟨(R Z1514 u85 85),(R u113 Z2603 113),Z4774,Z5770⟩⟩⟩,⟨⟨⟨⟨Z161,Z5837,Z161,Z161⟩,(R u32 Z1577 32),(R Z2677 u114 114),Z4882⟩,⟨⟨(R u74 Z704 74),Z6692,(R u74 Z704 74),(R u74 Z704 74)⟩,Z1954,Z2999,Z5134⟩,⟨⟨(R (R Z1121 u6 6) u54 54),Z7360,(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,(R u74 Z2178 74),Z3253,Z5353⟩,⟨⟨Z1360,(R (R Z7792 u35 35) u99 99),Z1360,Z1360⟩,Z2401,Z3758,Z5582⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z5918 u35 35) u99 99),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1628 32),(R u118 (R Z2785 u114 114) 118),Z4935⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6839 u35 35) u68 68) u99 99),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2019,Z3050,Z5177⟩,⟨⟨Z1194,(R (R (R Z7457 u13 13) u35 35) u99 99),Z1194,Z1194⟩,(R Z2237 u99 99),Z3337,Z5396⟩,⟨Z1411,(R u112 Z2434 112),Z3863,Z5670⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6164 u7 7),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1652 96),Z2839,Z5028⟩,⟨⟨Z936,(R (R (R (R Z6937 u6 6) u13 13) u35 35) u99 99),Z936,Z936⟩,(R u112 Z2061 112),Z3109,Z5248⟩,⟨⟨(R u96 Z1242 96),(R (R Z7599 u35 35) u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2280 112),Z3460,Z5488⟩,⟨(R u96 Z1456 96),(R u112 Z2477 112),Z4741,Z5724⟩⟩,⟨⟨⟨(R Z588 u10 10),Z6520,(R Z588 u10 10),(R Z588 u10 10)⟩,(R Z1839 u35 35),(R u113 Z2936 113),Z5069⟩,⟨⟨Z1014,(R (R (R Z7138 u7 7) u35 35) u99 99),Z1014,Z1014⟩,Z2121,(R Z3180 u54 54),Z5299⟩,⟨⟨Z1316,(R (R Z7735 u35 35) u99 99),Z1316,Z1316⟩,Z2342,Z3620,Z5544⟩,⟨(R u32 Z1532 32),(R u113 Z2616 113),Z4793,Z5777⟩⟩⟩,⟨⟨⟨⟨Z289,Z5846,Z289,Z289⟩,(R u32 Z1581 32),(R u118 (R u113 Z2712 113) 118),Z4899⟩,⟨⟨(R Z749 u7 7),(R (R (R (R Z6722 u6 6) u35 35) u68 68) u99 99),(R Z749 u7 7),(R Z749 u7 7)⟩,(R u118 Z1960 118),Z3018,Z5150⟩,⟨⟨Z1138,(R (R Z7364 u35 35) u99 99),Z1138,Z1138⟩,Z2183,Z3264,Z5361⟩,⟨Z1380,(R u48 Z2406 48),Z3762,Z5616⟩⟩,⟨⟨⟨Z382,(R (R (R Z5996 u35 35) u68 68) u99 99),Z382,Z382⟩,(R u32 Z1636 32),Z2796,Z4951⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6852 u35 35) u68 68) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2027,Z3068,Z5188⟩,⟨⟨Z1199,(R (R Z7513 u35 35) u99 99),Z1199,Z1199⟩,(R u48 Z2247 48),Z3394,Z5402⟩,⟨(R u32 Z1420 32),(R u48 Z2456 48),Z3876,Z5685⟩⟩,⟨⟨⟨Z522,(R (R Z6260 u35 35) u99 99),Z522,Z522⟩,(R u96 Z1658 96),(R u118 Z2867 118),Z5036⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z7001 u6 6) u35 35) u37 37) u99 99),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R u112 Z2070 112),Z3147,Z5257⟩,⟨⟨Z1254,(R Z7689 u37 37),Z1254,Z1254⟩,(R u112 Z2287 112),Z3515,Z5525⟩,⟨(R u21 Z1484 21),(R u112 Z2482 112),Z4749,Z5743⟩⟩,⟨⟨⟨(R Z616 u68 68),Z6560,(R Z616 u68 68),(R Z616 u68 68)⟩,(R Z1865 u99 99),Z2958,Z5078⟩,⟨⟨Z1028,(R (R (R Z7143 u7 7) u35 35) u99 99),Z1028,Z1028⟩,(R (R Z2135 u73 73) u97 97),Z3207,Z5309⟩,⟨⟨(R u74 Z1336 74),(R Z7747 u37 37),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2351 48),Z3672,Z5550⟩,⟨(R u96 Z1547 96),Z2646,Z4824,Z5788⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5852,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1601 96),(R u113 Z2724 113),Z4904⟩,⟨⟨Z764,(R (R Z6787 u13 13) u68 68),Z764,Z764⟩,(R u118 Z1967 118),Z3030,Z5156⟩,⟨⟨(R Z1142 u85 85),(R (R Z7369 u35 35) u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2205,(R u48 (R u32 Z3284 32) 48),Z5378⟩,⟨Z1398,(R u48 Z2410 48),Z3828,Z5642⟩⟩,⟨⟨⟨(R Z405 u68 68),(R (R (R Z6066 u6 6) u35 35) u99 99),(R Z405 u68 68),(R Z405 u68 68)⟩,(R u32 Z1642 32),Z2819,Z5000⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6871 u68 68),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2035 48),Z3080,Z5194⟩,⟨⟨(R u32 Z1215 32),(R (R Z7533 u35 35) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2255 48),Z3433,Z5413⟩,⟨(R u32 Z1431 32),(R u48 Z2461 48),Z3880,Z5691⟩⟩,⟨⟨⟨(R u67 Z546 67),Z6380,(R u67 Z546 67),(R u67 Z546 67)⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z2891,Z5043⟩,⟨⟨(R u67 Z979 67),(R (R (R Z7059 u7 7) u35 35) u99 99),(R u67 Z979 67),(R u67 Z979 67)⟩,(R u112 Z2076 112),Z3153,Z5276⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7699 u35 35) u99 99),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2331,Z3572,Z5531⟩,⟨Z1505,(R u113 Z2512 113),Z4762,Z5764⟩⟩,⟨⟨⟨Z660,(R (R Z6588 u35 35) u99 99),Z660,Z660⟩,Z1899,Z2982,Z5086⟩,⟨⟨(R Z1038 u68 68),(R (R (R Z7298 u13 13) u35 35) u99 99),(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R Z2159 u10 10),Z3234,Z5329⟩,⟨⟨(R u74 Z1343 74),(R (R (R Z7775 u35 35) u37 37) u99 99),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2364 48),Z3707,Z5570⟩,⟨(R u96 Z1558 96),Z2659,Z4860,Z5815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16170 ok16170)
