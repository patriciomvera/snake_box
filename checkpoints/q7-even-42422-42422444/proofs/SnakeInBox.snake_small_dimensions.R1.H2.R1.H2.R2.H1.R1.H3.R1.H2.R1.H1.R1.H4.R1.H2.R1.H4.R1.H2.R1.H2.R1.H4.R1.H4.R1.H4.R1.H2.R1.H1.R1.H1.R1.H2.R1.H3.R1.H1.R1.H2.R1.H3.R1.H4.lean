import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s43665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227907) (lf 9224254832549881741348) (lf 90117)) (node (lf 22542605918217) (lf 981896874993221667) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459208065542299652) (lf 9371909855430677545006) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054863) (lf 1157562558757945448) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740152582155) (lf 3391789) (lf 9224416979728653418564) (lf 24740152582155)) (node (lf 11879702671) (lf 8043708236831480463376) (lf 11879702671) (lf 11879702671)) (node (lf 44535388921925) (lf 9150666042126304673878) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 9224254817156718952456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6493974569610265067656) (lf 3539297) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639143) (lf 7896026204447548293148) (lf 12416639143) (lf 12416639143)) (node (lf 185823505580115) (lf 1157509776159227918) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880275) (lf 9002920912068589207564) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861581) (lf 107212852977692) (lf 12684861581) (lf 12684861581)) (node (lf 12685107357) (lf 9298059819944828796958) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 141298250907684) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 1107963581578444814) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1122437) (lf 3293449) (lf 1098968476817391652) (lf 1122437)) (node (lf 128104984289447) (lf 1144034160575987747) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167328840) (lf 9150548930943806783542) (lf 179226167328840) (lf 179226167328840)) (node (lf 778329) (lf 7748263089678137262088) (lf 778329) (lf 778329))) (node (node (lf 112711552966797) (lf 3350935) (lf 1098989367538319434) (lf 112711552966797)) (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 1157502079175065608) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1107960283043561480) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 116560313417860) (lf 3342701) (lf 116560313417860) (lf 116560313417860)) (node (lf 3825541145) (lf 8043708243428550230044) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230546) (lf 1157540562485264398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028053) (lf 6125012664882062114830) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1318945) (lf 1134986279256350736) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9298140884738121613342) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 1157552658723962918) (lf 67626072629275) (lf 67626072629275)) (node (lf 138005018534075) (lf 7748380193164053757978) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 22541666230281) (lf 3293463) (lf 9002920926362240368678) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 7526983229984559317008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 9371909862027747311674) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 9224011622776840503304) (lf 1777873) (lf 1777873))) (node (node (lf 43433863536651) (lf 3227975) (lf 1108013059601694824) (lf 43433863536651)) (node (lf 16308986039) (lf 8043744270026546003992) (lf 16308986039) (lf 16308986039)) (node (lf 114912858300559) (lf 1157552656710696968) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 7453178237092054122508) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1269787) (lf 3211639) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 7527046288075924013086) (lf 67624193450011) (lf 67624193450011)) (node (lf 1761367) (lf 747682203089248282) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 9224110705267177717774) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10773132750418740527108) (lf 918821190502735902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516145) (lf 7896107275837910876200) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 1098986072023400516) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 9002920919765170602010) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 9224471006431507546150) (lf 110512261177481)) (node (lf 11611185293) (lf 7379517363785671557136) (lf 11611185293) (lf 11611185293)) (node (lf 58829040082955) (lf 9298140910026889052236) (lf 58829040082955) (lf 58829040082955)) (node (lf 15638241477) (lf 738665112927502344) (lf 15638241477) (lf 15638241477))) (node (node (lf 927837191354310790) (lf 3195219) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685058213) (lf 8855148809891132719132) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 1157516373094875148) (lf 5436416017) (lf 5436416017)) (node (lf 139653413453998) (lf 7453232280287582666764) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 120409073901723) (lf 3277179) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532059) (lf 9150404802561591132190) (lf 1532059) (lf 1532059)) (node (lf 135254830153943) (lf 1157560354500165658) (lf 135254830153943) (lf 135254830153943)) (node (lf 9150697582724241866934) (lf 7748542316153569624078) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1324087979945549858) (lf 1116987273641295907) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1515697) (lf 8043618180232095678508) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1044950569250865185) (lf 6241755165) (lf 6241755165)) (node (lf 17114816735) (lf 9224470999834437779482) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 9002920925262728740900) (lf 1106053)) (node (lf 31338833158153) (lf 1135019264605519907) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 9371864822732938641460) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 141303753916524) (lf 6375989279) (lf 6375989279))) (node (node (lf 24740957921293) (lf 3457327) (lf 9076897070334237114436) (lf 24740957921293)) (node (lf 12819226767) (lf 5829873772398985314328) (lf 12819226767) (lf 12819226767)) (node (lf 42336231399437) (lf 9372081014206750490710) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 9002920909869565952008) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12147990681) (lf 3260771) (lf 12147990681) (lf 12147990681)) (node (lf 16577454263) (lf 7600896313666168111132) (lf 16577454263) (lf 16577454263)) (node (lf 981902380739748034) (lf 1157515273717448718) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1990867) (lf 945832894810177548) (lf 1990867) (lf 1990867))) (node (node (lf 2080595983) (lf 702640709056036880) (lf 2080595983) (lf 2080595983)) (node (lf 16980091061) (lf 8043708244528061857822) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1157560355171254308) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 9224480000436622770190) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 9224471005331995918372) (lf 11074117765)) (node (lf 97318121808009) (lf 1135043453861691427) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 9076428662987640897544) (lf 1056857) (lf 1056857))) (node (node (lf 918828892453732493) (lf 3473729) (lf 9224471026222716846154) (lf 918828892453732493)) (node (lf 11879702697) (lf 7527046284777389129752) (lf 11879702697) (lf 11879702697)) (node (lf 8117504253868195217548) (lf 725164211529007112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255283307) (lf 6051171644292049518604) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838921759) (lf 3441009) (lf 5838921759) (lf 5838921759)) (node (lf 12416639145) (lf 9150566931048665137180) (lf 12416639145) (lf 12416639145)) (node (lf 14564368595) (lf 88520216379406) (lf 14564368595) (lf 14564368595)) (node (lf 139104664461525) (lf 8559982882616152113166) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 270353) (lf 810733698323603484) (lf 270353) (lf 270353)) (node (lf 12819325103) (lf 9372026940224896368670) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 1107976778603741222) (lf 138003542139091) (lf 138003542139091)) (node (lf 1135045111048782010) (lf 9076545766473557393434) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 9740205143287027277828) (lf 3424537) (lf 945847188461338662) (lf 9740205143287027277828)) (node (lf 1425580) (lf 8855148803294062952464) (lf 1425580) (lf 1425580)) (node (lf 1044953874766045380) (lf 9371927876426256826426) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1712289) (lf 7453178234893030866952) (lf 1712289) (lf 1712289))) (node (node (lf 9961593105864873598986) (lf 3375433) (lf 9224480049914646020200) (lf 9961593105864873598986)) (node (lf 16241868980) (lf 6198817663272125448220) (lf 16241868980) (lf 16241868980)) (node (lf 13893197967) (lf 1107974028146950152) (lf 13893197967) (lf 13893197967)) (node (lf 17114734823) (lf 9002704739286475030540) (lf 17114734823) (lf 17114734823))) (node (node (lf 32437539397643) (lf 3342711) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548475) (lf 7379481342685233922078) (lf 1548475) (lf 1548475)) (node (lf 6376054867) (lf 909811792090505242) (lf 6376054867) (lf 6376054867)) (node (lf 1684412239320891446) (lf 8560036925811680657422) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 99517145063557) (lf 981891931754414110) (lf 99517145063557) (lf 99517145063557)) (node (lf 499761) (lf 9298086847040151207976) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 1157560357318737988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 945840591391571994) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 7379454313395251101828) (lf 3260709) (lf 909834884116725828) (lf 7379454313395251101828)) (node (lf 846773498580074636) (lf 9371765723749927010320) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 58829979607051) (lf 9372081008709192351820) (lf 58829979607051) (lf 58829979607051)) (node (lf 15369543845) (lf 7453232278088559411208) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3342675) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443154597) (lf 6862945485923151052828) (lf 16443154597) (lf 16443154597)) (node (lf 16174948559) (lf 909804099200434188) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132188794928) (lf 9002758782482003574796) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 119859250954395) (lf 3441021) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124085) (lf 7527109338470707314718) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 1157562553523453978) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393817) (lf 9076707889463073259534) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 127005338443943) (lf 1135002771930857507) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105521) (lf 9371864818334892130348) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 115459526328402) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 7748380198661611896868) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 945846088949710884) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 1135023662652096547) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 117111747289221) (lf 9150485880549023481910) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 1126035157578367094) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000833945388945089052676) (lf 3391797) (lf 945866979670638666) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 7895909108658213191704) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 9372081032898448162936) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 945830695786921992) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12147990661) (lf 3211625) (lf 12147990661) (lf 12147990661)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 1157516373229092878) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1044912086612508684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4228112399) (lf 810727101253836816) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 7896161313535881281566) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 1157532867514368038) (lf 51133398212635) (lf 51133398212635)) (node (lf 13946306041455445885018) (lf 7748371185964799000602) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 13221798021) (lf 3408145) (lf 8560172046994641551398) (lf 13221798021)) (node (lf 128104447385737) (lf 5829873768000938803216) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899512329) (lf 8043699252721969889338) (lf 4899512329) (lf 4899512329)) (node (lf 1827033) (lf 6124958618387998687240) (lf 1827033) (lf 1827033))) (node (node (lf 17043571204107) (lf 3178821) (lf 9076843034835289964626) (lf 17043571204107)) (node (lf 11879686289) (lf 7527109335172172431384) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989720716) (lf 882794046778015752) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129722712141) (lf 7748272099076415275020) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1252047979033116696) (lf 3539313) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 1157559254183215118) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513076) (lf 9224065669270903930894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1319057) (lf 981891931620196380) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 7379481348182792060968) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 909834881834975265) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084829) (lf 8560172040397571784730) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 92918464454791) (lf 3195163) (lf 1044926380263669798) (lf 92918464454791)) (node (lf 59926672416805) (lf 9150341744470226436112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874766045320) (lf 8855401035659521736776) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1892581) (lf 9002704737087451774984) (lf 1892581) (lf 1892581))) (node (node (lf 113811198713999) (lf 3195211) (lf 9224480056511715786868) (lf 113811198713999)) (node (lf 1387141674337476644) (lf 6715326497336932417564) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 5436465229) (lf 1157503178955145228) (lf 5436465229) (lf 5436465229)) (node (lf 17114652879) (lf 7231862344203410636812) (lf 17114652879) (lf 17114652879))) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845873339) (lf 8855220868584682405918) (lf 16845873339) (lf 16845873339)) (node (lf 778327) (lf 945844442769276954) (lf 778327) (lf 778327)) (node (lf 136905775308983) (lf 9224119712466432475150) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026919682631073957) (lf 1144001175226703902) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564857) (lf 9371909852132142661672) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 1157552661139882058) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1044919783193903130) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006739467) (lf 3211559) (lf 8560235113882099269700) (lf 1006739467)) (node (lf 1360113478899384334) (lf 7527172381168909221904) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12175328519691929477130) (lf 9372026966613175435342) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15638257831) (lf 9002758780282980319240) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849055752) (lf 3391835) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443187381) (lf 8043555121041219354652) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 1157552656979132428) (lf 14027432081) (lf 14027432081)) (node (lf 16175145137) (lf 7748515293456293724172) (lf 16175145137) (lf 16175145137))) (node (node (lf 51129237069837) (lf 3359103) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074925) (lf 8043618172535514284062) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 1157516374705487908) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 9002956941965119864846) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 819750800968704134) (lf 963877534855512118) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 1108000967859552338) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 9076545771971115532324) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 2483134469) (lf 3547567) (lf 1044925280752042020) (lf 2483134469)) (node (lf 101716168335525) (lf 1080983764853276707) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 7896134305132256542774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 6051162634893771505672) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3473719) (lf 1044946171472969802) (lf 95118293082253)) (node (lf 7583703087) (lf 7379409281792660979736) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 17247862817) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 1044909887589253128) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 98966516727940) (lf 3195245) (lf 98966516727940) (lf 98966516727940)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045651) (lf 909815644944941070) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675405039931916340) (lf 1125976880844734476) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 999887088878043278) (lf 963849490866135056) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8523341883) (lf 9298122870339612098590) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 945847186716147745) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140411) (lf 9076536759274302636058) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 91268995678343) (lf 3522833) (lf 9224254833649393369126) (lf 91268995678343)) (node (lf 8560118009301034123428) (lf 8043483056850111528976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 8559928836122088685576) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3293509) (lf 9076897078030818508882) (lf 43432789811215)) (node (lf 16174686353) (lf 8043699234030272217112) (lf 16174686353) (lf 16174686353)) (node (lf 5302214671) (lf 909801900177178632) (lf 5302214671) (lf 5302214671)) (node (lf 68727060930637) (lf 9224011624975863758860) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028833030774792) (lf 3277173) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622809) (lf 8855193846986918133790) (lf 16711622809) (lf 16711622809)) (node (lf 16443449557) (lf 1157562552718147598) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040562678857908) (lf 7748371179367729233934) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29140078370853) (lf 783713199668355102) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9150404808059149271080) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 1044942876494856260) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727329366109) (lf 9224254827052323602458) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 110512261111943) (lf 3326235) (lf 1098969576329019430) (lf 110512261111943)) (node (lf 11068532865974057410596) (lf 7527055287578597376016) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 58829174317131) (lf 9372062992111659581512) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892547) (lf 7231862342004387381256) (lf 1892547) (lf 1892547))) (node (node (lf 783713206245908614) (lf 3342667) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11363716799950966136868) (lf 7600770212876601507868) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 1157515273583230988) (lf 5436448841) (lf 5436448841)) (node (lf 139654084739278) (lf 738667311950757900) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 10404369013426366930954) (lf 3162491) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16845889723) (lf 6863008537417445982238) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101266) (lf 88521021685786) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310192311) (lf 882783599538503694) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 918828887084204067) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 9372080988917983051816) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 1107996567665557578) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 1098962979259252762) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 5033287691) (lf 3424553) (lf 9224317900536851087428) (lf 5033287691)) (node (lf 11879702695) (lf 8043699229632225706000) (lf 11879702695) (lf 11879702695)) (node (lf 113263389532354) (lf 9372081013107238862932) (lf 113263389532354) (lf 113263389532354)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 3440993) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 6862999529118679597084) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1107974028415385612) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 9224254819355742208012) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361549) (lf 3473791) (lf 10537361549) (lf 10537361549)) (node (lf 8389107757) (lf 9371783745845017919518) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1157536165915082788) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 9003056021156922195982) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1035927981531652230) (lf 981886979388424227) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336097181701) (lf 9150485876150976970798) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087639) (lf 141302814310504) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 7748542328248197529636) (lf 286725)) (node (lf 57727112241189) (lf 981896882039767116) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463588810756) (lf 9372062977818008420398) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 134151224066156) (lf 8523604055) (lf 8523604055))) (node (node (lf 42332338626571) (lf 3359023) (lf 1098986069003436100) (lf 42332338626571)) (node (lf 12819226791) (lf 8043744265628499492880) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162635) (lf 9372026971011221946454) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621357445551554600) (lf 7748542312855034740744) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252850316) (lf 3162467) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577405111) (lf 8043600157037493141532) (lf 16577405111) (lf 16577405111)) (node (lf 185823505596499) (lf 738668406630522894) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023667) (lf 9076707888363561631756) (lf 2023667) (lf 2023667))) (node (node (lf 14832345229) (lf 112163272884259) (lf 14832345229) (lf 14832345229)) (node (lf 16980091067) (lf 7896125284738862252062) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1098968479837356068) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 1125977980356362254) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 1107975676206350372) (lf 11074084997)) (node (lf 101716168335497) (lf 1135039055815114787) (lf 101716168335497) (lf 101716168335497)) (node (lf 21878128712) (lf 9298122883533751631926) (lf 21878128712) (lf 21878128712)) (node (lf 778321) (lf 8559919828922833928200) (lf 778321) (lf 778321))) (node (node (lf 774704907479523460) (lf 3375425) (lf 1107996566927278154) (lf 774704907479523460)) (node (lf 7583703081) (lf 9297870665461944008728) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 639585916092006408) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 1125974681821478920) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3691241497) (lf 3285391) (lf 3691241497) (lf 3691241497)) (node (lf 8120639529) (lf 8043735265026314502172) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 1044923633766301710) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104933028021) (lf 7231817309306648477710) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270367) (lf 981868287690563608) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 9371927861033094037534) (lf 8523341871) (lf 8523341871)) (node (lf 104575551798932480008470554) (lf 91270270517286) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052860663513306) (lf 8560036932408750424090) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 40133852274697) (lf 3326231) (lf 9076707902657212792870) (lf 40133852274697)) (node (lf 12550791341) (lf 7600770206279531741200) (lf 12550791341) (lf 12550791341)) (node (lf 128106595131529) (lf 8855419042361449857082) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105561) (lf 6051225685288554807304) (lf 2105561) (lf 2105561))) (node (node (lf 43433863667727) (lf 3260743) (lf 1126027458379612264) (lf 43433863667727)) (node (lf 12483739828) (lf 9372026936926361485336) (lf 12483739828) (lf 12483739828)) (node (lf 14027448463) (lf 88519813726216) (lf 14027448463) (lf 14027448463)) (node (lf 13429788193594314407980) (lf 7748326142271943819276) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 17044376608779) (lf 3252619) (lf 17044376608779) (lf 17044376608779)) (node (lf 1414164371881811994) (lf 7895981169550786134046) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973401683) (lf 747686059164614682) (lf 5973401683) (lf 5973401683)) (node (lf 69826975031351) (lf 7231871352502177021966) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 927848736225869854) (lf 99517413531813) (lf 99517413531813)) (node (lf 516129) (lf 9371846801737359360040) (lf 516129) (lf 516129)) (node (lf 9224371956933029675210) (lf 1157559257807093828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 9076707896060143026202) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110512261243017) (lf 3178789) (lf 9224480013630762303526) (lf 110512261243017)) (node (lf 12684992653) (lf 7527091316375616405520) (lf 12684992653) (lf 12684992653)) (node (lf 58829979639883) (lf 9371927886321861476428) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241445) (lf 9076536749378697986056) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3227987) (lf 1187857) (lf 1187857)) (node (lf 1548469) (lf 9150296715071022415900) (lf 1548469) (lf 1548469)) (node (lf 7583965201) (lf 882794047046451212) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 7748380185467472363532) (lf 1974385) (lf 1974385))) (node (node (lf 102265185861787) (lf 3309947) (lf 102265185861787) (lf 102265185861787)) (node (lf 2056379) (lf 9297978755151535980574) (lf 2056379) (lf 2056379)) (node (lf 135254830145746) (lf 1125984577425514522) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372058511608756486326) (lf 8560199055398266290190) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1324087980348203042) (lf 1135001672419213347) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1515681) (lf 7527172396562072010796) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1044950573076250706) (lf 8389369885) (lf 8389369885)) (node (lf 17114816703) (lf 9224480007033692536858) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9076707901557701165092) (lf 1597573)) (node (lf 57727112224777) (lf 1144026463994478627) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 9372026952319524274228) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523603999) (lf 137449758998636) (lf 8523603999) (lf 8523603999))) (node (node (lf 42333143965709) (lf 3506479) (lf 9224471022924181962820) (lf 42333143965709)) (node (lf 1564847) (lf 6862891440528599253016) (lf 1564847) (lf 1564847)) (node (lf 59929625469003) (lf 9372026973210245202010) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803301) (lf 9076707886164538376200) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295474329) (lf 3309923) (lf 14295474329) (lf 14295474329)) (node (lf 16577388711) (lf 7822257242551085383708) (lf 16577388711) (lf 16577388711)) (node (lf 1089988771796639938) (lf 747675606019481614) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157))) (node (node (lf 4228112411) (lf 711647908310794256) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 8855364983772758523934) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 1125990077601628196) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727731871803) (lf 6125057707475405668378) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 9224480012531250675748) (lf 13221601413)) (node (lf 128104984289445) (lf 1144052856904466556) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416069) (lf 9372062982216054931510) (lf 5436416069) (lf 5436416069)) (node (lf 663585) (lf 9224002615577585745928) (lf 663585) (lf 663585))) (node (node (lf 918828892453707908) (lf 3506497) (lf 9224480033421971603530) (lf 918828892453707908)) (node (lf 11879702673) (lf 7379517368183718068248) (lf 11879702673) (lf 11879702673)) (node (lf 936861435992506508) (lf 738678858701897736) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742795) (lf 6124958620587021942796) (lf 7315742795) (lf 7315742795))) (node (node (lf 152835740385304) (lf 3457393) (lf 152835740385304) (lf 152835740385304)) (node (lf 12416639129) (lf 9298140883638609985564) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 78073983500302) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461493) (lf 693632415188598798) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319071) (lf 878304192388087836) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 9298275992726942973982) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 1157560355305472038) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052310303523002) (lf 9224119719063502241818) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 9740205152083120300036) (lf 3473689) (lf 9002956955159259398182) (lf 9740205152083120300036)) (node (lf 1523884) (lf 9297870661063897497616) (lf 1523884) (lf 1523884)) (node (lf 972891882211803272) (lf 9372026955618059157562) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9445732885817342951584) (lf 7748326140072920563720) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 87420906365063) (lf 3457353) (lf 1108019656671527020) (lf 87420906365063)) (node (lf 16241868982) (lf 6346391615862070296604) (lf 16241868982) (lf 16241868982)) (node (lf 14966972559) (lf 1157560353292206088) (lf 14966972559) (lf 14966972559)) (node (lf 17114734799) (lf 9076491715581447454732) (lf 17114734799) (lf 17114734799))) (node (node (lf 50029725442059) (lf 3375481) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107355) (lf 7600842271570151194654) (lf 12685107355) (lf 12685107355)) (node (lf 7986667603) (lf 909815645750247450) (lf 7986667603) (lf 7986667603)) (node (lf 1684415537855774774) (lf 747675610717143054) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 125906229469349) (lf 1080971123556745246) (lf 125906229469349) (lf 125906229469349)) (node (lf 466993) (lf 8043744278822639026216) (lf 466993) (lf 466993)) (node (lf 9224362949183415074970) (lf 1126007669787672644) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 9002956948562189631514) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7379454317793297612932) (lf 3309861) (lf 9002920942854914785348) (lf 7379454317793297612932)) (node (lf 1433647) (lf 7379535378184181071888) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063703115) (lf 8043744299713359953998) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1099005867796758692) (lf 7748380183268449107976) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 44533509398537) (lf 3391829) (lf 44533509398537) (lf 44533509398537)) (node (lf 2007221) (lf 7379454319987958022172) (lf 2007221) (lf 2007221)) (node (lf 14027448465) (lf 945844441829752844) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 9076545758776975998988) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 119859250970779) (lf 3473789) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124077) (lf 7600896314765679738910) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 747687700647411745) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393785) (lf 9224281842053018107918) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 127004935774343) (lf 918833285130780707) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 141301337915474) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 8560036937906308562980) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 9002956954059747770404) (lf 872488965)) (node (lf 89464347826477860678582280) (lf 981902372551442467) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 9371846809433940754486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 1157562559697469558) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 9002956974950468698186) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8043483061248158040088) (lf 1450033) (lf 1450033)) (node (lf 59929625468997) (lf 88520216551438) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108474212521) (lf 9002956938666584981512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295474309) (lf 3309929) (lf 14295474309) (lf 14295474309)) (node (lf 3825655861) (lf 9297996768450533867548) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 882794047180668942) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 9224416948942327840780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6375596047) (lf 837748699420712976) (lf 6375596047) (lf 6375596047)) (node (lf 4228341815) (lf 8043735266125826129950) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 909818389160312865) (lf 67626206978075) (lf 67626206978075)) (node (lf 13946306041455445884986) (lf 8560027925209495666714) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 882796793678037030) (lf 9597689991)) (node (lf 128104984289417) (lf 6862891436130552741904) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047094345) (lf 9298077849736501100602) (lf 7047094345) (lf 7047094345)) (node (lf 1827025) (lf 7231763262812585050120) (lf 1827025) (lf 1827025))) (node (node (lf 25839664226315) (lf 3195205) (lf 9224416987425234813010) (lf 25839664226315)) (node (lf 16174686381) (lf 8043618169236979400728) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 1157532865501102088) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 8559928838321111941132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 152837888065566) (lf 3178869) (lf 152837888065566) (lf 152837888065566)) (node (lf 16711622837) (lf 7379454321087469649950) (lf 16711622837) (lf 16711622837)) (node (lf 14295916741) (lf 1107974028549603342) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040563618382004) (lf 6125057700878335901710) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 303139) (lf 1080949679992365084) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 909834887673495620) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732084797) (lf 882790196608270362) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110510650499207) (lf 3244315) (lf 9003056034351061729318) (lf 110510650499207)) (node (lf 59927477723173) (lf 9297915697060171284496) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 9150548940839411433544) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990885) (lf 9076491713382424199176) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911367) (lf 3244363) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136868) (lf 6862900449926877265948) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465225) (lf 725164211797442572) (lf 5436465225) (lf 5436465225)) (node (lf 17114652847) (lf 7453223273088327909388) (lf 17114652847) (lf 17114652847))) (node (node (lf 50031738707979) (lf 3473785) (lf 50031738707979) (lf 50031738707979)) (node (lf 138001394393243) (lf 9297942726354516951070) (lf 138001394393243) (lf 138001394393243)) (node (lf 974935) (lf 1157540563290570778) (lf 974935) (lf 974935)) (node (lf 140204310421719) (lf 7453367389375915655182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026915284316102788) (lf 918826688060915747) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564849) (lf 9298140890235679752232) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 111061479817290) (lf 6241869901) (lf 6241869901)) (node (lf 69827243728959) (lf 9003056027753991962650) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 1812045835) (lf 3260711) (lf 945863681135755332) (lf 1812045835)) (node (lf 1360121175547961358) (lf 9150485859658302554128) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12175328519692063694858) (lf 9372081009808703979598) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023655) (lf 9224119709167897591816) (lf 2023655) (lf 2023655))) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058213) (lf 6862972507520915324956) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 141296640294924) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 8560172032700990390284) (lf 16174948529) (lf 16174948529))) (node (node (lf 10478164998020239958042) (lf 3383707) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094074909) (lf 8855274911780210950174) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 882795697723179044) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 9076743918260092289038) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1035927981531660455) (lf 981884780365135907) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728707) (lf 8043618181331607306286) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 1157560358258262098) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9224119724561060380708) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 4630618117) (lf 3383707) (lf 9003056033251550101540) (lf 4630618117)) (node (lf 92919941079177) (lf 1117012562409111587) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 6124949611188743929864) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3359035) (lf 9003056054142271029322) (lf 112710479126669)) (node (lf 3288703017) (lf 7600770210677578252312) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 141303619682337) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 9076842994153359736840) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 116558702772356) (lf 3244397) (lf 116558702772356) (lf 116558702772356)) (node (lf 3825639465) (lf 8043699236229295472668) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 909805198712061966) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955171892) (lf 9224470992137856385036) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 999903581619609754) (lf 981863889644052496) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228309039) (lf 9371909846634584522782) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 945847192018108454) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067032763) (lf 9224110711864247484442) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1122313) (lf 3211543) (lf 7748542329347709157414) (lf 1122313)) (node (lf 8560081976655523119240) (lf 6346391609265000529936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 8043735281518988918842) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810641) (lf 639585921125171208) (lf 1810641) (lf 1810641))) (node (node (lf 43433863553039) (lf 3342661) (lf 9224471030620763357266) (lf 43433863553039)) (node (lf 12550856885) (lf 9298077831044803428376) (lf 12550856885) (lf 12550856885)) (node (lf 6375989263) (lf 1157536164036034568) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930605) (lf 6051225687487578062860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12416393353) (lf 3309941) (lf 12416393353) (lf 12416393353)) (node (lf 9150418326558640242840) (lf 9150341752166807830558) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832804037) (lf 738675003700289562) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 738668411462385678) (lf 2023543) (lf 2023543))) (node (node (lf 10773132750418941878306) (lf 878297595452440606) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9371806279240076607646) (lf 9371765736944066543656) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 1157552660737228868) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 7748542322750639390746) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 92918464454789) (lf 3375389) (lf 1107976775717978150) (lf 92918464454789)) (node (lf 11879686309) (lf 7895990169053459496976) (lf 11879686309) (lf 11879686309)) (node (lf 43435877294091) (lf 9372081006510169096264) (lf 43435877294091) (lf 43435877294091)) (node (lf 1990851) (lf 7453223270889304653832) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764486) (lf 3391821) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416622757) (lf 7822131141761518780444) (lf 12416622757) (lf 12416622757)) (node (lf 7583965261) (lf 747674506507853836) (lf 7583965261) (lf 7583965261)) (node (lf 139654084739246) (lf 9076536751577721241612) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 10404369013426501148682) (lf 3187075) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325083) (lf 7379517371482252951582) (lf 12819325083) (lf 12819325083)) (node (lf 122060287959250) (lf 1098966830100152346) (lf 122060287959250) (lf 122060287959250)) (node (lf 135805189939383) (lf 9002893891570336563214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 954857684640038947) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 7896026213243641315372) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 1157560357721391178) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577273406) (lf 1107970178648211482) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 5033385995) (lf 3457321) (lf 1044942872938086468) (lf 5033385995)) (node (lf 11879702671) (lf 9298077826646756917264) (lf 11879702671) (lf 11879702671)) (node (lf 119860459299010) (lf 9150566962934502342742) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528037642313) (lf 882780301003620360) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697043081) (lf 3473761) (lf 114908697043081) (lf 114908697043081)) (node (lf 7986470967) (lf 8043591149838238384156) (lf 7986470967) (lf 7986470967)) (node (lf 50033618231379) (lf 1157560353560641548) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 7748542315054057996300) (lf 16443662547) (lf 16443662547))) (node (node (lf 12684861595) (lf 3506559) (lf 12684861595) (lf 12684861595)) (node (lf 8389107741) (lf 8043681222930297585694) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 945846092506480676) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 9076842997451894620174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1384489) (lf 981891933633462330) (lf 1384489) (lf 1384489)) (node (lf 46734143692805) (lf 9371864819434403758126) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087631) (lf 1157559260223012968) (lf 6376087631) (lf 6376087631)) (node (lf 3187075) (lf 882795694166409252) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286731) (lf 3260675) (lf 8560199067492894195748) (lf 286731)) (node (lf 57727112241161) (lf 1080976068271767587) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459212463857246212) (lf 9371765743541136310324) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 141303619682412) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217674763) (lf 3408175) (lf 1107993268392394820) (lf 42334217674763)) (node (lf 11745419407) (lf 9372026932528314974224) (lf 11745419407) (lf 11745419407)) (node (lf 51132458688581) (lf 9298276023513268551766) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621361843598065704) (lf 8560199052099731406856) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674638256168252850312) (lf 3195235) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 9371765730346996776988) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953392339) (lf 738678859104550926) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 9224281840953506480140) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117414157133615939724) (lf 119859854393379) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 8043699237328807100446) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157559255659610148) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979499) (lf 9076897040647423164430) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 13221568645) (lf 3178765) (lf 1125990074984267812) (lf 13221568645)) (node (lf 128105521160359) (lf 1144046255204073507) (lf 128105521160359) (lf 128105521160359)) (node (lf 21878194248) (lf 9371909859828724056118) (lf 21878194248) (lf 21878194248)) (node (lf 761945) (lf 630578721870413832) (lf 761945) (lf 761945))) (node (node (lf 918820095555379332) (lf 3408193) (lf 1126010965705195594) (lf 918820095555379332)) (node (lf 7583703057) (lf 7379454317788934766616) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 725157614459142152) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 9224479997138087886856) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5838725145) (lf 3375473) (lf 5838725145) (lf 5838725145)) (node (lf 8120639513) (lf 8043744272225569259548) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 1157552657113350158) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641205941) (lf 7453178238191565750286) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 270365) (lf 878288799225069596) (lf 270365) (lf 270365)) (node (lf 8523341855) (lf 9150666011339979096094) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 141298385125414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1144052860663513274) (lf 747682207786909722) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 40134926016521) (lf 3375385) (lf 9224281855247157641254) (lf 40134926016521)) (node (lf 12483674284) (lf 7895918111459421437968) (lf 12483674284) (lf 12483674284)) (node (lf 128107132035209) (lf 9150566947541339553850) (lf 128107132035209) (lf 128107132035209)) (node (lf 1777825) (lf 6125012661583527231496) (lf 1777825) (lf 1777825))) (node (node (lf 9961448981879765196810) (lf 3293511) (lf 9076897090125446414440) (lf 9961448981879765196810)) (node (lf 133053390700724) (lf 9372062965723380514840) (lf 133053390700724) (lf 133053390700724)) (node (lf 14966972619) (lf 141296371859464) (lf 14966972619) (lf 14966972619)) (node (lf 13429734148749316948012) (lf 8559982881516640485388) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 32437673631771) (lf 3277175) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414197357364871227) (lf 8043555122140730982430) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 7986683991) (lf 1157516374034399258) (lf 7986683991) (lf 7986683991)) (node (lf 1684415537923154006) (lf 7453232281387094294542) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 95119098552453) (lf 963857187447529502) (lf 95119098552453) (lf 95119098552453)) (node (lf 1056831) (lf 9371864816135868874792) (lf 1056831) (lf 1056831)) (node (lf 8191345281055680184474) (lf 1107993268392067105) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 9224281848650087874586) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 6198790635083801870468) (lf 3195173) (lf 7748542345840383574084) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 7896026197850478526480) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081278475) (lf 9372026965513663807564) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443547845) (lf 9224110701968642834440) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3277139) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 9297870667660967264284) (lf 16443220149) (lf 16443220149)) (node (lf 14027448525) (lf 1157532865769537548) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132188991568) (lf 8560036924712169029644) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 119857371906203) (lf 3391869) (lf 119857371906203) (lf 119857371906203)) (node (lf 16845856923) (lf 9371765731446508404766) (lf 16845856923) (lf 16845856923)) (node (lf 5973401685) (lf 1125988427864424474) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 909805197302775822) (lf 2039929) (lf 2039929))) (node (node (lf 100617059377319) (lf 918829986595848227) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105529) (lf 8043699245025388494892) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1044950570928767058) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 9224281854147646013476) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 1144026468625399884) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117111478853765) (lf 8043618185729653817398) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070935) (lf 141304022384748) (lf 14967070935) (lf 14967070935))) (node (node (lf 42334217707533) (lf 3522863) (lf 9224480030123436720196) (lf 42334217707533)) (node (lf 1433743) (lf 7379400274593406222360) (lf 1433743) (lf 1433743)) (node (lf 59928551710733) (lf 9372063014101892137072) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388489) (lf 9224281838754483224584) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295441541) (lf 3342691) (lf 14295441541) (lf 14295441541)) (node (lf 135802505322663) (lf 8043618171436002656284) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089990970819895490) (lf 747686058359308302) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 68727597867093) (lf 9076743917160580661260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6375596059) (lf 878288798419763216) (lf 6375596059) (lf 6375596059)) (node (lf 16980091053) (lf 9150512888952648220702) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1157562554194542628) (lf 1794139) (lf 1794139)) (node (lf 69827243630683) (lf 7231862351899992031258) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 1351813) (lf 3244303) (lf 7453367402570055188518) (lf 1351813)) (node (lf 101716168319113) (lf 7526956208386795044880) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286981) (lf 9372080996614564446262) (lf 5973286981) (lf 5973286981)) (node (lf 106390194915959185433296928) (lf 5682236760618164142088) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980976582788) (lf 3522881) (lf 1044950569519480914) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 9371765728147973521432) (lf 16174686383) (lf 16174686383)) (node (lf 990906280989769868) (lf 747686057956655112) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8255266891) (lf 7231763265011608305676) (lf 8255266891) (lf 8255266891))) (node (node (lf 152837887868952) (lf 3482023) (lf 152837887868952) (lf 152837887868952)) (node (lf 16711622839) (lf 9371927859933582409756) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 141296774512654) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 9002704740385986658318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1319069) (lf 918820090991108124) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 1125991177113255974) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 7453367395972985421850) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083657170948) (lf 3490073) (lf 9076743931454231822374) (lf 9740205152083657170948)) (node (lf 1523886) (lf 7379454313390888255504) (lf 1523886) (lf 1523886)) (node (lf 1044949476249731208) (lf 9371864833728054919240) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 876579) (lf 8559982879317617229832) (lf 876579) (lf 876579))) (node (node (lf 96216999387271) (lf 3539273) (lf 1126034055449444460) (lf 96216999387271)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 999913480378728590) (lf 1125988426656464904) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114734767) (lf 9224065668171392303116) (lf 17114734767) (lf 17114734767))) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845873339) (lf 7895990176750040891422) (lf 16845873339) (lf 16845873339)) (node (lf 712787) (lf 909811795781828634) (lf 712787) (lf 712787)) (node (lf 140204444672215) (lf 9002758783581515202574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 1116979577059827742) (lf 125906229502117) (lf 125906229502117)) (node (lf 401441) (lf 8855401018067335692328) (lf 401441) (lf 401441)) (node (lf 9224371956382669815962) (lf 945866983227408458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 9076743924857162055706) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 7379454317793767399558) (lf 3326245) (lf 9076707919149887209540) (lf 7379454317793767399558)) (node (lf 11142112670088899641358) (lf 7527109330774125920272) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12175256455500821782538) (lf 9298122896727891165262) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1908967) (lf 8560036922513145774088) (lf 1908967) (lf 1908967))) (node (node (lf 82209907429036952849072140) (lf 3424597) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 8043537106642709839900) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 1157540562351046668) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279994892218925104) (lf 9224119711366920847372) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 7822257243650597011486) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 747687708901818404) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077785) (lf 8560235084195285319694) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100617059360903) (lf 981883680853491747) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445588753034933305504) (lf 9372080991117006307372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1098993768604794962) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 747687705345048612) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 9076743930354720194596) (lf 2483101701)) (node (lf 89464347826477860678565896) (lf 1135024762163740707) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7822338331541218279556) (lf 7896125297933001785398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 5239505895649074839560) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017453136196747268) (lf 3506485) (lf 9076743951245441122378) (lf 81000834017453136196747268)) (node (lf 3288719401) (lf 6198817661073102192664) (lf 3288719401) (lf 3288719401)) (node (lf 51132458639373) (lf 88521021857818) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803273) (lf 9076743914961557405704) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295670941) (lf 3342697) (lf 14295670941) (lf 14295670941)) (node (lf 3825655849) (lf 9371783744745506291740) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610195) (lf 1157532865903755278) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407239156768852) (lf 1098955282677858316) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 6375858207) (lf 900799095143424016) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 8043744273325080887326) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 909818394999078950) (lf 52232909905995) (lf 52232909905995)) (node (lf 13946297033705294348346) (lf 738675008532152346) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 9002893904764476096550) (lf 11208302727)) (node (lf 128105521160329) (lf 7379400270195359711248) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047159881) (lf 9371864826031473524794) (lf 7047159881) (lf 7047159881)) (node (lf 2105567) (lf 7453124191697502322696) (lf 2105567) (lf 2105567))) (node (node (lf 43431850270731) (lf 3227973) (lf 1108000964973789266) (lf 43431850270731)) (node (lf 11879653521) (lf 7896107267041817853976) (lf 11879653521) (lf 11879653521)) (node (lf 5436465167) (lf 909801896485855240) (lf 5436465167) (lf 5436465167)) (node (lf 68726792478765) (lf 639588120148426764) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 3195253) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 7895963155152276619294) (lf 12416524441) (lf 12416524441)) (node (lf 16443416787) (lf 1157560353694859278) (lf 16443416787) (lf 16443416787)) (node (lf 9150688575524852891828) (lf 7231862345302922264590) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 319523) (lf 1116978477548199964) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 7896026211044618059816) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 909834885526011972) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732019293) (lf 9002893898167406329882) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 92919001325703) (lf 3277083) (lf 9076843010646034153510) (lf 92919001325703)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9371909869724328706120) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 9224065665972369047560) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955783) (lf 3260747) (lf 113810124955783) (lf 113810124955783)) (node (lf 1387172460931514421) (lf 7379409283991684235292) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7583965263) (lf 1157509776025010188) (lf 7583965263) (lf 7583965263)) (node (lf 15503843503) (lf 7748371178268217606156) (lf 15503843503) (lf 15503843503))) (node (node (lf 10404224882845128286218) (lf 3506553) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564859) (lf 6862999530218191224862) (lf 1564859) (lf 1564859)) (node (lf 135804250415315) (lf 1044923634571608090) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421687) (lf 7748515294555805351950) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682362613892) (lf 981877083783626787) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1564833) (lf 9372026945722454507560) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 141300801044554) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893577470046) (lf 9076843004048964386842) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 5033271307) (lf 3309863) (lf 9002956971651933814852) (lf 5033271307)) (node (lf 11142112670088899641358) (lf 7600977371862391160848) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120410416455883) (lf 8043744303011894837332) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892519) (lf 7453367386077380771848) (lf 1892519) (lf 1892519))) (node (node (lf 114908697059469) (lf 3375457) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154597) (lf 7379481341585722294300) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 1098966829160628236) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 882782500026875916) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 85837127663781805736280076) (lf 3408255) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 9150422816960100646942) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 909817295487451172) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 9224317870850037137422) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035923583082487942) (lf 1144021519950659638) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1613893) (lf 9297996778346138517550) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1126015366369067090) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 7453367401470543560740) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 4630814725) (lf 3178761) (lf 9076843009546522525732) (lf 4630814725)) (node (lf 128104447402149) (lf 1135026961187029027) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839118409) (lf 8043744286519220420662) (lf 5839118409) (lf 5839118409)) (node (lf 14966972575) (lf 7231754255613330292744) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552868493) (lf 3391803) (lf 9076843030437243453514) (lf 112711552868493)) (node (lf 3288702993) (lf 7895918115857467949080) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 137449759055994) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 9224416946743304585224) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 116560313417880) (lf 3260781) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825639449) (lf 9298077833243826683932) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 1157536164438687758) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 9224479999337111142412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843104910) (lf 1080943082922598416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 8855419026968287068190) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 945847189870624806) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578857147) (lf 7231871359099246788634) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 13745036271621) (lf 3227927) (lf 8560199068592405823526) (lf 13745036271621)) (node (lf 8560118005452542083208) (lf 6862900443329807499280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455598217) (lf 8043744288718243676218) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 9002650693891923230728) (lf 2105565) (lf 2105565))) (node (node (lf 25840603750411) (lf 3162439) (lf 9224480037820018114642) (lf 25840603750411)) (node (lf 16308953269) (lf 9371864807339775852568) (lf 16308953269) (lf 16308953269)) (node (lf 12322848423588720623630) (lf 945844441561317384) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 62129722466349) (lf 6125012663782550487052) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14563877001) (lf 3342709) (lf 14563877001) (lf 14563877001)) (node (lf 1531963) (lf 9297915704756752678942) (lf 1531963) (lf 1531963)) (node (lf 16443416773) (lf 738678859909857306) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511255) (lf 9002749776382260445198) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10773096719422698307588) (lf 819741997224189982) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516157) (lf 8043618178033072422952) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 107762944933956) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 8560199061995336056858) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 110512261111941) (lf 3391773) (lf 1125991174495895590) (lf 110512261111941)) (node (lf 11879686285) (lf 8043564121643404345360) (lf 11879686285) (lf 11879686285)) (node (lf 58829979623499) (lf 9371900864724097204300) (lf 58829979623499) (lf 58829979623499)) (node (lf 133056343867586) (lf 7748371176069194350600) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 927837190414786694) (lf 3457359) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1515701) (lf 7895918118056491204636) (lf 1515701) (lf 1515701)) (node (lf 5436448785) (lf 747686058225090572) (lf 5436448785) (lf 5436448785)) (node (lf 131956832059566) (lf 9224110704167666089996) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845889723) (lf 7896026205547059920926) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101266) (lf 1157559254988521498) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957968363734) (lf 9076680867865308987406) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10846928735012546469922) (lf 981879282806915107) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1548449) (lf 9371765739143089799212) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 1126010968322555978) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893308837950) (lf 1125984577426128922) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1155085) (lf 3506473) (lf 9003056050843736145988) (lf 1155085)) (node (lf 1450159) (lf 9371864802941729341456) (lf 1450159) (lf 1450159)) (node (lf 119860593516738) (lf 9298140915524447191126) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528037642281) (lf 9002893888271801679880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114910844559501) (lf 3490145) (lf 114910844559501) (lf 114910844559501)) (node (lf 7986405415) (lf 6863008536317934354460) (lf 7986405415) (lf 7986405415)) (node (lf 1522266157846528083) (lf 1125988426924900364) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007283) (lf 8560199054298754662412) (lf 2007283) (lf 2007283))) (node (node (lf 14832345243) (lf 3539327) (lf 14832345243) (lf 14832345243)) (node (lf 12685107381) (lf 8855337962174994251806) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1157552658589745188) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 9224416950041839468558) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26940786663461) (lf 954873085252239432) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412128261) (lf 8043708253324154880046) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 1157560359734657128) (lf 8523604059) (lf 8523604059)) (node (lf 3195139) (lf 9002893903664964468772) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 141839281766404) (lf 3285391) (lf 909817291930681380) (lf 141839281766404)) (node (lf 26940786647049) (lf 1117004865827602467) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 8043618184630142189620) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 135250735710316) (lf 8523604047) (lf 8523604047))) (node (node (lf 15944059559941) (lf 3440943) (lf 1126007667170312260) (lf 15944059559941)) (node (lf 1433767) (lf 9372080975723843518480) (lf 1433767) (lf 1433767)) (node (lf 59928551710789) (lf 9372062999808240975958) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 909801898767892488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252833928) (lf 3228003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 7379535384781250838556) (lf 12819292327) (lf 12819292327)) (node (lf 8929206034056162730178) (lf 738668412871671822) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056435) (lf 8560235083095773691916) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 684626310546522128) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 9371864810638310735902) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1107975679092113444) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 9224470993237368012814) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1155205) (lf 3244301) (lf 9076897052742051069988) (lf 1155205)) (node (lf 128104447402121) (lf 1144046259834699888) (lf 128104447402121) (lf 128104447402121)) (node (lf 21878194254) (lf 9150666024534118629430) (lf 21878194254) (lf 21878194254)) (node (lf 761937) (lf 9002641686692668473352) (lf 761937) (lf 761937))) (node (node (lf 918828891648401540) (lf 3440961) (lf 9076897073632771997770) (lf 918828891648401540)) (node (lf 11879702701) (lf 7527028270378879615000) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 1157503178686709768) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052578913616040) (lf 5682236762817187397644) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5838921753) (lf 3408241) (lf 5838921753) (lf 5838921753)) (node (lf 12416639157) (lf 8855419025868775440412) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 78072573599758) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 7748326143371455447054) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270361) (lf 774704900767768604) (lf 270361) (lf 270361)) (node (lf 12819325111) (lf 9298239963929923944478) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 1157559255793827878) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663316666) (lf 9002758790178584969242) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 8560235097389424853030) (lf 40134926082057)) (node (lf 12483674284) (lf 8043492064049366286352) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906121) (lf 9298140900131284402234) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105553) (lf 7231817306008113594376) (lf 2105553) (lf 2105553))) (node (node (lf 9961593097067841052682) (lf 3342663) (lf 9224471042715391262824) (lf 9961593097067841052682)) (node (lf 16241836212) (lf 9372080980121890029592) (lf 16241836212) (lf 16241836212)) (node (lf 122609439694991) (lf 1157559253780561928) (lf 122609439694991) (lf 122609439694991)) (node (lf 13429788191944845393964) (lf 693631315676971020) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 50029859676187) (lf 3309943) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091610) (lf 6862972508620426952734) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 729175) (lf 882794047985975322) (lf 729175) (lf 729175)) (node (lf 1684415537923153974) (lf 7748380186566983991310) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 125905692598437) (lf 981871586225446942) (lf 125905692598437) (lf 125905692598437)) (node (lf 499769) (lf 7896134297435675148328) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 1107993269130674244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 8560235090792355086362) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7379382255801213173892) (lf 3227941) (lf 8560199085085080240196) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 9150404794865009737744) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829174300683) (lf 9372062994310682837068) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443547813) (lf 7231871349203642138632) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 3293523) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482917) (lf 9371657643955939688476) (lf 1482917) (lf 1482917)) (node (lf 14027448521) (lf 909815644810723340) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132188991536) (lf 747674511205515276) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 981886983952629915) (lf 3416479) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 7379535385880762466334) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 1125984577896005658) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 9002920913168100835342) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96218610196615) (lf 981880382318559267) (lf 96218610196615) (lf 96218610196615)) (node (lf 1450145) (lf 9298077842039919706156) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1157552661676752978) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 7453232293481722200100) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 13020217476) (lf 3350935) (lf 8560235096289913225252) (lf 13020217476)) (node (lf 89464347826477860678582308) (lf 981897974504865827) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377247941) (lf 8855337975369133785142) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 1157560360539963508) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217805837) (lf 3375413) (lf 8560235117180634153034) (lf 42334217805837)) (node (lf 12819226791) (lf 7526974227183351070744) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 9372081028500401651824) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 8560235080896750436360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295670937) (lf 3178857) (lf 14295670937) (lf 14295670937)) (node (lf 1107989974287311014) (lf 8855274910680699322396) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1089990970954113218) (lf 747675612126429198) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 9224317869750525509644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915343) (lf 774698303698001936) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091037) (lf 9298086841542593069086) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278171) (lf 882796797234806822) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243499579) (lf 7453223280784909303834) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1613957) (lf 3293455) (lf 7748515307749944885286) (lf 1613957)) (node (lf 128105521160357) (lf 7895891089861657165840) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028805) (lf 8043681238323460374586) (lf 7047028805) (lf 7047028805)) (node (lf 1827037) (lf 6051171642093026263048) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3547567) (lf 9003056058540317540434) (lf 1171471)) (node (lf 11879686313) (lf 7379535382582227583000) (lf 11879686313) (lf 11879686313)) (node (lf 990904631520952460) (lf 1157516372826439688) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930667) (lf 7453124193896525578252) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 152837888065560) (lf 3506545) (lf 152837888065560) (lf 152837888065560)) (node (lf 12416622761) (lf 9372026939125384740892) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 1098966829294845966) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618513108) (lf 9076491716680959082510) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319065) (lf 981870486713819164) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 7379472340983537303592) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 1157562554328760358) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084845) (lf 7748515301152875118618) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 84122371432583) (lf 3522841) (lf 9224317884044176670758) (lf 84122371432583)) (node (lf 1417261) (lf 7895963147455695224848) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 8043744296414825070664) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 23757406242) (lf 693629116653715464) (lf 23757406242) (lf 23757406242))) (node (node (lf 113809185431687) (lf 3162443) (lf 1126035154961088620) (lf 113809185431687)) (node (lf 64325524299813) (lf 6641539521041959993372) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 725157614727577612) (lf 1712209) (lf 1712209)) (node (lf 16174932143) (lf 6125057699778824273932) (lf 16174932143) (lf 16174932143))) (node (node (lf 50029859659787) (lf 3424633) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107355) (lf 8043564129339985739806) (lf 12685107355) (lf 12685107355)) (node (lf 7986667603) (lf 1157536165243994138) (lf 7986667603) (lf 7986667603)) (node (lf 140204444672183) (lf 9076545759876487626766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 810742502202318980) (lf 1135014319085289502) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 96718788214909369626001440) (lf 9150548923247225389096) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 1157540566511796298) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 9224317877447106904090) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 7379454317793767399556) (lf 3162407) (lf 9224281871739832057924) (lf 7379454317793767399556)) (node (lf 1360121175547961382) (lf 8043618164838932889616) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12175328513094859710474) (lf 9371909873022863589454) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16577798375) (lf 747672312182259720) (lf 16577798375) (lf 16577798375))) (node (node (lf 82209907429036952849072136) (lf 3359067) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702591025317) (lf 7379472334386467536924) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 1044923633632083980) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 7453367388276404027404) (lf 16175145169) (lf 16175145169))) (node (node (lf 33537051025421) (lf 3539325) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 7896044219945569435678) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 747687706754334756) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 945833994321805326) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 127005875364007) (lf 1135006070465789987) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 1157559258746617938) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 9002758795676143108132) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 9224317882944665042980) (lf 4630585349)) (node (lf 97318121824421) (lf 1144031961552699427) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 9371864823832450269238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 5682227753418909384712) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743109) (lf 3424567) (lf 9224317903835385970762) (lf 95117487743109)) (node (lf 3288719377) (lf 6862900447727854010392) (lf 3288719377) (lf 3288719377)) (node (lf 59928551661581) (lf 141302814277665) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 9224317867551502254088) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295670917) (lf 3178861) (lf 14295670917) (lf 14295670917)) (node (lf 3825655833) (lf 7527172387765978988572) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 909805195020738574) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407239156768820) (lf 1107962482066817036) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 855771900802187406) (lf 918813493921341456) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228341791) (lf 9150548917749667250206) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 909818392851595302) (lf 52232909840411) (lf 52232909840411)) (node (lf 13946306040904549089338) (lf 9002749782979330211866) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 9076680881059448520742) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 7526974222785304559632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047028745) (lf 7896134307331279798330) (lf 7047028745) (lf 7047028745)) (node (lf 1826977) (lf 7748272096877392019464) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3260741) (lf 1126015363751706706) (lf 25840603766799)) (node (lf 16174686377) (lf 8043681219631762702360) (lf 16174686377) (lf 16174686377)) (node (lf 6375989323) (lf 909815644542287880) (lf 6375989323) (lf 6375989323)) (node (lf 59930564993069) (lf 9002650696090946486284) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3825410057) (lf 3228021) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 8043537107742221467678) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 1125988427059118094) (lf 14564368581) (lf 14564368581)) (node (lf 9298262528114529304756) (lf 7453223274187839537166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 1134992876326117404) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 8855256902879259574312) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 945863684692525124) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732019261) (lf 9076680874462378754074) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110511187370119) (lf 3293467) (lf 9224416963235979001894) (lf 110511187370119)) (node (lf 11068316686594672459788) (lf 8043555114444149587984) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081294923) (lf 9372026963314640552008) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 113811198828687) (lf 3293515) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387172460663054372) (lf 7526983236581629083676) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 5436465169) (lf 738678858970333196) (lf 5436465169) (lf 5436465169)) (node (lf 17114456239) (lf 8560027917512914272268) (lf 17114456239) (lf 17114456239))) (node (node (lf 10404368998033204142090) (lf 3539321) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325083) (lf 8043591150937750011934) (lf 12819325083) (lf 12819325083)) (node (lf 135804653068499) (lf 1157552657918656538) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805995245751) (lf 8560172033800502018062) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682631049348) (lf 810742494416699427) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105535) (lf 9372062974519473537064) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 1157559258209747018) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577470014) (lf 9224416956638909235226) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1812062219) (lf 3326247) (lf 9076743947946906239044) (lf 1812062219)) (node (lf 1360121175480778766) (lf 7896125277042280857616) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 981897982156300482) (lf 9372026969911710318676) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16577781927) (lf 7748515291257270468616) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015049) (lf 3408225) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 8043564128240474112028) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1157559254048997388) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577896691) (lf 9076680866765797359628) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020239958028) (lf 3441023) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094009373) (lf 9297996769550045495326) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 909817293339967524) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 1044913186124136462) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035927981128999046) (lf 963872580610506787) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 46734412161093) (lf 9371783754641110941742) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 1157562557281550418) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 7748515306650433257508) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 9463472261) (lf 3211529) (lf 9224416962136467374116) (lf 9463472261)) (node (lf 97318121824393) (lf 1135026965952036954) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167328840) (lf 8855401025763917086774) (lf 179226167328840) (lf 179226167328840)) (node (lf 17114587295) (lf 7453115184498247565320) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3506491) (lf 9224416983027188301898) (lf 112711552835717)) (node (lf 7583703085) (lf 8043492068447412797464) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 725156514947497992) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063144) (lf 1098953083654602760) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 116560313385092) (lf 3309933) (lf 116560313385092) (lf 116560313385092)) (node (lf 8120639541) (lf 9371864809538799108124) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 945844441963970574) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 6051225688587089690638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581619609742) (lf 1116971880478433296) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341879) (lf 9150566932148176764958) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 1157540564095877158) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 7453232287984164061210) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 22541666164741) (lf 3277079) (lf 909818391442309158) (lf 22541666164741)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 9298122885732774887482) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810593) (lf 9076437670186895654920) (lf 1810593) (lf 1810593))) (node (node (lf 43432789794827) (lf 3211591) (lf 1099005860212736104) (lf 43432789794827)) (node (lf 16308986037) (lf 7896134288639582126104) (lf 16308986037) (lf 16308986037)) (node (lf 14027448523) (lf 1157540562082611208) (lf 14027448523) (lf 14027448523)) (node (lf 68726792233005) (lf 7231817308207136849932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878685320454280) (lf 3162487) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67624059232283) (lf 6862963501421172195358) (lf 67624059232283) (lf 67624059232283)) (node (lf 9003002018649834406084) (lf 738675009941438490) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511223) (lf 9076536752677232869390) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10773132748219717271556) (lf 878304192522305566) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 516153) (lf 7600959370658021179432) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 141300398391364) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 909811794372542490) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 9076897053841562697766) (lf 92919001391241)) (node (lf 12684992677) (lf 7379508356586416799760) (lf 12684992677) (lf 12684992677)) (node (lf 50032947060747) (lf 9150548943038434689100) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645))) (node (node (lf 927837191354318991) (lf 3162451) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443187381) (lf 8043492070646436053020) (lf 16443187381) (lf 16443187381)) (node (lf 7583965257) (lf 747674512614801420) (lf 7583965257) (lf 7583965257)) (node (lf 139654084542638) (lf 7231871351402665394188) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 120409073885339) (lf 3244411) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001528610971) (lf 8043600158137004769310) (lf 138001528610971) (lf 138001528610971)) (node (lf 135254427492562) (lf 1107974029354909722) (lf 135254427492562) (lf 135254427492562)) (node (lf 9372063017957968363702) (lf 9224254820455253835790) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1324083581899038754) (lf 1080958476085461027) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105533) (lf 7527109346167288709164) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1157562556744679498) (lf 8389369933) (lf 8389369933)) (node (lf 17114816759) (lf 9076897047244492931098) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 15944059559947) (lf 3522857) (lf 9076843027138708570180) (lf 15944059559947)) (node (lf 11879702695) (lf 7896134284241535614992) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 9371927891819419615318) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 9076680864566774104072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114910844559497) (lf 3514795) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512784544570728486) (lf 7379517370382741323804) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 185823237144659) (lf 725164211931660302) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846348531) (lf 909804097791148044) (lf 16846348531) (lf 16846348531))) (node (node (lf 121506572230797) (lf 107212047671312) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 9150485867354883948574) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 90170758889508) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 1098956382189486094) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31338833174565) (lf 981894675969933347) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459212463857270853) (lf 9150548926545760272430) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1126027460996972648) (lf 6376087583) (lf 6376087583)) (node (lf 3219847) (lf 9076680879959936892964) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p43665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc9228cc12472331c534865f054a1ce43978c250cae09a40e1869ea48b1fc43fa8c2b183615b43f98c2d0e1a1f9c3b98953102a21ec4a7881310661fdc61486e70d72305c35d8bdd0c8e18f41f483df2492309425882690812110c0db8dfb042a1ce40e18bba984b01f404e8a6903524912373c7f10fea30ac3fb8c290fe630b43f38cc524921b9c4948813129e492c6128c1b0e1a15b43b94c258fe21fd46158cc5249637e422187f7185249243738929102621e46df84290a2230942b38575155a018c5dd8215003a4946212924f8806493687488bca4970c8c1928bbb00c62ab2612ccc50fe21fdc61492490dce24a4409894f0fea30ac3f38c250ee11b9e3f887f718521f9c373524985460a945dd806114d1309639d87f10c8618d42b085531849491e3f887f718521fcc6168407182e1ae466284431bf1491627180f09b9f16846e7524386ea1f12920c37b0bc61dcc3e2923f929a48f64b38964a477043c55652398c8e0fac1f4809d020d48de386856d0bb61dcc91ac52123ca2532919c3ff003a22ec43681c0a46321ac45cc8f31171213e40c884ea45f193c458922d92b6240a915d10704d148a638383650595489e03c846ea44b36143fb87f107d20f9411c8da704062f52879c6670dfa43ca472c00711ca248c40252238ce61b6240ec95b1039488688781e2a43f21dc8a8d1510849487634b8780a4370abc0e18236a433159c3f6831907361d041e7877123da229a8dac4ed236947ae8f58176a42f1fc436d521587ae18d40ce52138cc2106a908c381241f0e2c12551e78c5a479c291520d8c5a1f648ee88f4a40706b42f59202a417224416c51d386ea474a904c1ad07020e9c1f651f3875e07948f952078cd20752902c66303a9480e307864aa3f30fbc273860f23fa47e432584750afe106a900c1e7046d33966718ce507d947fe31a863707d91bd63fb86f4a3fb17942f3841aa3f722941e751f989ce13328fbc475099947d61f78418a3bf477c1e751f3861e47c638182c8a3df206448051ed9026253a8f5c62d10ba259c47b488192ce22028ebc39323ad47a60d685f5014206128f3c8f723cb259c47548fd902e23f431649718c5a23d440d897122f9478e2a69014a3c318c426651df914647764b98970a3b7214441dc95d1075474e38791d2a3b3405c2ce900ca3af0da418991d1879e474416851d592ce22428e9c2d9079e474644889671149473e2c2877ea39b056c47188539286214a8e5c66108314726141824ca38f0d641838707059547160e18268a3871a6c3c04cd999b2335c1f651c1874e09328dfc4070a7d36366c58d8d07d946f60d7919d0c860fb28ddc17705b2217c8dcc951112546de37f865ca36b101c22551b38ce219728d8c385055e0fb20cbc1ab032d46be2f987cea35b0bb410c81d4a2eb0fbc8ba5131a26220ea8d5c6f10db946a617382c8a34f19d432e51a58b0646728d1c2e702314686383865ca33f06bc2c3813ea33b06bc09f519b83560eac0cb5199a26221c28cbc8d311c54656000815b0f2a215c4798962a32703248c8d18b1181463e1bd917aa31b19cc32e518387e2460a8c5c943105946261f8847ca30f0b9c16351858fbe19cc3b151838072003a8c0c973113545fe1b1824c8fbb1fa430387dca2fb1fa43ee517b8fd6178c1e78177114a45e64b3885ca2ef1fbc37583cf125624b445451758a661432403c00102b6215440388d508e545ce471895f9286257a8b8c261014545be333865ca2db1c0c32e491792b6245a8b5c2f503ad45a688781dea2cf241432751658ce61d828b1c873107f248c41f5161803e12c28afc59f2271457632383eb07d20274081511f8fe61fc488f5147a28e108a8adc8f3118920064008006a2b300cc06d5157a20621ba8aad0f910a545063fb87f52281202e003880990162022407c80f10ed454e43b842722a3203c463514f80ee06240ad80c910a220ae4ae882aa29b07ec10282031996362401181d2a25f12e4897514b8a9a109a8a4c1b50fee1fd434e869f085207ec21181df228f23144798874a28b10a421784371b92332c0128416a28700940074c278fee1fd433f8681184d450633f8681190144fe3ff88bf227b154c213513b8b1a12cc89cc54b226f109c89ac503226722fc898c95d11c144be355880291a7250c469512d80e644ae202912991621fec3fcc7f9000d449e2a784fea24b09840eb5123803a0702890c19b16c921b6407886ca23f1c1c88ec3630f49446e1f8802b0942106a88cd0e911bd439600390e50381239e47988e6a22f023467949099212193a88ac64f0a022426484911392462392888c02d03ad443e327887112ba2412886c20303c1442e0168120a21319443fb87f50c8e190c22586a6a20f00b400751059212193a881c95b10c520964ad8824a20300bc2998120a1ff1aac87750dba1b6234a87ec7f50fe614d439750fb88e2001c46990f99286200287bc053020943d6079803301b9300e3a18c02a1e71fd43f990f185d21cc2401c80308e5235e47988d69af335e41018dd0a1df11c4401c80311a543b686f88d0a1d7233c874c95b1161439e1758730a1cb218c4ad87f8a1c700cc00750e1920a437e4ae88be9007200c483c9070c9d43762ad875ca1b7250c48350d992ba21c286bc7f70fe20a1c36d50d5836a078a869c6770ebd) (q (ReplayFast.packedGroup 6 0x369c53e81df03c20a9490c8424839b1fd43f88c670fe631a43fb8c651bf21aec5f487b70cce07346fd870f18111ede3f887f318d237e43db8dfb0f5e447c70047b78fe61fd43db90f09207240c32747b78e161fc43f98c691bf233c40db87f518ce1be437d8e0105ea1edc60487330a7a144418f8de70fce36ec00d840505b222c444887fb1022237c4a684ff0ace1dca5b2c64f21b611ba582c115163d2ab63fa87f118ce1fcc634870f0e1a302462e8115021e2c7c55e81a50bc60dec0bb8575064a04e4534c85d12ce211a4fac8151255233601b8104919730d43c58c628d4f007c13440ad82da093c35d8089015a33ca352c6a70ca21a9243fccb3085e330239cc92d11951cce39c86530e651b9e1f483e5047208fc372c02321c506563fb87f50fe61fc43f38c2d185230ac24c8c1309be15c433d8b65155a069c19286e517ba0a7c35d86ed1252204c4248139032a01f43f88b65155a1264609864707d60fa401d8043020e29a20cac7f10fee30a424c8c1309be1fd4615867b0fe630b43728bdd0d761f9c14f86ed1256205447d88a9124e204442e8c1b1c0a1c3c6028b65155a0c940d386e70ae204540ca8b048dcb1fc45b28aad0dce1fdc61487f518561264609867b0fe630b44fa864707d60fa41f283df24721c3c602887f182e1ae46fc88cd04d2045c08a86e5001e029401d8047020a2eec01b921a919b1fdc3fa81cd03861a9a372c7f10fee30a43f98c2d0d721fd46158499182619ec5b28aad064a15c426f87e70dca069c890892890ff1fc43fa8c2b16ca2ab419281a70932304c2b887f71852137c905887f00fa028404e8b0514d20a946128831106a204440a885d115223ec0ca487fa4161fc43fa8c2b0fe630b491c870f180a2d9455683250fee30a424c8c130cf615c426f86470c7a0fa41ef84b104d20fd40db81c308762eec46682a3042a206443f52398fe21fd46158b65155a0c9460d87f718521264609867b0ae2137c3f98c2d0fce191c31e8e050ee61ae44a98c17102a232c905843b24820fd4258520b8fe22d945568499182600ec021923914d12d9637387f10fee30a43fa8c2b0932304c33d85710fe630b43f383e907be496c91d810f021630145828375063e1dcc5b2894d04d220440db920aa4771b9c3f887f518561fcc91d8c2ca4b7306c37387f10fee30a43fa8c2b0fe630b45ee86bb1c0a48ee387925a98371b9c3f887f718521fd46158499182619ec26f87f3185a1f9c3858c1b0cbe1a7432b873124762f7414f86bb06f21bb4493881112ca1f142f18115160948ee60d865f0fea1fcc3fb84990d3a195c39886710d4e1c2c37387f107d20f941ef921b038600ec134923b248301f43f887f718521fd46158499182619ec2b884df0fce0c943b9894f10262d940d38833160a026453482a501e12d9603e87f10fee30a43fa8c2b0932304c33d85710fe630b43f3924116ca1ae4534809d182d306e38586e70fe21fdc61487f518561264609867b0ae21fcc61686470c7a37e435d86b917ba305c60d84b100fa02740508a69160a2d94192831f155a496e0878c04983714f4373c7f10fee30a43fa8c2b0932304c33d87f3185a27d460d870d0dce00bc92bc419239619946fd46e78fe61fc461687f51856306c38687f718521264609867b13ea191c321863d07ca1b9c60b84b100fa496c9248e050d762f7404e809f014229a4582925706460c945dd8aad001e497602a919ca4b718f432387f10fe630b43fb8c290932304c3738c17096201f43fa8c2b0cf627d41f483e51bf21aec5ee809d013e02845348b0524ae0c8c192831f17762ab460281c30482015400752498fee1fd43f9865f0e5e195c34e46e78d720fdc6df44998fe21fd461587f718521fcc61689f50c8e190c373803b2492305c35c849918361c34702844b2497199446dc02f083512663f887f71852492460b84db0fe630b435c85df0dce00ec3fa8c2b0fce191c321925b07ea114433c924b24ba29a415286ed124e204446d849901162c1408a853d180a1c3c702525d8fe21fdc373803b0c8e0fac1f48105019a033c36f524ba4b61034925525b8dce00ec32392598c86112a924c6e70076191c321924908952d963f987f1185a0dec2f187f71852138c15281a90fea30ac3f383eb16c9495e3f987f1185a0dec2f187f71852138c15281a90fea30ac3f383eb0e1a15b45b2c773129a253c408881310ba20cc47c817501da18b40a0818f015e48545b252498fe21fcc61692490fea30ac3f383f5080e306c386856d0bb6495c33c8773129a20444758522a4af1b9c01d92558c8e190c2285253850e07e2373c7f10fea30ac3fb8c290fe630b4323864307d20f9437386790cfa2eec9298cc508a6090435d86b90cd22f7460b81c3080e301439c870f198d492e3f8924aa4a71fc43fb8c290fea30ac373867d1776017402c924b93ea003a923c0f1248b20cc890c813109204e20cac7f30fe230b43f3863507d60f5c2f1837b0c5a05d41e7819502824482373c7f10fee30a43f98c2d0c8e18f437386bb0d722f7460b9249248a491c258807d013a02845348b0503520a942f1837b184a20c4408885d02ed49263f887f51856190c1f283252496467455652458fe21fd46158c1b0ada1fcc616870d0fee30a437386b9182e1aec5ee87e707d20f7c3b9894f1026) (ReplayFast.packedGroup 6 0x7ac0f392169073191c32184530fe2072441c86b9119a37e45f6c67d1785042e3fa87f3021604243994be9801a064c53e8b870c8e190c22587b6978b1fcc3f887f519221fdc64786470c86112c3db88cd18b52e1e01a8b870ca2194c3fa87f30fe2190c31a83e507ae0bac1638733061e14d486e4b8794fa1bf43fa87f30e6204543974b1f8d7a2fb2562c00905ea199c08c8abd80aa0752556c7f30fe21fdc647864707d60fa41ef810704d22a1c5f6808d0d7a33ca53ec00914fa0bac0904a7d80121fd43f886430c6a0f941eb853505d60464494855b14fa1944329875d061e0b1a066c7f70fe2033253ec7f50fe61bf43984a0d87d20f941ef83d7237924a61f483e507be0f5c01a91bc919b19ec43f84311b7520e63fb87f50c86191c22586a50fe231645628bd7008e21fa0e4c7f70fea1a943f88c8d15862f5462b8681008e3302066c6b90d7e2faa02ec7f70fea1fcc3f88a0d0392017441c80ad019a197c0c9800f119a1a9434f865722121cc43978053022a0292466c6470c86233405287b700b2112a3dbc65f0fee1fd43f992490d3a04543db48318fee1fd4323864307d20f9411b844b0ce21a720c9c53d249503363f88839141a1fd4633800f019a0c8c4188bc4819b1fdc3f88c650fe631a40c986bb17d202b4066809914fa138c15281a902f201f402e86790fea319c3f3863507d60f5c4948c5d0ada1c343b98d5d129e204c41980ed0312066c5c340cd907207243f887f718ca1fcc6348a0d001e02b403e805d0fea319c3f3864707d60fa458f80a5034a178c1bd817710ba23344088bc50d4a22941518053020a03340658bfb170e0e8419183ce9253017433c87f50fe2319c3f98c690fce042c08a8abd181215d444d48cd8c8e0fac1f483e500a2233411b489b8e1e0dd416a8773112322444b3894c90631fd43f88c670c860f94192925d15791ef622184168ddb101491881be8327064c41c87f11061064e44d86ed006e064a376ccc5039236043f883e907ca304a0c9c05d0cf21fdc3f88c650c8e0fa41f5810514fa0a943f384e30dda24ac40a88fb115224a4409894f1a5a32643fa8c670fe631a431a83e507be0f5c8de819f157a2e1c2ba8325032606443b9862d0f7a0f3a44dc0ad00fa01743fa87f300762ab4702865f10371bf487340ad9072017433c81c90fe228343f98c690fee31943f3863d0c6a0fac1f483df07ae09a45f4829f0d760de464c8c0514fa02b42718b1f0dda0614492892f0282003c40d8817113620dc60b803b006603bc0cf8361170e30d40c88342982f20e40e487f70fe231943f98c6907be0fa41348be90d76301453e8a0d001e33cc6c083e5198a03946968037182708dc6d28201178930163f883e91072283432383eb020e438c0814bdd850a07d241cc1c90fe21fcc63487f718ca0fa41ef8bdd004e09a45f486bb0042331240cc81910712f76013803b07ca0fa40e487f117ba2f1411b80090fe631a43fb8c650c8e18f41f583df04d2041c5f48a7d0d7633cc04480e5163e34b40c28285048a057406c4bdd807607243f887f318d21fdc632864707d60fa41ef802704d2041c5f48a7d0d76360467981b9011230240888b1e80bb07243fa87f118ce1fdc6328bdd178a19f46be805d07be0fa41348a0d0c6a0fac1eb8027001e305c0a08c131b42080466080331809305e0e4805d0fe228341ef83e904d2009c00787f518ce1fdc6328bdd178a19f431a83eb07ae355c0bc8361014a058c065819e98271fd43f88c670fee31945ee8bc50cfa355c31a83eb07ae00dc602c19b1a4a06245c34bdd83921fc402e83e907ca090411c803507be09a400f8831941a003a0e6c325248901760e487f1141a1fd463387f318d21fdc63283e907ca2fa435d8df90cf619f46268bc51776090402e800e83931fc43fa8c670fe631a43fb8c65039200a40e68bc50cfa20c45f481d30d76198c6fc441f883e2c16870864e906309840e447b78cae1cc20e6c1c900521fc43fa8c670fe631a40e6870f0e1a302462e81c3022a02aa0e6c1c9005201f40db87f50fe2319c3f98c69039a29f43db8b1f0156178c1bd81c318120c7c0d291ba8f6f072401487f10fe631a43fb8c6501322fa435d8e050cce45aa0e6c7f10fe631a43fb8c65039a070c5f486bb05ea38120e6c7f118121fd43f88c67063e1fcc63483750fee319427182a50352072403e81b70fce18d41f583d705b222444088831114a03b41e780af0322067c5c341c9836e1fd43f88c670fee31940e6867b0cfa31345e287b714fa07240d48b05038630243fa87f118ce0c7c3f98c6906ea1fdc632867d178a19ec62682d9112220444238bdd0076018c55e857502712f7633c92549777191c321805908a12c160e487f10fee31943f98c6917d21aec70287ff8cce0bd488841c98fe21fd463387f718ca073433d8c4d0cfa2f143db8a7d0fe631a4387870d181231740e181c917d202b458247b78c8e0fac1f48061020d07363f881cd05ce30220e6c7f50fe2319c3f98c690e1e07348798e04839b43cc3f887f718ca1fcc63486af0fea319c18f83750e1e0b340e68663036e282c3f382d3112220444a687730ae23134016864f03aa1a2448287ff117e21c43fa87f118ce1fcc634870f19360dd40e6866314161fdc632864707d60fa434f869d03f608c410e8429020e))) (q (ReplayFast.packedGroup 6 0x1fdc1eb863507d6066c5d48189031e289c1f483e507be06440a1805d08f220d4542808b19a200cc01b91bd194208dc6ea8ac282871fdc3f88475028631c20c8c18902da190c1f28191039246746328ac51a610726004816d234506463fb87f1144e0fa41f283df07ae00cc01b91bd1586305c09281230eb6198c64181950cde1d5c32e41438fe21fdc1eb863507d6066c5d481451896050c0c68189031e191c1f483e507be24a44b289691022204c47b8567006600dc08391bd046e2a145618bd5032207222b3c7f30fe21fdc64785e3034a063c51287f5191a1f9c32383eb07d2040c6688d09150a006426b80070c5a20342b3857122a124a63f887f707ae18d41f5819b1752063c3f98c8f0fea3234323863d07d20f7c604826909622fac62e892918161c3c6c2825519ed31761bd85e30fce18f431a870b0cca331462e492980121fc43fb8a270c860f9415d819502462b0c8ce810f18ca015c49491cb244a495a604c7f30fe21fdc647837b0bc61fd464687e718121f1460582bb18ca06540918ac29bdf19a420c4deb895a033402e42d98e1e0c7c16c4dd580822f526dfc7f10fee191c1f483eb031e041c54288eb10ba1fcc64785e3034a1fd4646863d0e1a15b460d852301160fd46df4dbb8bc636ea6dfc4b1015936ee0d281769b4f320c3a081949b0314f42584d7d834e178c60d487b925a21ea68ec02704c2074a678c7f30fe21fdc64785e30bb62cbc08a8c76998b1fd43f985310df61cba64dc9511091063e0c787f10fee289c631c027001d253e45383ce9063098412446278fee1fd43f883e907ca19b434e866324021b6a1e4c7f70fe21b620c8c2a100821fc43fa87f7191a0c942ba87e70c8e190c43c894f08a219e4109877103b2326a0c7c7f10fea1fdc6468c6315860c942ba807d0fe6323c51383df031e0f241bd837506f22cbc6058beb02f204548f4809900ba2a1426e889b0076010c0208c5717aa2eec0e18be90d2620c20c7c7f10fea1fdc6468c6315860c942ba807d0fe6323c3f383eb031e189c2f185db0bbe2cbc63b805d02f20454050809b18162fac542870f053a1edc90a8ba903221dcc33c889b0086010462b8bbb17a9226e0d392468323069c4a788131066229c0768191079d1ede3f987f10fee323c3fa8c8d022a302c3878ac30c8600cc01b91b5182e315c3db8043198d063e3f887f50fee32346318ac3064a15d43f3818f006600dc60b867911361dc464dc73b0eb5226e3f887f50fee32346318ac3064a15d40d3807d0fe6323c3f386430c6a0fac1eb894d1022217460d8b2f02f2066c5d481251906156c27c92371136326663b81151815305e323864307d20f9411f845103911d6e3fb87f10c8618d41f283d70ac20c3c0f5cc83024e06520c7c7f10fea1fdc6468c63158615d40d3807d0fce191c321863d0c6a0fac1eb819f1752063c3ad8125190613342ad856118e21c0464b81eb0a0a14cc64584a700ba115c60b8dd51a3a47ac06680b9165e026454241eb8012318c3f987f10fee323c3fa8c8d18ee046c386817903d5325e323863d032643f433284a68eb71fc43fb863507ae0fac0cf8ba918c62b0c3ad812519051d6e3f887f70c6a1fd46468c6315860c942ba87e70c86156c2b084f90e761d6c38585350ede48d463b475b8c6a190c3f887f718c62b0c1eb83eb033e2ea42b0873b0ab61c043fa8c8d064a15d40d3807d0fe6323c51387e70246065464b875b0a1a485c0f68039007604e461588470e1e302c408811510ba306c5974c978fe21fdc31a83d707d6067c5d487f3191e1fd464686430ab614142de8c770e1a07ae6ae81891a61063e3f887f70c6a0f5c1f5819f17521fcc64787f5191a191c32185ff0c1218146458c711906156c26685050b7a11d463b81eb0e1a35740c78d3098cf289c0074c658fe61fc43fb8c8f0fea3234386870f18ee043c6054c6387d20f941ef83d7237a007c03e87f70fe21fcc6478a270fea3234007805500ae3014027803317aa1a943408ba9150a0c8c64b8d25054206440c4918f1aae05e45974c5d8b8e1e0c3e04c5580fa12c2626c7f70fe2190c31a8def186b156c2a68c8298570c943b78c2982722554426c8ff1099309601b800e98370dec0bb4c178fee1fc426d84d118e13026387924290ff302443f84371b752fb640b81a7109a04e2340c7f70fe22fb433d868097db1fdc3f88bed18ad304e31680ed102a23ea41ac64707d60fa40678102902b205441a4c058c8618d41f583e507ae4674019819e97d300bc909494192ba25025e2c2eb0e65064e0c986551035201640280069073199c398419383d6064c41c8b1f8042003a0c9c3ef032520e602e8bc517d23024321864708962c7c5e287f50fe60fa41f2883904820bd433387330e6214d437b8c04981310c443f4c058c6a190c2ac87f1163e31545fdcdeb0a9638225f4cbc50c86191c225805d196636ec21b8b1f1b7d2f16321864708961fdc3fa87f30cbe1a9434e88310cae43c258fc7f70fe61fc462d86b918ad03363fb87f30fe2033458f8c8e970f045c007481b8fea1fcc40d4a7d820e2a1241cc6470c86114c3fb87f50fe220e46fc8c8d18ae1a063408bd4919b199c0ea48398c8e190c22987f50fe237e46df8cc508722fb462c41eb801a064c5c38be914fa042c5e2805d0fee0fa41f28839047e) (q (ReplayFast.packedGroup 6 0x312206ac407096103360a68145174502b60ed8da080bb1fc43fb805d0042289c00787f10fea1fdc64680ad165e033406a810b1586069c02e803b0fce15d4615873b0c8618d41f283d7006a0c3c2b08da681ab0174066863d031e0f7c1f587f10fee02b459781850c8e18d41f483d701aa00cc0818d31189a067c5428ba9017231c426683610b7a05aa06ac7f10fee01740108c6680bb03340c7805d01aa33da02ec05d031e18f43f987f50c8e03a46c0873281d31fdc3f8818f0c7a02b4597811518ee33c407487f5191a042c56183250aea01740668a270fce191c32184b107ea1994291841911d611444088679129a1dca074c7f50fe60444089873281ab1fc43fb864707d20fac0c78107150a03343218cc701ca34c45068ac30086315c06a802f089503563f887f70c8e0fa41f5818f020e2a140668cc7015a2cbc5068ac300822f5402e8a2707ca003c01b87b7046e0b9c08f405d8fe21fdc32383e907d6063c0838a85019a190c1f28193198e01745ea8041233a2b0a066c7f10fee02b459787f3191e1fd4646870d0e1e326202ec7f10fee191c1f483eb031e041c54280cd0fe6323c3fa8c8d01d2302c387818f07be1fc43fb819319ee017451383e91c0a09a424b802d038e370c20d85331899033602e818f0fee1fc45f580cd222d02b60c787f30fe21fdc64787f5191a191c1f583e907ca0f7c1eb80d5020e46f45428ac3015a01740458ca100822f540c98cf70e1e302c07480cd19e503a61f483df238902b6323818f015a18f425640d58fe61fc43fb8c8f06f6178c3fa8c8d007603a463b810d02862b0c2ba80d48287043405687f30fe21fdc647837b0bc606940c787f5191a1f9c323863d07d20f7c632810f181605cc42f88611026205c449896d05b21f140db82691bd50436056818f0fee1fc4323863d0c6a0fac1eb814103362ea40a281471896322c2e485c50f4204345618c65192e14cc67b8dc31bae12a4244805c81d302b43f987f10fee323c1bd85e30fea32343f3863d0c6a0fac1eb870d0ada03a40a0819b1752051c64585c90b8a1e0c27c87c112d2204c0a140e98fe21fd43fb8c8d0ada1fcc647870d015a0dec2f181a5031e1f9c323863d02e6217c4308813102e23b44b685230f8a0fd4254805d0326125c67b40d5834a0c9409c8a6902e502b63f887f50fee323406a8c770ada1fcc647870d015a03a40a0837b0bc606940b68a270fce00840b9800f0236217402a805710222f54340894d06461dca06ac0ad01d21fdc3f880d5191616f40c786470c8618f40c887f70fe2289c321863507d60f5c012800f0066067c2ad8ba9190604945618c650a7a3132056c7f70fe203a406a8c8b0b7a159c3fb87f101d205042908c77015a1fdc3f880e90282148463b81c90fea32341f483d707be0f948de8ac3064a15d432383eb031e041c54280d5191616f43f98c8f06f6178c0d28a270fce190c31a804102e62f5442e8811129a1d5c33c87730ee21c3c39d8c0b0aba0af40f547578c8e190c2298bbb081a003a290c7f10fea1fdc64683e907ae0f7c1f291bd15860c942ba864707d6063c0838a850fe6323c1bd85e3034a1f9c321870d1b7e05cc408885f108e253440981390ee623b402186790a46315c1fa845283931fc43fb83e907ae0f7c1f291bd1586191c1f5818f020e2a1407480d5191616f451386430c6a14840078567015a01045ea8bbb0d12156c0e48c83024a2ea2056c7f10fee191c1f483eb031e041c54286431942022c8da80ac8acf1fc43fb83e907ae0f7c1f291bd1586191c1f5818f020e2a14321863518ae010c61a8cbe8a4314443f887f707d20f5c1ef83e5237a2b0c32383eb031e041c54280e901aa322c2de80110a42315c0218ca1197e022c28088df005e1fec65988b1080914863fa87f30c8e190c31e840d08a614fc08b865f0e6103562c680d4839318d41eb83eb033e1fdc3fa87f10c86301401b8ac30ab61d743ad40eb805e003a06ac0e902da063c3fb87f1144e18d41f583e907be0f5c8c48165033e035c06a922b049103a60c787f70fe218d41f583d703362ea40758c8b028e17fc66a81c915861fc43fa87f7191a0c942ba87f3191e0dec2f181a5031e1f9c32383eb07d205cc42e8811108e23dc09c862d007603a453e41c98fe21fdc1eb863507d6066c5d48147031e191c31e8c651aba064c2588665103503ae3f987f10fee323c1bd85e3034a063c323863d01d607245618c6502e635744308193102e25b462e84b0839303ac3f887f707ae18d41f5819b17521fcc64787f5191a190c31e81250246320c0ca8521039231dc28285c70aba1d5c3d241c98fea1fcc28881c88a431fc43fb87f5191a03ac3f98c8f021a31dc0e4c70d178a35720a1c8ed0a4103ae3f887f7144e03ac0a1800e821b1fc43fb83d70c6a0fac0cd8ba90fe6323c3fa8c8d0fce190c31e8575064a04940918c83032a14142ae85c70e761e0c086870f0576302a086c37b0bc61f0491f876e81d71fc43fb83d70c6a0fac0cd8ba9031a062c0868c770fe21fd43fb8c8d0ada1fcc647837b0bc606940c787e70c8e0fac1f483e507be0f5c0108107237a36fc5428ac310220c9442388a511ee04e41e780eb0c5904363f887f707ae18d41f5819b1752063c32386430c7a04340178ac3024a320c28281918a7e12c40c941438fe2) (ReplayFast.packedGroup 6 0x48b44314bb585fa36825d9cbb31b9e354a5d9c59f0b36353a373c6e712cb1fc432b87f322391b9e4b286730dcd2ea62c68502962b00c40e94aad8d52193a04bc09704d123ae8a990d4914b1fcc3f88c6d18de1e1c6354893a28e4352088c7f30fe223ac0888c410f0e30fa373c28d155a09341b087f70fe219b436f88930966132431a863d0b8e2c5432c86e70d0222946d58b2f9b3e457c6a24b159c2637dc6b48ddf0b3a44e2556c6590cae2ab458a850e965b43644594b158fee1fc431e8635051a1b7c12684c906c21722452c1b5084e22fc4ae88d1120a2c5402e88a50f1a193a452cb1500ba06d432787f30d5a1e144528bd2962b355c6e88ac78d5a01ec2d0847292cb19cc4b248eb8fe61fc44758c3c92cb34441f283d70cda349418781b512c92b162599188958706d49104809800e202443a4aad8c6a190c2b04a858c9e001c404890a8d03154c3404a7d836a25946924a758fee1fd4640873f183d29a68a08bce8cff1fdc33f481b896609ac36f46818a9a37ca33fcbcd2282314202ec7f50fe20174340881b0cfe316252ec79722e6140a52cc95d11c2140a515c7f50fe20174643867d17a1289e2138a25800e22fc4ae87fc9213242428149698fee1fd44b48c27181e19f46084a0d9b12008c66549698fee1fd45db8bb90cf62eca4b2cd350fee1fd432186350ac20bf42a98c21183e19f433d81cc9257443c0f04929983e23fe5da867d1841206e3fa87f10d022f5a0cac7f50fe2206c0ca873f0e7a2fba0cac7f10fea206c0ca8741180123b633d8bce91d731f43c48c7e9163243432748a59ba219646bc82050dca32ea449c6590c8e190c224845110ff00cc8a141118f1e1e2c088486187ca0f5c42fc30f0595217632c86510056105a424ca5914ea030c52048478d5220de0da9168906b20b452380c314b920b605c80bb169d01be0c480c9000e43e4416406d80de00240364729834a0c8409c471d8e3a1ca432e48338562040a40dcbf118062ffa40bc13b023d204e1f9816b0a1e18640cf444f89ea0ae4082444d889a19042274811871e1f323fdc4e523ed1f9e27685e70c951bae3f786ea8f8b1fcc19987230ef91ef6381850e8f6f0dec3e14689804a19843de46278c5e18cc25644d58af21854273864a85b300b490241778352022c2f081768327001c8aa8154827f1bec1f985350a1904460c9811100661fcc3f88a2b163d04463f887f30c8e0fa41f582d9020e2a1c0d487f51922190c1f2813f158e0c942ba84d512a221240888c5b008604e2088c6470222496226ac7f10fe6191c1f483eb05b2041c543811100ba138c15281a9032602bc321883301de010c26a42d98fe61fc4515802705b2003a26ac44b18b50b66013811103261fcc3f887f70fea191c32183e907ca00dc2258c5b10fe1a9411b8663057b098417381d6822300bc3f987f11456044400741cda43e0782088c3eb07ca064c3218033027e00dc0e686610fee1fd431a83e907ae0444187866f0e061a7c16c82370ab60b9c299811e82231fc43f983eb07ca064c3218033027e2b1c0e68c2d02221fd43f886430c6a156c2b087090cde1d7a0e6c193015e1fcc3f887f5192201743238643057a31e42b686270cf619f462d8bd908a20184031803b09aa2a1c56381a909c6073407746278fe61fc4515802f001e064c3f987f107d6191c32183e907ca00cc01b8cc108a208fc09f8c5b17b2011c56342bd8c4e1fcc3f886430c6a14cc6f3855b0579189e0c980af0fe61fc43fa8c9100ba191c321867b0cfa316c5ec8451080e018401d84d500c631a45438ac709b606a41928575248a03ba2b8c4ad08291486142824c88330c8c10a43c98cda1a7a0c9c19307921064017802d0c8e1fcc3f8863d09622ab463444df894202921e4c3c90fe61fc45158c6289ab01743f987f105460a945ec8061150d106601081938fe61fc40c983c98fe61fc43fa8c9100ba1f9c1f586430c6a0f5c1e48c5b09be19ec2b884d50076067c5d68521158e013c02a8a8717b20a9419184190dd514860d187f30fe21fd4648857100ba19ec3f386430c6a0c940928c890ac21cec6148770883324ac49689530ee21cec2a9841889ab01743f987f10fea32441e48c5b0cf60fac323864307d20f940828a87027e2b1c0218cc10fee1fd431386a487931fdc3f987f10c8e190c31a8757150e0f2425984cd0a42114433684d5242d148602e87f10fe61d5c54384e3054a1fd464887e707d6190c31a83d700b2015c0cf8bd9158e2eb433e83230aea1bac495892d12a61dc439d852089ab09ac3ab87f70fea191c32183e907ca114422586610d3e079c11b84d50d12452465780e519c11a2600482610942029a26ad1491a210f263f987f118e613543ab8a8707d6190c31a83e507ae04fc0cf8ac7175a02e4653804117b22eec34483c889ab017426a87f10fe61d5c54382a503521fd464887e707d618d41eb803b00b2067c5ec8bad0cfa02e437580ef0f4324bc3adc8ff106d1d5e1f5864707d243da2b3c2a509c603b2290c1250833158464442d98fea1fc4337875c857b153464441eb9162256c46f81c98a9a13fa0c9ca2b001d064637b865f031f19bc32e41438d121972089c53d023504463f987f1024e3222086c8ff10c1042e37b865c81d3199432e40cd819a2cb458a815115cd03360668b79028e)))) (q (q (ReplayFast.packedGroup 6 0xd846d781110e1216f440941118c8618d42ac8d9f11da109c08888bf0b1a29621f2c0ad0fe21fdc36d805d0db209ac25990d706c218f48a483e507ae194c42f463d815a435c3f887f70db212cc36d826b00ba447c1b088610e1206d431e82f711d643545398877114224345568bfa8cff04540b4463d80ba0d8416180ad21ae1fc43fb86d909661b6c13586470c6a0a34266911f10c21c2432981b507e20fac1eb819f0d02058c0b584270ff622fc4ae89050c7a1d5c700463d836a1a0421388c511e621d40ef81fb0c8618d42ac86470cfe4504101820508921cb4506811508350fa60c480c880bb1fc405687f70db21b6c146826b0966435c3fa863d0e1201743af875d05ee15044758d111a8a109c03b81892325045e479882e80bb02b432387f10fee1b6431a86db051a13341f8863d0e12197488f826b0966435c32183e507ae1584187850f0a160b1c165858d0ff61444166833d048601743318661022e045405583e90dda36ac6b08dc919f606d403b801b00dd1bb63fb87f5112610a435281fb12ca36946708d711b2200640d984970dd925960da81df10ea23cc462913c91271cb46d28ce11ae2364412a81b3092e48ca396c2fd11250fa61f283d7061e18d432185611a2234d46968d1519a20bf42a984971829017639683eb242a259453e83e900ba36ac7098d611c1e38240da807703121ebc354919500dd017631a86430ac2017459743e987d20f940e58238965f1fcc7008d571bf637e40c485530f5e2e6253ec6470c86102c224496587ca0f5c1878a7d1a2118f605687f50fe2190c31a863d114b1c0c86e463d8fe202b43fb86d90db60a3488f83eb242a09ac25990d712ca190c31a85590c7a171c34088a51be6384c6b08a6783122dfa4b2cd011a4234e48af8d34914b1a044528b2f1b5d229617e88ea90e31024224449996ba02e453241e3804208da056c0ad0cae0fa41f283d70cda19d43398239061e461a056c6750159065601a9142815b065433681e31b4219cc6d586d512ca02b402e41e3a23e065433984991c2619b46fe81b504d6195c438824305960bdc0f18877114224345334871a23e384c0da8651229a22947044499832a19b424c911f1c0206d41358757120a257443882fd03c502b6339865707ca0f5c59d80ac89330f5c339865707ca126459dc36110bd1b9e3b387488933065436a911f015a19cc02ec05d0c8618d41f283d70ac20c3c24c867e815b02b4339866d0cb2195c32386430c7a18d422485610a1e142c2e4840708f106560ca86e70ce636aa373c66d032a447c0da87f70fe219cc36f8dfd1c2612cc3738541084e22fc4ae890514cf193c3548e088dcf12cc056911f1c261b9c0da80af0cb2195c32886350a1e1fec8a28e0908461aa4582440d8b7a11f20cac40d0e760f941eb830f0e76190c31a856103291036336840c92530984258440d8e76093437380af07d60f941eb8361242a10346a2830f125129462138a2b8e92230c4a2c923128924a66d085530e76190c31a8561125125a60d9912292531b9c3fa8a2b12521cfc0c48b96881b1fdc3f886df036a10344b44961924625824b4c9651c0212cc3ab913f12091d5e5568df8881b0fac37380af049a0d8490a873b07ca0f5c5d9830f081a017424cc74312d1103632b80ad0cb2150428586e7015e1fd4323864308921034007875714a21cf43a0849894a329440ed8b61016e299a528cb3b016e29425d9c6350e76190c2b0873b0fea0f941eb8a2b061e24a40ed873f179d2dfe2cf8b9494eb02ec0618a44815b19d405649298fee1fd44944a7394e6384a476c8ed1b5522960ef86a9221d02b63398681015a190c31a855914ea259470986e70cb2195c31e863507ca0f5c1878b7f0daa229425c8ddb08fa171c5d8c361059522963f987f10c7a18d46378c6d114a1e242e38361186d2dfe37380af0c6a0fac1eb819f049a2d341b081891ac129d64b28e131be6190c31a85590dce02bc32c87f70fe20fac323863d04d6092412686df06c213342e392151ac211ec2cf915d172a02dc5414a69840a2ec2476c54b1b3d19fe3fa867f176d02b605686d512ca190c31a855907ca0f5c187855314d21fdc3f9863d0c6a0d8412185c7231223b45ed8c1f1846307435d8bb31c1923b631a863d0b8e1fc44768bb5176631fa056c7f70fe20f941eb86df09660c3c1f586e7015e09341b083e90c8e02b41248261020645fc32186350ab206541f586e7015e485432186350ab229d42a988fe94eb23b417e8b2e91ff299405b8b5c815b18d431e83e507ae02b413586d516fe092c1b183610b8e4624187863507d20f9433682390c8615642a986e711fe36846e882fd097223aa47fc7f5145629d447f8bb58c6a18f42e387f511da1cfc5d98c7a96ff0f941eb80ad04860c3c5344a738a9637da534c657059523b617e8dae815b0f941eb830f015919fe3fa867f228223b21efcb7f17f202dc53940ada2fe09341b082490cda190c31a8559032a1b9c05787f70fe2191c36f84b3099a196431a863d0b8e11ec1ef83e907ca08e405689691c02355c8af8de6815b02b45da87f500ba1cfc3a18a68815b1fd43f88bbb00ba02b45e143df8c8e190c224840707bd2eee39f874318a51b9e33a86e69773257445f842287bf19441f483df223609a25dbc67f18a619f45e048638c9e) (q (ReplayFast.packedGroup 6 0x47a6d7c381030936ae2f285c89b4f1c1c8d44da58062105a68acd131a2a192a6d0c7050b7e14326cfc4290d4136462a584269b13121c20284711b0b14442c6850c9b031c148ba4d7985fa07826b8c5411ad314442854d618cc63576336865c8a0f150428885069aaf0fcc0074d53870a0a9c1f64d4f8f561e942f48cba99db33b467583ec9a8b354c6a883ec9a731d9c3424d358a361c6a698c7670e2d34b60fd81de9a4b13bc37a4d21891a121c76f4d11928a21ca679c67119e5342679184311c5934062188e4c98d3153c6344cfb8a96109267bc5ed095933ce10e81f499e3477c3ed4ce185d20b1a177c2ef11993356278883299a3005c72b4ccb803e003a663c5330a1531962218c64998b14442864cc1890e101265fc7ab0f460e0c3e74cbb87121f3a659c32d0ef932be2009231037925ce25c89730845151621685450849329e13590d499430bf486a874b17d309ac5f44c99840a078264bc52f0a19324629989648e7310ec39c88f6991f13cc2bf8448991b16a42d8864a99171b8c3614c89922e240a5e1d10317b10d7e382850e86a705e401388ed02ca046c090835306be06ac5e14c87a2521002641c4b918ff456c2134c7b8a22236a63cd1970a0131de8ad842498e700bc4b24c718fa21d2a637c6f90cbe19725ebc59d17ad31b6012806898d714442804c6985fa04ca5ecc20117b1319e288911309fd3196012896498bb00544054c5b85fa435262cd0ed08e5315e2598be898a31c1c61a4c4d805e105a46ec8dd11ed312e47384ff10160fec2124b05960a1092624c47f0a22106a620c48716c930fe2bd877c986f444c49c4c3587de198432e406b804201aa616d0eb08dd30ae00e80151ccd30a6214851123e9309e217842498471d243a28c218fd20e7c5d987da983f10dc2124c1b859a1d9c38c4b2f965e193a60bc4b908de30468768426981f105c20d84290a22302e2128c09a26613fa602c2f50fe2047c39a85890efd300e097883f10093006177821911992ffe278810497f7162408f42f385e6075a4a6c94d247a1f025fcc3b1033d2fc6243801708012fbe166873497d710c42124be98fa21b825edc20b17b300540de4bd788e6465c49c4bd591a611ca5e8c38d0f9d2f3e1358bcd8dc61b725e2c0e500262004413809297870cc41f64bc1916a242c3634bbb803206f2074c3ef0df203a25dbc9410e912ed628d84fe976723f44bd4b978f5a1b8c3604b7f82f202aa5b0c6690062106a59dc70706ca0b22597c8e709fd25ce237842908fe105a4b3c7fd21be10924aed19708e1256e27f91190809254637c916e9287123423749398b3a140a499c4b9084d24b637489f511ed248e0d291ea8ae30fbc2b8491b865247ca488c1a522f51ca62b78728902f008440b47b78fd61eda479c1a518351fd63fa921c915f0cbc8d848a18fea470a3b9c7ed0ee51dc63f6877082eb06940ba4173834a05ca3ecc7e90fb11f6e3f487da8fab1fa43ea47d78fd21f5a3b7c7ed0edd1efe3f587be837b06cc0de41c1836607020dfc1b3037d06ee0d981ba81e306a407840ed835203b209cc1a702711f063f587c08f871fac3e146e98fde1ba2446c8af1119001e450800690b3228442c48439142210a411c8a11045215e4798856908323cc420482991e620a2410c8f31041237649688dc911324b4444489792a2225a478c96711e122764b3889c91df25cc477490f924624e242ac92310a9242e4a1891a904f250c413490192ba244240fc95d103d23ee4ad893291f3256c487464f9216193a316c9010c5923de47d862c91eb23e431648ab91ee18b2454c8f50c590f3e45583ce901b22a41e74007901a001a3fec7fd000d03be0d480ee83c306d40f041dd836a07720efc1b503bd1fee30787fa90231fd48e747f38fe62042419c1b11065137e01584de8f7b0fcc3de4aad806237ba2b3c1a90acd236e1f788da94fb0fbc5f44a7387de47f252cc32f24352836014917092cb0fbc8e5490d8fe646ba3f8c02d2359041e0d88106820306c408041058362041220bc3ef082d040e0d88102830b06b40c2447987e211e20cfc1ab033d066e0d5819a882b0fbc20a441b87de106a285c3f30a1514261f985088a0f0fcc283441387de104a286c3f30a19143e1f9850e88ef0fc423b447b87e211ea3e7c7f30f9d1e063fa87808eff1fd43bf477d8fea1df23bdc7f50ef51de63fa8778833306ac0cc419d835606723f2c7f10fc91f363f987cc8f971fcc3e547c98fe61f223e3c7f30f8d113e0d8844e8d130fbc34448a7871647a2109c213079e229c43cc95110f1241637184b30db922b61e7862d23de22b2476c17902d1228e45183ce918b0f3c45788ac917f03cc05348a5836a443231ac54b0c6901be03b806e912701ec441c48721fd21de03c912e90c309ac126485f92e6220a417c033163d204e25082688fef437c4324757836a0732396c26904911bb619e8681849e092a323c8bf12ba2142321c285006e038231ec361049918d62cd913688fb0fc423e816101c10fae04f800e87cb0a1401b81f887af0fc432e411186ce0932056c3f30cb9017605687f70fe2191c31a86d90db60a34266805d02220f941f583d70e0216f41b0881287cb044405687f50fe2190c31a88a4822302b43f887f70db60a3486b83e500ba191c36c8635099a12cc1f583d7223e) (ReplayFast.packedGroup 6 0x16ec1af529d849a0dfc124529b84f20acc1245299850e092294bc34f02f705ec0b15295889e0ae437a92938cea4a461138dd6a51f19d4370528d8af21f9a945d1970a054a2614381f4a50f0a1c088528586a2092a941c1f5250309241d3927f865226ca5c3cb87049949f61d88619033d49ee0f6824ca4f3184c0cf5275850e19d493a926324ef0eac0cf52758c3a187c37051a3850609126b6c26304952e1e12489b3855e0dfc1f649a7850a00dc4ccc67503e9265e19483ec932b087433886a2932726cc04489de9317096c1244989806e49d24bfc1b1035e00d4011897e892b0f8c0d881ab07ba0f9c1ea81b3036a125444a8d6d24da002400580270952336468292771316261c0c48d3c930f06ac0d6898186c2058a4bfc21b00c912a60d881ab24e9125644a84950a6600bc1f783e307ba0f9c1ea81b31af612a466c800f036635ec0da8d6d0c8a18dc0d88037006a34142ad8cab0a9a03944cc44a9836606d46b6802f07de06c40d680050c9a029426f8c6308fe35d401b8d050a9a305a24ac5110c8a0f8c0d881ad07ba192431f83e707aa06bc0d980030c9a125444a8d7319b2009c0528119014611fc175824f080a14fc6c1890d1afe129c45a870912161b1c3d78d8b0b760d8c3d444958952125444ac02d035a06bc8d14827952a1012254c07d036206b4324863f07e225fc4c084a90116260a24ac995134e06cc6b9824f0a22209c93b8637036206ac0d6863f035e06cc4cb898b1312261c24484951aea11ec5c3899106e60c741688895021a04940b9899902820514282899306c6171a4cac1b31ae606d46b686450362192401b80351a0a112c655843101ca2652413c1b31ae606d46b68005000611fc20288b5104e024c93b8037006a34140728caaa4ef06cc0da8d6d036206ac0078021195603946829275850a03624d3c07d134e2f0e31f86490961269e0d881ad178627644c7808b134d2f0e0d88bc3011e49ce0448996978706c40d689ad011a262255fc02701452a5688c850094ff153489b4a5b8402077c5e1886e92cf06ac0d790df21b2109c0f0812702522a5201fc1b114fe06ac52280c314b62afc0918499017e26641f183d5061e079459a803f008e259a938c8c7084949be017811aa4db06b40d7811aa4d70aec0b14abf836206ac0d78abf145e02e454e526980420192933c7090a1549968ad8912a4c70a1c12652618c32066292fc133084e497642188c6a4b715dc92cc6150c95495e33987df0eb9495638382c882c30eac30981610335025e15880968e83436486f84250e820782925c2e90589492638382c6a48f0aac12452458af61dfa921c5770a0a1572920c66d18dd48fe1c2837f0591228619b88a0a4770c7c387876ea473185c91bc3b30eb21f9291ac24d04920dfc1588268a4670e343e64aef95de022c0478a5495df2bbc0468a34a1e30ae40834693840a1a1487881e082871a4c0a146878dea1f34343923198de1f3a916c027023148ae2c487808e3f1c7c32e52258b7611ea910c6ff2319487e12483a9049548762f385ed0a19486e05580a524330ac408252178c72060c90ac52f0242046c198919c9aa7128c23c405d80ba354a1a9c05d06a5323602e8c8c8fcf01743f344d580ba13528fcc05d23f1480e02e9202915f0174457520980ba4822325c05d0c950fb602e83ec958b1634562521388fe48362598478a4170cf412652058b1a46228b9c6c30d82093c8b95201a3622e828fec14716252fde038880a97eb2fd45fb878717e5379e6f387dca3ef0b3438d51f3805202aa6f3cde70dd547be00e8403246206fa8f5c4a10d1147a61278248a3bf182c1d2920c92b7146c4ad51c3a3861012548cadd02462a4258dcb1b170a05146184b458b7e059259fcacb168a053459f51db8a0a17128e7c45f1509472e1b3824aa38b04340b951c3836648ba8dec6eb13ea254a495c1b5125546ee10281de978f00b40ea41cd836a154c17e81cc966b2cd45e380b9149d46d645c8402a363311c0a28b2aa35f1bf432e43e980ee0fa245fc01f117d46b688181bea32b1674280518f803a10028c3d1ed11e945ee28d8402a2e711fc8b8c24b08f60cf42c68794a2df09ac124516b804e05e40905169a1aa45760c3826b01c1455648586c4a2a7062403b815b23b604ca0b5c36102d524262a78908a2a3440c4b4514d806a003a8a4c5bd08f545165b78b59024e2a5a8a0c269049544fe2508478a25f14d428551238086226a890c6ab16c9447e3dd88ac977312e45dc9226a22f1504210510f8e12331a20fc73d083d4436382865ca2130e943ed50fd883a13fa879c02321e5322664486c6a1f3007420250f78406077a879c21b03a532be00e8caea1e3203c48a50eb85ee439e16682c6963f00d458f50e1836600746fe50dd9812109a86dcba923111d163b38744a1af1004709d2310381383e0fd8df29c1b07ec1278df29c1325843cb4e0580ee202a700c51b09f937f691784029bf748f44554df98b36140a6fbc185023137ce00e81bc978b01c45e24def90ca43640f04deb92021a125dccbb911a1379e4fa89789bbf086c6eb4c9b993604e25f6cbed079d376e00e842f195d375e01a81f49bab006c2004dd18036373e21784011b9349342114dc3865a1dfa47bc0d7033d0f2e0d488f711ea205464d80ef079604e26dfc185070e))) (q (ReplayFast.packedGroup 6 0x22d468681fb0416242c69186c50d8e19c437187af0d42197c69752438b7a16ec32281b1035a137c324844b00fa34f46ac8d65248632a435480b1014a028c23f824f231e4cb465788b51a8607ec105890b1aaa1b1436386710dc61ebc350865f1ab54cc64b3828d14c14cbe6588d7314b6363a8abd15703794cb61008caea5470f8c1ee83e707aa33b42de8cd2a487435c2de84311979435e2188ca896b706c40d581ad014602a4004847501b52d260d881ad15ff009c052496792ce2bfc68c8077130e352a57fc07b00f22a964c38cfe92cf06c40d581ad12ce0a3406c8009014a2a9403a807b13012a960d881ab01b200cc01b8009049a261c5524aeb886202c24b3c1b10356259c55bc28d01b1259e23f858d001200dc019898712ce2ad6146824c92cf0f8c0d881ab035a0f9c552807500f6334c6a18ca90146283412182371a7a356406f82010d5612cc4b388d108d52a960d881ab035a352c0398ce701462834127824301be12cc5524aaf8eea1cc2555c6730e021972552c3e307ce08dc6ca8cb71aea29ac100896710c92a660028a8d8f5e3222535cd95196e2f646ba4a61836206ac0d680d901be002423a80a494bf007486b4a5587c60f9c1208035047102c601380b0946b0dec3e04823849e07020eec6fd058d02c60d881ab016228fc0ee8aa516b62a3454c8b3303ca2d2400480d9199e02cc0178ce300220f8c1ee83e707aa00b466c8495035a06bc00387f911764cb2058ca8d005e338c0108c9f146a0774575882315320f541f383e307ba00b466c8021193e004424a81ad035e02c462e800710d622ec57f4823954a06c45308a6b10460aec52f48238042327c0ee802f19c600b40048011035a06bc166811d0a222954411840294ab0f541f383e307ba33640d881fb041633bc33881f50372090c52a4a99836206bc0fd804100da327a546c1af035a2a340ee8aa5035e2aac55b8637061633e4557924315312abe0d7855315692a660d78aa5155606ac54c81ad023a0aec5578aeb828a26060d581ad13012a960ee80090c8a18dc0d881ab035e0bdc575826b154a07ec03681f7193e19dc67c85610aa628bc0208ab495d700249514aa5805a2a940108c9e816302c45758cce954b00bc67183d507ce0f8c1ee8cd9035607740088495035a2a9440f804b266206fc435932f18b94cc600881af035612540d682cd023a144420188bb000e4cbe5758ccf016a01bc4c0c98119a52bae00484a8954b06b40d7886511662bfa0f1c511023907760178ce300220f8c0d881ab07ba0f9c1ea81af19ba078c0368c9f005a33641008a4d16662a94575932f02460772997c1ad035e21d443788b9265b440c57fc403037e2bd628882cd02392bae00481b103562baa55bc1af03562a640d68165156e051c6694aeb84d602dc06c8cce83c70f8c1f3802d03c528d601d83e3036206b41f381af146a2a340208aeb15ea2bfc0f2802d046d2bfe0d781ad151a06ac56a812315fd2bd60d681ab15aa06c451a800901b22bd405b8ccea6571c1c1a687a481a313ac0685329865e0c9c0fb532785ce0b62992c43103990bce12f82f2a3b7179430691daa647167c2814a2f948a048c51753218972289a98fc2a509c61baa2b1c65b0caa1cbc39a8389065e0fb22afc5630c62157a98ec481090a23d298dc3290552079411f4c4ba2b6312a98cc61f033d4c5e8b389410e954c56384931523360b2a98ac709076249f40ce86130a1d48fe2cf850090bb128442e42678aba1c2491f426584ca099c1f6531389fe446688c8402a6230a9c1f651b78cee46da987c4c908f14c3640e804aa61705e40b153098436008c01a86630ce233cc0ea90f3260f07dc1d79305864e0172981c26104954c063f883eca5ff0ee430f819ca5fb17a43e652fb85da073a97cc18502394bce12d92f2a5ef092c126825f04b64bd614183eca5e7097c338821d0cc6090c67981f300120e9c0ea832707d934761308d1ca5db13a497652f18cc64bbe33791b68217199c08552ed8d9e262c37a4d1d9a3a0922502c5f31409034615580d102054bae2178400a5d308bc3bb86a4a5cf146c41352e58f121e3c50e52e3883a140a970c6110f3e1f9296fc3b7075a09328e0c3af23814b763d392db8f561be43e752cb806219a49654a05a46628143e652d987661f9296bd2bb08f14b5636c92d38dc24b2615686f4a57f183432585790aee2ab295dc0310cd24aea946c60d251926e605d80b913713476145824b0052098468e92bf2592075a6fdcdfb0f814b4600492cb849609240e981d7258e0df496552cf8b124672964c37d259130b600280030c9a12246168404a59b092c12492cb87524b2615483eca58f075c19781d2a58b0bb4961c023045a0752960c43908014afe13080291a3a0cbc0eb52bd8c2a158295dcda5099247e423d52b986be143495bc5770ac126763d78792931f263c4d086bb13394ad6011821b25550a4601b8675052207e2411c82300954ace3d792b193c626dc04489a0a55f00b40e752ad8bda192a955c1d3070a0752511c25f049528161c1824a895f097c12444ab895e18ec25549df93be28144ec86bb1411277e4ef86bd0d72278a4efc9df0d7e288a954c75f0ec615ec3c04823904622ea953c43108014a962be919ca54719d40fc5283850a00dc33a92830a414a8613c8248a53f) (q (ReplayFast.packedGroup 6 0x48060d581ad0f1e1e249005347835606b43c391fda3fa2dda9a2c1b1035a0f741f382690056029265dcd4b19a612346ac472586161c0c163870306161f7c9a286750ebe48a48c2833319764d1c3d183590c1a4d2c9a487250cba0fc400683f30b8a07e431f934d84fe0fb29a5c60d066615ec33a81f703e6002413f855b07da14149364cbb8cea1f7c1858703268e0d649a2875f0e464d240f9827f07da18fc65d53498cea0c2c38187df0ebe46142bd8781268e0d649a282910d221fd4110865d24460fb48ff83f10c9213329a3c30b0e060b2a9a2c34d26560e241625343864e0c3a9a0c6d70f554cfe95f88c708454cf6153826886970d2c164533b8692092a99cc85302ad2c162178b04a66f15b4386876ea66b17ac0c25333a4821f92998c3330e4e1e02083c2b1020d4cb603b8006a57f06d40034bd780f62f5a35ac6b50e354736991859f23994aee23d84e589ca4622953c025082949fe4808864a4d319a429988daa4b7005c953499786c200b417382c30592194c31e824b03aa0a9c1d7825f132d482e28881209b5b0d84125461f8c3e1f9268ac5e7154a13b495f440d87e2103267ac28904f60fb2672c2c9064e0b2a60cc33d04952eee23a92ba919b0e9c0eb927f11992bfe2728705243a1c141af925b0a192ab6200845908452a961f78aac94a7007c87149678cde30d201fc03f12cd260612a8bba807f294c01f8475036206b457f898094a7132401f4847836206ac4c445598ab201c403b8cd28ab3333c0398cfe807f2f2401f40b58fbe488a059c2e9119900fe23c847f007e06c40d680010166348c0388cef09be36e49348dad080902ce0d881ad0166137c05a8aa4893309ac90540b5816606c40d684df016902ce23c847f09320f8c1ee83e707aa16342ac884700e2294c0598ce494a701c423c847f0932163405992a319e902ce0d881ad141a02ca423c6450c6e192431f8d15254634ba2acc47908fe00fc3228637036206b4324863f035e156433384b10166345455f8d051832028c1278caf03f6080c1058d0d194a00d403240b3807e19241f386f500ee02cc5298dbd1bc6211a529c4790c7e1924258847f035a06bc0009269080a14445295269916e444c24c858d0a0236b628881ad035e294e013811a8ab3260423c847f007e191431b81b1035a192431f81af141a156468a8d0514a62afc60c8caf03f6082c6528ded00c9306631f86490c6e191468a8429087230646524abf8c7e192431b86451a2a01f400f8453194a10e40584a53836206b41278abe8ab302cc0d881ad141a00fc32483e70dea11e423f80010ab235fc6de8a53080222cc86c90f71bc6368a529cdbd085210e460c8cc28ab302cc03b81b1035a283401f864907ce1bd423c847f1bc6211c93486a90ab236b42e08d428ab300fc1f183e70c921bd46f1823900ee12642ac8a52a4d300140008b35920643a4975455987e213e43228637036206ac2e092211abe34f42ac82030a962cd2529c6a9016606c41ee863f00021f346c590f7040621bc52991030d6a06f2423cd731a8e363c2e08203108e372a6f1c675050e1b7260cc1b1035e007c6f68066807f19b41f8803f16b7197c8d740b580e202d2552cccf00e62a9201fc1b10356306401f826b01be26069968ccf016b01dc4c0403f8b1a12645ad8c19036206ac6f19269007e00dc06d403f8c8a18dc24c84f90aba16342a69137265a327c66780b5007d4cb60398071154949a60d881af006a089c9344de3836206bc6f18a990a9a140c47090df21b21094214806d03f6077c66e80711a19378e2a683d507c60c3c27c86450c6e1564996850311c2437c86c93311b5233e46f190d4a66310940d88c5b19ba32b46f1804514c94cb627c86450c6e15641ea83e3061e06c42a6850311c2437c41d90d903be33746568de3084a2994021812e983311e423f81b1035a137c5e4932c96b711e423f83f1093213e432281ad0c7e06bc0c8866f0e0630d460c853f265a2d6c04f811aa65b4cb46978077130e356a996c63f0932191431b86490b1a4a8c68a807725cf261c6a352a380024b9a6f1c1b1035606b40d78de2816706c40d580bd018202cc5215159885207ec3514de3952201fc5174c198c9218fc61a84b0953306c40d59158893312644b38c19254601c45e48a98983312644b3807700e6333c5e4c1b103560a3426480de9533347c2de8cfe8933259c1f886450c6e0f8c0d881ab035a0f5426f8a0d26622f2400f80a5014611fc23a824f1bc616ec2de800f006a37b49968cff1ab235946a186a91532356c0c88d5f0ac20c3c2a982fd09323062996c967036206b426f8a0d17920fc400f8de3001e37b499887090b76028c12780a508fe01dc6948d370d522a6469792438cbe35726f6c645036219240d7844914aa01b26f4c1df1a85378e9988d1f00ee261c6a84bc99bc637a2529cbc9016a294a6f4d33112ce06c40d684df0c8a18dc324863f1a2a36dc03b85bd1a8d378e998864512ce06c40d684df0c92112c506807d2486347c6bd8de9197a01dc2188d510162170405280a31bea11fc12786a9231e4cb465788b51b3607ec105890b1bc61b1436386710dc61ebc350865f1bd9490e998864512ce06c40d684df0c92112c506807d0b76490c03b8d051a52329469b84310d5202c405280a308fe093c8c7932d195e) (ReplayFast.packedGroup 6 0x7a631f83dd035a0f2c59587cd0f9e1be438581ab15be0e5c0d88a3913621a5c32483e716520c942ba85990dea2c9c15284e30d4e1ee41b5836915e22bec395865d03d22bb4020867d0ee6254c174881504d201f407841e987c60f9c0e1823903d209323dcc1ad036228e41528575064a1fb438581ab15be068446288a312ae217c3b9867d15da1ee405b80b915ee1b5c59047b9835606b456f89b1024609cc5818af70f6b0f8c1f386d303ca254411c46a7835a0f2c595863f07ba4b6c3e64599835a18fc1ee87cd0f9e1be44d887ab0b2718dc1ea819126650f2e0d581ad15be0e5c0d88a390d2e1eb41b783cb16520c942ba85930f4e166433c86a7052e0a9457b86cd164d1a9e3d687a7064a1fac0d681b1147206ac56f81a1118a228c498885f17ea45dc59386cb0d9a2c8457b80b904e5166619285750b261fac0d681b11472068432483e70dea2c9c15284e3118a45dc4b787ad078216643df87671c0e176e37f87a88b3306b41f386490dea2c9c33d8b19036228e427185750fd606ac56f81a10d722c6c2cc818d0c59166632281ad0c92176c59184070891164e3f581ad036228e40d58adf078218dc0d0864907ce0f5470585930fca033430585990cf21bd459382a519e116660d581ad15be182c3f581b1147206842cc8b27054a138c46288ad12ae1ee43b94599835606b456f860b0fd606c451c81a10fb625dc4bd897d23da23143b982970f722bdc47e86cf09ae2c822c9c7eb035a06c451c83c10356068439d85930cf21dc44a5895723ba231414b82a515ee2c9c36687d70199164e39d83c11c161fac0d681b1147219140d581a10c9218fc1f386f51bfe2c9c152867b0d72231458c8b1b12fa255c3eb876f266e03343858b23080e14fc38182cb0eb21ef21e5c36f0fd61eb40d581ad15be0e5c0d88a390d2e0f0432283e3034219241f383cb0f4e03342c986f50efe1e04593873b0e160a943eb897512fa48f446287c1063a176c57d87271645164e1e08e0b035a06c451c81ab15be164c59386b90d762c6c5788599199a010c0208b190d362bb22ccc1b10c9218fc0d785990d4e1a6c221916100c91a9e0d883dd07ce06bc036806704621a9a2ccc033031234da2c9c1ad036228e40d7934b0d2a2bb420fc06d008233321e5c7ad0c8a18dc1f183d507961f943be86f90f510f2e0d581ad15be1a5c3a7812316050f0631b81ad07aa1e0c1e587e507821d3c3a6841f0b261a5c2cc8145164a04a4581459983562d7c0938b948b2706ac5b88c3d0252303220fc7830c7e0f743e681ab035e107c1e28593028e45122c9c1ab035a2b4c2b2c12315f9107e0d581ad0ac90f061e5863f07ba1e0c3e681ab035a107c1e0856582a205343c58ae487831e0c31b83d50fca1cec0d881ad152e0f042b287b5028e28cc27184d7161e1b2c5844565878a15d4192863f07ba1e0c3e68a930fd616642c981b1034206b432483e70aca23f433c89550dea1dbc3d988ad1516051c51982a5161d2a2e0d881ab147a0a945b943c18c7e0f743c187cd15260f1431b83d50fca1cec54583c0952f06ac0d68b75028e2c42549c1ab035a47f2545c1b1035a1ed40a383a114662bcc27186cd161d1ed60d881ab147a138c26b8b730d962daa1e2c1ab035a06bc5458147152d0f061e083bf078a16642c981ab034206b432483e70aea159447e867912aa24bc37a876f0f5e1ba45b98147161d107e3c1863707aa0f2c3f2873b0c7e0f743e681b10356068432483e7035e107c37a8a931c062dc45378c471566311462187eb06f60c942ba82a509c61ed40c588c49c0706c40d581a1067e0d0434b8145173e2e845238e0317392a4e0d881a1035a06bc5868b2b165228e45498b27067e0d04701c7eb064a15d415284e3118a1ed64ab89310ede1ebc374441f8f0618dc1ea83cb0fca1cec31f83dd0f9a06ac0d68679083e0cfc1a087b51c062ca40a28b9e9c071a5c39d81a10fda0c942ba877112a6255c4fa88c51c0615940c681b10356291c98f8297173a1b345a74e03836206ac5fa8145148e4c7c26b8b9d0d962e225fac1b1035a28e498f84d7164e1b2c59047b58c7e0f743c187cd035606b454f89b116561ec43da81911c052a7e0a285e317411a5e0d581ad035e2a7c0a28a928acb1fb41928575230e1dc220fc1b1035606840d681af16e229bc6238b0d156631143f585e3064a15d43b8895312aa27d498f8c430d9630e430484d711f90f2e31f83dd0f061f340d881ab035a19241f381af019a1fa4900934716e229bc6238b0d1566182c2f1841f054a0a8414b8c43177a2fd437a86970d321b3c6228c2f187215d402184e101720f2a20fc1ad161a18fc1ee87830f9a311c2f1837b03562dc430583a5035e2acc0d88a6f0fd2068432483e70aca0f3c462897d22fa1cec9a78c430dea107c6228695185e13842b988ac883f06b4586863f07ba1e0c3e68c470bc61e140d58b710c1606bc55981b114de1fa424a81a10aea23f427084d7083d4d3e0d088c5126206bc55981b114de19141f184e3263e22b433c85750efe31122b2c1ab16e2182c1d281af156606c453787e90c8a0f8c0d08321062e0c9418e8bbd181a3114603934b1886138c9a7877f26621cec3a88c3b22fa30f42b28bb2a69f19e434d86eb185e24bc2b988fca69719241f386970de94d2607788151019))))) (q (q (q (ReplayFast.packedGroup 6 0x36ea13ac3dd0c9218fc1f382690962198c0e184070d4108560d581b1147a06b456983dd07ce1c4c4798b5500fa09a40db81c316620104190821482ef06ac0d88a3d035a2b4c24a83dd0c7e28d45bb87cf0e421c8c5b68b55063a0dcc3dc817682df06c40d68149028e28cc13a8b0f09c60a940d5816f019a1fa40c585ff078a0f0432283e303420f7431f87db12f225ec4fa86eb0cf2107c3e68a930baa23f42ba8a97073a1e0220fc3dd0c7e4b721cec70b12ea48f44bd81a1035a17543e088fd06ea15bc57c8727161509d60d581ad02de03343f4818b036205240a38a33135617fc1e283c10c920f9c0d786f50cf205c43ed8a930f4e25dc4bd897d0baa382c8f68275152e4d2c34a841f15d109d60d881ad1466068419285750ee623f43dd84d7118a2c2414b86cf15e505be0c581b1035a05240a38a33135617fc1e0864507c606ac0d0864907ce05bc58786f50d9a1b24365817115e62c2406f839d15260a5c05b84d71a5234dc3f587df248234cc3be8d2f152e1da43b5911e82df062c0d68149028e26ac1e2816f0aca06c40d6814714662bcc05b84e3054a1fbc0a785ff078a12540d085750b1e23f4316888b125e206413a86eb01de19f409181e1007a20222c7c1ad135619140d881ab07ba192431f85d50ba2163c5898b0b0f9e05c41ce86d101be348c68f867b0a621124583416f829206c40d68147146626ac2ff83c50da61b5c58480b9073a05bc2b2ca970a4615920b7c57502dd0e760d689ab07ba18fc2ea85d116262c2c0f4c71d0f9d05be0d881ad1466138c15287ef0c8a068432488fd0c5a24bc40c86eb01de19e433d803b08a22c1a0a4c1ab035a05245b8816f188607a41d283a1019a1b345f941e9835a052458681ab16e227ec32483e702de310c37a817123620dec2f181af156607a46228575064a0e740d88a6f0782068431280cd0c161f6c4bd897d11fa231426b829718721b3c5f94625836229bc0d58b7103421b343658bf318720a5c30484d7115917763059108877f25343b9417187ba18fc3e692410f9d05be0d78149156607a46228575064a0e744fd81ad161a06c453781ab16e20f8c0d083dd0c7e0f9c15284e3077e46c43e687cf0df217740b8837306ee05bc6038be111361cac01d8041177a070c52c91b3048117760d5818b16e105c60c684e3054a22b41e781710eb606242b343bf831a0dec2f184e3054a15d4192818b115907a61ce814913f606bc55981ad161a06c453781ab16e20f0432283e303420f7431f869703d20c8418b831d177a3034603934b0a46310c06684e30c160efc3e7877d114246c439d8c2f0bc615cc8ef43bf835e2acc0d68b0d03562dc40d0870b0e4e1c8c61d91b10bba15bc6fd439d829227ec0d58b71078206b41ee86490c7e0f9c3f787e90fd6327462180cd23621bd4364923083d305241ce869703d206bc55981ad161a06c453781ab16e20f0432283e303420f7431f83e7079e47ec4a7875b109a189491e8879185e18a45de80410e5230ec1df87cf0f0246c433c86950bc61edc10a8c43036e138c35d80f117c201f4134462982920e7434b81e9036229bc1e0934b0c52138c621439d93f606ac5b881ad074a0e74066852318191a5e0d68149161a06ac5b883dd0c7e0dcc1bd8c070f6a46c2314c1af156606b458681b114de06ac5b8864503420f3c8fd923d0c4a30bc45083bf187617742b7818d1159189642685730f710efe38587212362178c3e041e9836229bc15082a5177a4d2c6214149878206c40d581a1035a1a5c0f4814506da272452381490c4218a4312856f0ad215cc2ba8b93172a2dec5cf83bf08320334353874f118a0a841528b370d322e723a7c64503560c8418e8b3716ae1c9c45046a78c8a0f8c0d5897d12de1f6439d877d0e161c843df44198c8a18dc1f183d50e9a1dfc999877c877f06ac4e481ad07260e645af8523019905260d581e9028a06c452389c906da1a5c0d081ad02922cdc02082a106420efc06686a7173a1fbc271859907262d7c2918b9f0cfa226c19082a1008206ac0d683dd07ce01f40448b3f027209a442581b710f610622ccc3210b311a9e0d881ab148e068436586cd1712037c5a784d7105a0e546499348877f1a5c19081b103560514523836d03421fa41cc8598829306ac0f481450362291c4e48697078206840d683dd0c7e1a9c0a483bf062e0c9418e8b5f173e2d5c9a58b9d09c6148c066874f0e761d445ca86030fb225ec47e8a9f0f6b1c8c3e7474f835605140d88a4706da19141f187c50efe32cc54f8ba10cf21c2c3e0896b13ea4c7a291c6450c6e0f8c1ea874f0efe4ccc659414983d205140d589c902920f040d68523072a0e4c1cc8b4f16be03343668b9d0f6a2e8436b87d70c6e0f543f288158e0e1ea23ebc4950fbe382c35786b9231243bc6ee47b587ba18fc3e687cf0b261ed2291c1e9028a1a9c0d881ab148e0f040d081ad07ba18fc2918297054a2d3c5ce86990d9e1b345bd8b89019a4b7427086070f9a1f6c54f8bb28f7f1f045d0452383d205140d086a706da228c8c087be82ef04e40bb8523007a321a3dfc1e906da0f041a246998c920f9c34c86f48f73010c09c46a783561fbc3f68b9d26962e7a0f1c1ad035e078a1e5c54d0a0507a60d683dd0c7e06bc1e58b2b0f9e07a439187210239166602082a117d9) (q (ReplayFast.packedGroup 6 0x6bc0a8815313962e2c5d386d101aa1f3a0a9c1ab0c920f9c37a86cb138605c45c741518fbe06ac0d68167192a19141f181b1034206bc3d685e306f61ea437c877d02a61b2c5b58a9b148605445c6415386f6178c0d881ab034206bc5508b7314922e940a8c395052e0c948e283ce829300f40d581ad02ce0f7431f814925ba12cc0d881ab0c920f9c0a886f50d9a037c67f8153149602ec5a94153836206ac1ee863f0f9e054c05d898d02e1054e4dd924082a312cc0d881ab149205445a8814d81be05320a8c63f07ba06ac5d387cf139606bc0d686d301a905263d68814819b06b40d881ab146200f40b383dd0c7e033457287cd083e052436986d1159a037c56c814d817633fa0a4c63f07ba1f3c0d681ab134a06bc06ac215073903360d581ad15be2b4c0b3803d0f5a1e2c40a8d64807b19141f181b1035606840d683dd0c7e06bc1e0814901aa05440a68a89146205bc57087ef054a138c0bb803d019a107c1cc87cd0fb62b944ba897923ba17541b7923d13ea22a43e086eb0aea1c2c33c878115c500f60bb81ad029203540a881b103560534518816f15c2138c3f789a503420f7431f83bd077e00f498f892f03d223f201ec14901aa05440a683bd02ee06b40d881ab146205bc57084e3054a1fbc0d78a8902a60f0432283e303420f7431f83e70cf200f439d87df0f9a382c57285d506de1aec45588f511fa2cfc91e91ed0f821c2c3c08ae3064a19f491d83cf15922b3c1c981c315a20c2c11c403d8cf20efc1de81ad035626940d78a890c8a18dc1f183dd0c7e0f543f2877f15c60c9433d8ad5007a0f140f4c5d50ba22b940f48ada878b0ef40d681b1035628c427187ef035e2a240d08c9b11e900f60d681b1035628c427187ef035e2a2424a864503420f74324863f007600f4229880b01d21f3c57285d506de193c45586af247a1f0a1dfc1ad036206ac518864507c619b433a86730da61b443bf8acd01be2b6457180bb1a66348c686867b0cfa07321dec1ad035626940d78a890ad215d456e841915c50e7638e811c82ef06b40a480d5029a05440d585fb15b217f406689a507ba18fc368817706de0da45728acf0f9e0856395871e82ef03540a48151029a06ac0d685fd019a17ec56c86d7159a0e540d78a89134a17e456e841915c60c9431081b1146205bc57084e3054a1fbc32281a10c9245dc1e786790cf6213456a8451007604e20b7c14901aa05340a881ab035a05bc2fe85fb019a1b2c56c416f829203540a8814d02ee05bc0d581ad134a19241f386f502e22b941b785d50fd606c451881af15120f0432283e3034223f4316896d109e1f04385821515aa010c13a8ae326961df403685db199909d60d581af035a2a241928138842b05dc0d581ad036228c40d78a89042a1a645718ac9064a010409c4177835606bc0d68a890ae615d456a821515c505be06a81ab029205440a681ad134a19241f386f502e22b941b787eb036228c40d78a890782068431184d709c22b6456a86cb0d9e08540668acd15c60e6414b832519e103560a483c1036206ac0d081ad07ba192431f83e7078a05bc4df8ad3147a15940bb8a97064a035431184e309ae13845b98b6b16ce1b2c3678687019a2d1c54983a3052e0dec67840d582920f140bb8a970aea0c942b281ab035a05bc56985d7036228f40d080d5019a17f4316884f04ea1ee41df8b6700821a64598427582920f140bb8a970aea06840d581ad02de2b4c2eb856501aa03342fe88fd125e25b44bd81b1147a0f041ee863f16e64c7c20f87db0faa1f341de87670f822a4a06ac56502920f140bb8a970aea06ac0d6816f15a6175c0d0839d0c5a213c40c88fd12aa0c940d88a3d137e19241f3856f16d609d437a86cd0cf205c45a3877315260a5c05d870d0f7203b45b680d516cd09d60d5816f0aca05241e28177152e15d40d68ad30bae06841ce862d109e0c940d88a3d0c8a192413a456f8aca05241e28177152e15d40d581ad02de2b4c2eb81a1073a18b44278325036228f432286490d9609d613a87b916ce0efc01d8450877f213c09c439d829206ac0b785fb16d60c8636b824c84eb19e40b781ab16e605241e28177152e15d419281ad15a6175c0d88a3d137e0f043368171263e2a4c497892706f6043491e83bf0f6e1c3438786b90d762db45aa8b6904ea2cfa0bbc565035605bc4df8149035a0c841ce81770bf217f45b78419019915960d5816f137e06b41ee86490c7e0f9c3f787e90fd62dcc0668b770dea164c3e7439d835605bc0d68ad3137e05241e2864507c615bc2b4857316da2dbc5b38419019a085454580d5073a1dfc3c093310ea21c845aa8b5915260dd418e839f12210e7610a8a8b03562dcc19081b1147a19e434d8b31008203c43ad892f0dd503560d581b1147a06b456986490c7e01f404580d516d1085632483e704290c860d581b1147a19241f384e309c22dcc5b382158d2a1bd20bbc149035606b40b78ad30bae06c451e83c5034219241f388fd115618b44b6887d22f24794427817716e61bd49a5869516622d9c19087b882ef05240d581ad02de2b4c0a585d7036228f41e283c10c8a0f8c1ee86490c7e1b8c15281770e161f3c3c0877d152619e433787b70d721aec5b48b3f042a2db413a8b55063a35f43dc807d01aa2d9a13ac1ab035a2b4c1bd827500fa) (ReplayFast.packedGroup 6 0xe762f487ca864b069c18e91fa84eb0da4189880c8343194424d84170293139c23c414387ba18fc3e7410d807a06ac0d68adf021a0c940d581ad077a0e7457287eb0baa06c45188ad909ae06842fd862d109e05245718275035606bc0d68a89036228c44d2803b0082010c5648ad50c8a0f8c32483e70286090411f84530cd2469a0a4c1ab035e06b454489a5029104360d581ad15be00f41ce8ae50baa06bc54489a5064a043457181498a4610640a44325835606b40d78a890c6e0f543ce87e50ea61d540a4cadd024e2b42086c1ab035a00f456f839d15ca04341de81b114621b2c57084e3054a1bac0d087ef125e23f42fc8add0da2269432e81490e760c92086c1ab035a2b7c01e839d15ca1b444d2865d02921cec3658ae10fde0ef40d88a3103420f74324863f07ce19e433d867d15aa2b241928add0bf2044c35d86b915962b5c0e382690812043425343258c8a18dc2b04149835a06c40d58a310d962b8427182a5077a06bc544814906490e761ee863f0f321f32192d1bd068d05260d681b1035628c43658ae109c60ef432286490cf219ec33e8ad515920c944a989f502921ae44388ad6864b06ac0d781ad15120c9499b923b0ede2b6c567870b0816072c3354347864a1dc20a4c1ad036206ac51886cb02922b82190c28d01bd085637b918c83d3240c0bac8fb0e3505ce0d881ad14ae022c578416f8cda30d20b3c1b103562e2454080b717f90536264918882930a943744113854a138c49640d58dfa0bac16440b19a8e191432490d7089602c2066c23103a500f6340811302de06ac0d68167007a356406a8d4b0d56053406681b103d234f45068cd300ea05cc10a8d650f521eb43638919123e436446b847108de052451b8a6d0bae0e5c0ba4149896606ac05c814919fe190c6f44215835606b40b3803d022603540a68d4b07c60f741f383d5042a0fcc501859b1a8908560d581ad02ce00f406a814d03d234f46ac8d4b0d5612546448783022605bc0d581ad02ce00f406a814d1ab218dc1ea87af073a356c3f28667231905ce01e81ab035a059c06a8d4b03622834669807502263564355814d019a18dc1ee863f005a0c8410a8a3714da29e42eb836d02e60e5c42d9181024604941a38a6314ee1e0c3c7878b246e1f345434321822606ac0d68167007a03540a680cd035e2ac455c8a8f072e175c190817586da05d2190c3dd0c7e06bc3c1878b0f9a2aea10ac1fb036206bc0208ca900ca00cc67f8125182d07a6089816f035606b40b3803d1ab203546a586ab029a033464a81b103420f7431f81af036e07a43e78d5b0f5235943d786c718662c7453d8abb17ce247c490839706da4d1445c886d1a8e463c6f985730b3107a60db811302de06ac0d68167007a03540a681e90f52359410a8d47268a2f945f3878b17bd085601e81ab035a059c0b781e90f5235940898d5901aa352c355814d042a0c84363839d91961e1c3c48c30864306ac0d68167007a356406a8d4b0d5605340b781e9042a1b1437187a9092a18dc1ea87e510c60c821bdc65f0eea1a72190c6731be607ec11c8d5517b6080c6548d43050e375a11cc65f0eea1a7a10ac01d036206bc48f8921117221b466084011be60704288842903f60b3403687371952197c21c8d5483d306dc08981ab035a059c01e8d5901aa352c355814d035e1eb4363891f124222e443681e91a8e00746608af5038107a69a2824a822718fc06a8649094e07a4256802b035a06bc08941e9835a192431f80d5095a129c01581b10146093c0d58167007a35640b78d4b0d5605341ee81af0f9e356c3d48d650f5e1b1c48e890f24da14448fb811882df1c1c0b74177a51611c20bac347238a227a0b7c1ab035a059c01e8d650dfa356c0d581ad02ce00f46ac80d5029a12540a9c68102a1035623d847f0496093c126918907e206ac0d68167007a356424a86d70daa0a1c20f8d431aca035432e81511ab6199c332865f1a7a351c6aa82031bb505463548a8c81ab1aa424a86fd151a356a066c0d5019a0c848c440cd835606b40b3803d029a1a04066414d9a9635640d881ad08fe32ec24380a9141a4d146a340cd835606b40b3803d019a35646a586ab0f5a125464440cd902a0332086c645036206b432484df0891035620f80cd835606b40b3803d1aca356406687af1ab6035435c86370c9218fc1ea8861029a2dc44df8b69168e1e1c0868b78829b18dc0d586490c7e0f543c5878913922e145a78ba3021b1f9436986d70dee19743329189094d03360d581ad02ce00f46ac8d650d5218fc1ee87cd01aa033464a863707c60f9c1ea8ba116ee175c3c7836d175a1f940a6810d072a0e4c5a98b630dae1d643de91891a8a166c6a5410d835606c452582a5092a06841e7810d02ea02240458c88829b06bc0d58aa3139e0c5c1928b630a462eaa0a4c26b036206ac259814c81ab00f40d581ad02ce06c41ee863f01aa1f346b2814902a22e845bb8a4b0f1e2eb436686cb02a605345a9415187ce19240d5863f07ba03543e6803d035a059c6b281490dea356431b83d50f5e356c0b78b71137e1e1c0a88b7882df18dc0d583d50f161e244e48ba302a306443f2414996e62e743c58ba681ab06ac0a4841f01aa1b3436b8b8a81ab107c0a481ab01aa2d2c3658b5081ab107c0a480cd007a06ac0d683dd0c7e))) (q (ReplayFast.packedGroup 6 0x252c4b6d15b11ce23724a5c2fd10ea251c62d81e10e921d2c0fe81ff0ee60e8c4a5896b90be09ca46ec427109b12cc86d478b8a22194c7a6851b1e8e1776013896b0a1515166e48402897b00740d984bd1f0a3dfc3db8f670a8a3dc446e864f0d521da47c345458f6e1e2c7b344bd92da12f42a2898d0bba22a442687691edd21363db8f610ed30d8c2e545dd8366193c458880f22b6194c16382f721aa09ac2a98651084e315c98b45458a8a25d42ee8f6f0aa600743aa88751276251c3b4476ba49a10923b4cd271a56194c17e8c5b0e921d2c0f083a30ed61f440fe87d51f061e14139871b10be0b3c45145dd8aa61aa400e875510ea251c098c65105fa316c3a4874b03c209ac1d187690ed61f4410081fd04e61b844458889096621344bc913d02721774461883f026123762a987548a8b34cc7c08f730a8a1aa44a98f888a8b34cc00e81b30ca6193c38f875508fe150423d84790a16169c2d784bf0a52192a25ec7d7131a152c25e85451eca182600e81b309fe117446f90e921f1151625e88a90f061edc68d8d170a960bf427f88e111be437c41d894121d2151467d842718d21d2c87c842b0c1217742498bb2897b152c0d991050c9e1c7c889915b09fa151467d84270ba610ac22b85fb097a346c68b88dc931b3da43db8f8092f708045ec81df12ef093c8b7496d9e9e3d2c68687b71e8a25b47a389770d52254c7a849778f6e3d144bac1b30c9e1c7c8ad897388fe11e44b7c4b3227925b63db8f450f1700742a5878a92a3050c4a88f3c8adf10bc2b749519e663cfc3298f3b12a23ce44ab85111ad2009c4b5c11f0a1a15f4306856092af06d44ab8f370d56121c32788b919820ffc0008393083a20224abcd050aa620243548f4112a716ec9128aff2311202617e81b50ca2193c458931722b6203c3e884271012316a3aad15b11721d524a8cf330ca2146c2a584ff11c2437c86c8941129b109c2598ca092631d94321492f803a06cc38f91cf222924b68cc81de923b466427f49199ece1edc7bf48b78b3a01ec87d489f88be14023dfc36105911ee663c84708f3b2cb4201414387ea19ac3ce889f028624623dbc6ab090e1c7a0a1c6530f6a050c2888863058e1ee48f841438f6a1edc3df814311511efe329871f090e3dbc69487be8f6f1ed448e8f608d67249c35986b5880a22ec45b886d121e1ad40e046b38d6e1acc0e087b70e35249e00e81b3220a22c438f890f10da1c6c35f81c0923b346432987be828720540a149198ca63ccc79b8f391e7606d435584870c9e22e492d8e2f003e244424385110a1a04842c6817921fe01ec78f4911836a1aac32788b91162203c2438d050ca6194466083ff000210a487f83930b1a12cc64b850d0a1e14a42ab864b0dde1b6436e874d04d634b435248f3a57e22c244fc89f102a1ed40a1445d88ba11843944869803a1adc35981c11a6a1ede487886882871f7c32983630f6e050c3d247b7a2fe0d8c14587b7058923967998f37036a3cec466c6ab090e193c45c840507fe00041c9841d1895227e44f8f4d1ece3cf47c381b50b361ab445084871efd232e13590f69143193c46b88b9220a444c23592e3231d227e450889e918b10bc6fe48a18a3622a400e81b30c9e22e42019105222643f445048a991521ab43548f6491533dac3558f82914306cc327915b2295227e28d8f331e6e3d040da88718b361ab488a4863835e06b408e48619eea1aa47b7485b8ca6194436c868b0ebd212e3e88790905b10c410091ee902b098c942480989661fd613586e08fe7128c32547d991ce07223ebc01d0f1d1f562dd9225094632fa3e2c119234a04823e0c8e9247d1eee2c687d68f3b194c3da879d036a1f043dd87d50f8a341468f8d290d5200743298a850fb200fc66247d9803a2a1438f803f0faf11fc23d47d59eea34dc3df47bb8f761f043eb87d48f771ed4329851b1a5e1eea3ebc7c109f20fd43e2863f0c6e19144c38cff0b8e14fc2ad854d0b3e31d23e2c7b50ca61eee3dd87c48fab3d047c3854d003a1f2e28d878a8f8b1ed4329824d04960b1414582630f6d1f06329874f8fbe0d8c3d2874f04951e763298f331a1a1e747a387bf8b961eee16387b986aa0d243dbc30307d91ed612e87a784fa09223cec01d1e9a1e6628d878f8a9a1e2e27f88e111be437c8748755880a1d4e90984268e9f1eac2f48bd08e532394280472780f225ca089c1a902251c8603c932087271aac6204275872609d238fc01d23851c760158abe8dd70fbc68a46d18cce2332364c027242d1a9e0d98c5c8d3701e460b43cf8df60f3a34cc27913151a5e27a9294868f15d41a3437b8cde0dea11cc66f04711a5601b8bdc8d0f1994017853d23e908f6384850e847708f41f0823a8d03009c5bf4291a5060a4233ec663132919ee37f91848c871bfc92b46298dfa492a312c287251d188e38491a88c430cdc3fa461f8b024cc21dcc3b90c3d17fe1dc93188bf325fc98445e3867248aa2edc4f521e1175e1d692e08bab1c2416545cd8cd236922e5c709059116662fb87f28b271d04342458f88fe11e22b7c51b0ad333ec2a58c088acb16342a0850e8a47005c21c8402842f07dc0fc8219042e4bd2229c4eb0205107e1c684198bde1f32204c42f231d0f3e298850a878b0d2467a43c18b9a18bc2e543bf8aa610921dec6fd0e69) (q (ReplayFast.packedGroup 6 0x1acc3c78f6e870b0e141be824a86831954013800f059a194c16e86b31a5228cc12681ed0595084e79c8655004e003c01a8e2f03d3072400b8431223104c60a186b503d204c4166839f036a084c6978f3d1ece0074404834084270e7c09883bb04261f5c40a88671a5220b2433c8150d563464416c7b5124d1f5e1dd8213003a06d4166890322060704127825186c6092a109c01d0a3e14740da86530a2214342c6850b0a820b344548903220a22c4327910312c2203c8ad81c1037e109412781fd03fe10ac21388a90496092419e826b21aa094469b82128f671ebc3ca43bb836a194c288850d0b1a142c2a08f370776368478f807b11063cea1ddcf371a0a06d47a086ad0c9e456c2128f3b07ee084c1278150873f04c47998f451e9600740d98d0d059a1aac1a0c903220607041278213a43e1ed4125837d0d7d054e0e086c71216219a098c6530a22142c2a0850d0b1a16ec0a9801d0366194c288850d0b76142c3068541059a0fd433581311e9a34bc7bf8f870d52240c458864f2206203c8ad81c1084e093c259847904921fcc135855518b63e12098c6790ca6144428685bb0b4e16f4285860d0b1a0b3428e851f042604c41a086a91a52009c4dd87b50c9615f4540811b070e0b741f692df06aa470414583ba8683194c28685bb0b4e16f4285860d0a8234dc01389bb0f6a192c2aa857d1f12046c4d58387084e12cc16e847907da229c90f4131859a194c285850d0b1a18342de85bb0cf2084c00e81b30a82240c88288b10c9e440c4a28961101e456c0e081bf084e1094127829b03fe10ac25984790496092419e826b21aa04c4128c7970f2a1ebc3f48607073e1ecc69388ac8263150469b87f30aaa04c47c44213803a06cc2a08d0b1a1e3d2c7908f510d521ebc48191050c9e440c47d896122b607040df87170f2a1094129825106460d04218821282a73ccc79e8f411e7606d435487af220a193c4b0915b0f2a109419e83f702a507a635a814303d21f5c1668919114220b453c86b31c76244445487b5102a249e16e836322fe0fb41d785d492231acc7b2801d03661c7c481847f2206070412781b31162007c00e80ab12a205e479547d79e663cdc1fa866b1e76255c4888f3e83d307a435a46bf85ba0fb20f4c143059a07a400e81b30fae34bc7bf89531f0e1aa438f8903220a440c48b896103821af435f91728faf050c16686b31a521ed416e82e307da0d548e085d48d67007435941e99e763ccc0da8d051e7a254c7a086a90f5e07a235ac1430fae1ad2472c7f708451f5e4e787d71a3e194c4728a9f10c1239617182dd1a3e00740d982cd1206440c0e0824f0492487c434c27d07d91f5e4e589cf003a146c3eb48638ca6194451c47d79a5e06cc1668653153e3e1c3548903220a440c88981c1049e36b42a693231e591ad60a187d711ca218c48c82cd0c131ad430447d782860b3432989bf0fae347c7b78f7114f62a7c7ba46b5803a249c43486b4937f3ce479d8f33036a341432989bf0d523d0454fc2dd06c645fc12582cb125f0ebc02e46099eca24bc2a6860891cb239479c4755886247ba0f1ce1321f1050e0a181e30ea92a6e0c180aa951b10c464341e383c6194c1638a8d05912a5e3208560952b129c90d4a93874e0fb23f9c49d0fe51d563aa8a93028528ce1aa8a329527009c53786530b960b1c546c301060e28ca545d18925764962544c7df0f452a1e01a81f69503184c0cc4a7b8d52249a53ccd190f6e34a253bc3b5033d29be0d781ad023129b6155810494c70bdc0f94a578dde13b43524a4b8bd21f1a524c287253928ce1a4934d0692092412e83ec93f71f443c94755828627ec5248863004e1d5451e88608eab00740d9864f11721d542018553086228ca524c14313f61f5c0d989bf147a22a2521ca95080528f6143917e8f771eec2804a398fbe1d7a51bc59d08e128d632986510ec21d7c2be86170ab528ce32a86531406003c01a8e3e94070c2c16349fb93f6233679b8f390a9a13fc46f90e91e7623340018cc093f73ce41fa86510f1e005c1438e2f252219aa4fac2872521273e79e851b1e7127260d988b110da27224e5cf6f0a363dfa4e4c20117b225dc41b49c38a962cba4dfc54d165d26962f285ed08f511ae243846a932b080c3c5498d92a223a449c495180f6001a4a5c2031a7122867a287b71e95218e7b087b71edd1e2e17e81e11a221b9a2eec201097b43646bc414392a2050c25e878b1142218c2ee894a90131aac7bf45dd8aa6144432985dd10112536013811e90133d8440486ab1edd218e45085111296218c2a981b3129a3dc43298f7f0d523e1c2dd850c929b1944882864f116225148ad880f1299218e450894b0aa61444450894b134a00744c68863117a230c4639103128a203c4ca49bb897e127423c499585fa1d2462d871104d647a40e0486390c6109c21284b30862354c8c484790b5e16ec24e864b13761aa44ca8e3a93772654720498d934a3dbc43086a9131926c645e8424931b218c4d58427084a12cc218898d1c6d26ae46188c7128a203c098498d804e354c8c484790b6a12744c6864a934b154c4044995804e263609e811e9297144432985dd1ee5228628d85131f0a152c4a58f671efe00740d984870d562284327915b10161194213494b87ea252a4bac58d226d252e33586790a96) (ReplayFast.packedGroup 6 0x1bdc3ba872e9b531aa43d94da58e0619bc1eb4be989662fa25c8c18917210ff62ce807b222a0ff48774d9f901e2bfa6bec54b2645356e2e3847a9a6b43648818afe9a5f153c3c54d2d836a06cc7f64d2b836a06cc7c54d2780e63ad268dc34f0495345e0c491cc9a2b44c427f4cf383f6367a678c0171cc523be1799300911f23bc4474cc583f6078265fc4891dcd0ff61fe8a84997708740e94cafa0061ab480b4cad80f601dc7b04ca18312056a63cc59d18f228da64ec127009931167e080791e592c261668b090e69107e3ba841f1889326e28d91149487167c5214c958b3a4112649c51b247d31d66f781bc96cf09448bf824f04d62d9a57fc20315fd2fd603b818918ea2012587c07703122fd4402491d859a2c3a3edcc5b0a9e2472139cda91a3a3baa0c6c54f18d2316c17e93230e96062c0c4818d03c21f6c14a8979111209ca594c01b16512fbe3b28bee98eb20fc0994c5d9a1a34747554c59995a347470d4c4180ea3af24bfc97f1881312e03c80751d55311e37b8c458eea1cd2621c2610ffd2d7e00d8b5e883f107c3984c41a56a377c10d90f303ee075415383af26520fb261eccf3043a075498381d298774ca402e4c399b2a34747704c378312201a61ac7370e5e0ccc9224b11836a2c42619c4c9051a48d406e4c31836a44aa617c01b1da9305e7bb865f1efd03161278089049209ac0624c0d82623ada44fc0011172239c44f84049813170423d497792ee37ca603c1311d692ffe0398eae8e571cac3d24bfd871a1e92449c59d11252fd642a815a97e7239c4a347bb8f7610125f6c6ab17d928de03d8a3697db121c4ae4819865a1e021d5c3ab033503c614b80f1103218b24adc54d12b52f9e25c8c59126511962a68a850c9e456c473914b08ca140a5f2c35d04992f863298cbe97bf3d343328f42960f2c1c3328661217d2f7619e926297af12cc0704bbd8a9a24e24d3c227134d2ece25c806e975b12e45eb4ba99752426c330906a9753197c3329066974f2ea43318ba697532ea47c94bab8a362cba5c6cb8d0cc6199c84d4ba98cbe3e5a5d3c6671fa52e8e2178a3897432e8c5d04ba5a0a2197c82c4ba38cc6199c85f4ba1a042197c80c4a25944a28e25cfd0990cbe42825cec54d186d257603d859d12ba146c8ca4b93803a006c7694b8fa2b628e25c6d0090cbe40125c5cfc10cbe3ef25c4ced90cd23bd25b6cb6d1f292dfe33386651f192c860c48b2096f701dc7614b7996f2404c334907496f3199c3328ff696ef199477a4b758c3a066a5b9c65f21852dc67e8865f1fb12dbe3ef87aa96db19a47d94b6b80e23c7a5b4cf970cd23ed25b3c20322ae43da5b1c51b03912d7e24b912c96b301cc0034b5794722d5689981c896a710bc5a8c54d1697146c6054b47856609a223ecab5051a132423e4b3f8cce3b6259bc2b30de92cc61438dde9657125c9754b2980e6202a477c8ef0b492c9e8c98422964716ec8c4423f847e073a590c55302652c7643a90d4963717048c44b1984022c4e6f781be95c710c45714b1180ee2a12587c7ad02a52c3623f920d08452c2e21788c711761026211921308112bc62e08af095f301dc8a5818915f12c263b28684960f420c32f907a9607080c435887515ff06f44bb90f695fb08b497d4afb885e28e44619113117a43a42a6840108fe2ea423d4af9a322031a57bc7df0db52bd616681be827304b4099831702712bce46388e911b92bc6088836726812bb62a6913514712ba62548651050a0f9434a92810a412b8e6e4925a95c310bc72f4adf83ea07e419482409487146c5214adb8872082c6574ad98b1a12cc53f4ad58a6e2b4e22092a695a3082c21b8a79117a28e24c6c54d13192b3e218851b14f52b3621884228e53167403d8728959315342ce9136916b455445a4abf885e37242044abb8406082c7354ab38ca21f7c96980b495630a341244aa38a9a4372550d1290a452a7e8c484790b1a11fc41349758a9a44fc25084b312ea11ea54ac363156929ee201924d147129e6217910321d223e46f984090d7a1a0a51cc54d084928ce7a586a91ea1273e1aa83ec9397098c99d49bf815603ec25349ab8c5e18e42ad495787da47fc322855a926f183c6d549278dde1a9248cc17902352446355922e919b19448d548a18ca60d541658867875e09320f5d18908f218342f385c68287028c5ff80aa8263050c0f58130905b0ccc3c046b586624a920f5c1eb0a22009c93686b4901310e410591ee8c1306b40d880a2868305b40ac41eb868207ac1fa8655004e003c01a86c90c120b74519927b0ba9182632481ad15290d06304801d036607ac32a8027001e00d41a08d2f1efe38f44a984311f0e100c354922e86830d0430447d7898a1f92304c3f50cd607ac1668f3d1a0a3cec4a98f410f5e1aa438d893b126e23ec45c890b12be240c00184030c1210a48b9822506661b8c352478f904221aa0f5c1eb1a3e1ad616e86098ca628cc12582cb049a0c1c02e43bb88f2183c2e341eb83d6009c4e589cf003a06cc16686550a36153400780351c7a10c421288bd21be440c874916703821adc92d4213844a07ca0f5c213059a23340f583bb1ee107ae00e86091ece3dfc0f58cc087771acc7b7439f861607ca109c65504263cf47b8801d004e072446f90e90806003c21880351c79084e1668213003a)))) (q (q (ReplayFast.packedGroup 6 0xa6414b8a19033e266a082c9e704ae03b424a81b3036a04144cd8377138e02dc136888710f2225c084834906aa0fb4188821113e60ca419589d5134601041064211862206d417f812902461cec50989a30672286c39f8a210c2e47f2084c9e7036a095c082899b06ee271c05b826d110a227442f81a901da45fc24a89f904b226bc1088599143a1fac1b788a3062204241f6421187160912084c9e704ae0ddc4e381b5020a266c05b826d110a22744fc8259135e222442f81a922fe08444f989f90b3228743f5836f04ea228c4f683170212268a108c9f913ce095c082899b06ee271c05b816b22fe06d41d9830714423c847a8814504224b921bbc26f04990dae1e8819684df0d848cd425787460e541d08a2113f2271c1b092fe820b279c0da810504dd067e076917f130a06cc0da84f50d2e040c37a866d253a09245ad82611fde1f247f98d2d0f5e2872082d17f10be24940768249033e040c04e809904c2098c500847b135e041450c825706470d840b44105820a06cc0da86970dea34b47f38689090e3f9212bc85f124a221444e84950fde136c37486b9143a1f243e6862f0332271c12b89cf13f209660a2836d0685095e0d2831105be228c1b989ec833f18ec26784f109ea280450c86e90d7248cc50e40ed87a60a4c1ed827d01da266c15c82b1056a18144ea819f032e271a0cfc60513ba279c0d981b503460e841378885033e220403e825704a20de41bb8a1d042316644d7419f94321fbc4ee81b3110a217c440819f135e0ddc451825704b20c6c191808f0d7627b450d8a01143a1c8c486419f93ba06cc0c285f50bee28744ef837904b103b613e89e707b60a4c0da80ed13aa0abc15b89dd0c0a286426b89c7016e0e84136888b0eb6159c03e8089011a26bc50085f5030903b613e83d30422065c0cf85ff0c0a288412e80ec84230f844bc81fb04fa279c14981b3036a271c05b83a104da222c443875b10f20dac7998e2f01de08441068dd709c219e4191867713fe204450d4979808226e44d1436b84fa279c0da8293138e02dc1d0826d10be06a412d89dd0d32343c1b589f302460c544d1897911450dae4ee827d13ce06d414989c7016e0e84136885f03f606a40718d0f06d60aec4f683710636228a1b5c9dd04fa279c4e383a102d627e41b5899b13aa06a40d981b512fa27b417387dc937300ec022919f13fd25f614981b3063647424bcc37106ee27b408489ae911b0b9c0e747dd9a56062479944d787a6065a076c3db0c5e187430c8a0f047a284c4468185135e03b413e89e681db135c14981b3036a02ec1d1826f111622243ad897901da1f74044854b13ba096c79c488d84fa18f2302c36104890e4650981b5137218147a78eeb01ce48dc30e8a770c7a279c97f819d14420e44301917d04de22344be5237836a05ac4e381891f5118160da828724ea279c4e38297074202dc30282711112498c4bc917d1442186c8fe49b9942608f40da9189141e48dc1439275137215347b95237a08612e47a752358e064632918c66d16b548be15c8102a4571b2c3e88363067a06cc0da864d049248ac8fe85d70772185c8c480e101be08f401985db04c23fcc7f88fe71fd2153c2ce8a5ca4570d541a4849504920acc1f692178e064836181920185ba0b1a8ffc261039d47f61aa83630fc91b4636882c8a3ef1bec28651efa1be0efa8f2c3af055a0fb2067c0a509d6033c90d48c5803a06cc46251df8c86488433d832d0cc21e028eec47b0a1a143c2f691cf8aee2a2a8e2c5e50aee183432551b5a36a47d28e1cbfb0e69470603a848908e1465e2cd86ad0f2128de49c9197146d46f6946849f09aa46228dac41b251a14328d8d1f5082e15dc9564bf1885e2ab2488c91117e146ae2cf8b0ea35309ac31e51a586c238328cec231264d2c6e28d87ba95e32bc458d51958bea12c28c9c4c9153d46460bc8142a30f10c4100875697cf01e45f34b2b80362caa089c7ef0225461638292b8a2f30fc48d0497f806a25fa5b4cb7f16d11f5638287d48e3b19e438e46eb8dd62d8261ec66318792abe32f8aae9b77197c6dd42f3805a0bca886c3f3221945ce33a925295fb00b457e48478e02280a148c847052101a600f80f3006601a26c4c6ab1b11458680f86a92031455e3548f9a9c1b05e412688ed02c60a2c2db819e917f383445f515587e2003a564c4b91591316662c86671ce126661438998a28b13148c45133a5da1b6a596cc99165a148a898c261253144b61018c74816b02d437084ef259144a6328828d0992092436e84790566349288fc8f90d0544661f88214857b00a415e51098b3e2bb2606c07318192ba601b8ae889e713cc2bc844aa1fb093c19e8244a1f7484c2004a878ce2089c54344a9806e19c425450f3a33a18e40c250f18046075261ec00b001a30f23ddc8e911761eea86dc2f5210708c416c5067802e3992612c3f118492abe37b8aae9c27456c5864e0b8a96381a2b4c42f0ad133ce86f90d9084633cc0ef44a989520a14290869504920d7411289b2881310bc581915b11721022703c01d2625227e327889f1509380e217924f174537fe5d1915b160537f628887369bf710bc10187569bdf1d943514de98aee1d826efc4971dd1376e21791b5160537268ad88e714720fec0e4427384e63fc25acc01b16b130f63388c3c9b77) (q (ReplayFast.packedGroup 6 0x12c401481ce854718cc31781d103aa00c4494421786aa0d2424a869907da0c041aa8349092a1a641f682db042e091632b82c6842f0d541a48495042e00241228653057e4b440ea824304322e1a122c49506920d5416382db04890a6e02f829b0c1e0a863088624853706d40d98fe902f60d8c7f983611a56017c1e086130c22183c19e800504ae3ccc138c1890a9a473212bc479051a038406f86df049200cc04e85da82f7017c1268257156a498c0bd829a84df0e142e5417b851609f43c18271036606d47998495054206247c5817b04960fb41378ce51fe20a8c37e8fe9073a153c16987e50abe0b42169c6110c1a0b4650a8a170f1227da150c28b049609bc15082a38baa4d0c2e5426f892a1c0c13791f0854306d40d98fe91fe2153c2af89c48537093413881b3036a498c14d8ff2853f0174128429ba4c60934383849504fa0a2c1659255064e0c3c1f687df07124caa149c38d267509de7ca87af1f2d09d616d8301058509c617382c30592194c48d8bc684df4c141654257956a095a12cc5c70bce11e212bc24d076a49e402f420f8562026413441f18dc21b7c33686f4820b058c1d882ca81db18e42b040e7a0721ebc819405f80be2ad408280e700be12541a48355041e03b40f882458d320fb2107c355069212541818cf513160fb2106c0d916ea03720f8c0e706aa0c3c076c36303e2279c10683a3074203b2106c0e7065227540f889e7052a0cac4d181a7065a286c3f68311057627b41b1805f015e06d4136823710be2874451859906e626ba0f8c0e706520aec08281c584864aba082c05f051a039c0e282bb13da0d541a4805f015e1254082830307da09241498495036606d44d982b1056627544cd8a19063625e4271820d01de1d6c43e410593ce039c0e282bb13da0d54082805f015e06cc0da8ff1061e06cc0da8311065a0ca450d89d5052a09c444388792372083c3b382d6838b2ad402f41058522017a073c05f052206d407381b3020a08447f481c50e76153c0f88a1284231c2416341f189f2157a0e2c9f3038a279c1cd810513da0c4c0da824505fd0716146805e820b0b74082805f092a0e1467a419f86aa0932082c0e700be04141978495049a0d545c3410593e6279c1cd80af036606d44ea8295062a09b44438879112e083c17f810505ba0bac39d8679036606d43bd8fef0ece286a082c03703e1039e17380e681db07144e340e793e603b407388870209039e07389a313e60b0c076836313da0c4c0da889705fe1cec0cf83390422286c4e3873f038b0ee4510419f93e60b0c4f6831323720d540cf849503660fb412d81c481cf27cc16180ed06aa27b4189819f00be02bc24a81b5034e039c67a83ed13ce0a4c12d826d13ba051442f8371056e228c3f78a1881cf27cc16180ed01ce091644c8889020907160e289dc820b017c05781b5051a09dc4f340ed80be0e6c14689e681cf0d541b08211138e049c0cd86191425017e073805f01da0b840cf40ed81ce0b9c02f82c301da12541aa83ed01ce017c082824305b60424888414583a2042632982c680bf039c08280ed092a06d41d781e507da0c0416d832d06560ca44f68a1b1346275402f89f906c6090c0e881cf0cce00a401187c9020228744cd870f008239c202fc0ed020a0ebc24a80e703ca0fb41968a1b0fda04244e382db0656268c4f6805f06d20e5c1928145113a0d0a0f2c3491445067e1a482c2828b271c0d18105075e039c02f80ed092a0fb418882db065a0ca44f68a1b046e28740a283630486074433387c8828b271c0b589f9260605144d7818b8bee0612084c3af092a265c0cb40e7836606d40738f330212067c93e830b047a284c79f854f1e71042607381b302d63c7c4e38d07036a3ccc681810900be04140768495031607941f68311060227cc09189a306720cc419a8a1b13da2754122836906e227e412189dc848b06cc0da880d23f6253c43d91d5112e083c169876705fd08de0d991d283cb039c0d9816b1e3e271c1a489f9028a48444d741c586e20b42073c0e7050e04120cfc10901da125413782c305ba0b8c1f640e7821203b424a80e7138e067c0e283ed03ca0d841b541e593e606cc0da82cb05861c0c38383331fe20ee450d873f144107161a4819f04960d244fc83d913e606cc0da8d6f1ad6042402f8105092a01748eb89ec833f04240768495036606d493e823d14263fa40e283ed0692483c0cf41c5836606d4181854f1fe1067e0b4819681cf061c0b580e6821304140d981b5076a0a0c0b587dd138d039e0c48d2a80bf0414145805f13360a844ea8105053a27741218109033e03b424a81b3036a22bc1f682630586079479980e71d9d067e197819e8213041402f899b053a277412182a514320a844ea80ed130a070c0e382610b9604241948337045e27cc50d86f50d9a48d431986411442157439f83908213017c4cd829d13ba097c08280ed092a0a2c1f6405f81da261402f8a19053e0a8c4ee89d502120714130810100a2003a084c1050486125408481e5050622bc1614109820a090c0768109046e29640cfc329058504264c2805100b6003a02fc10501da06cc0da84f50206017c14386cf260646245078f3309723f9a02fc44f01da041424a836106920d54121919b07da27744e3829b13aa017c19489a3024627ca082c9e7020a) (ReplayFast.packedGroup 6 0x3bb44ef848d09ea0cda0e2c0030b1a06d40a28709192d05ee0da81c50b423e940bd8ebc838b06d481f8ee102f71ebc1364145828a413c7d085a1207505160a2859f0b363e7a0a2cc951f5503b6001858d092a06d423d92bb04964b2c966824906aa0fb415582ad05ae12c42fa89a501ce03b40a2905d1dda40e44c792b10a36264c35d89da828b06d42cf8fa525663af2076c1b52092413c9598ee281cf1c2428640ab8006163424a81b520c23e9c2cf85a12096410402fc70923b900164d291ce800712540da805f02f60d841a4835506c6051407681c5062602ac99a82d1000608dc00283ed04b6039c14a8ee920b240d424b89df05720cda14ac0ed02f60d541a48495000a03461f6825b01a1039e076817b06aa0d2424a800507da096c1b1805f073a0346966819c800b05ec1b1834900be4bf407682db092a017c0bd836106c605140e2823705a2000c1a480ab266a0c4c0da800501ce08441218329033a034482c423786262eec6d58b6081cf0b6c18881b5000a1c2416982110bae0ca4196816101ce20e482c8ddf2069039e50489ad13d6279450589d3140e27043f581a5074a0a5411b40058b8e1794885400382f60d8c1a4805f0e160e741b080ab266a05140e2831301da001400180e713be13a413687af0532260c19b85db0dca48ba14cc05f02f60d841b18145038a0c4c0768495036a123424b904525ae40e2136c9b71412023c4f140e7800a000c076805f02f60d841b18145038a0c4c1a4870b073a02ac99a8355092a096c1f682db04da36ac1e08b610422039c19689ef14221c44514426d81da05ec1aa8349092a096c1f680050006017c1b08363028a0714189870b073a02ac99a83f125ae039c13684eb020e1b9422940e785b606d4073849713d61c3c503802d06720462136c9b71412022c4d0400581da017c0bd836106c607141a4870b073a02ac99a8355067a125400281b50c9a336c66f8ebd1dda3b9c6d487af12c625644db8857122e056c068824f0486096c36189e907da0e8414c831105b627bc1b9880d111209b405780b708a62682068c05f02f60d841b18145038a0c4c4ef86cf049102ae02f817b06c20d8c0a281c5062603b424a8261005202ac05385eb0b8e1724384915505ce347412481cf058e198c028931a800703b40bd834906aa125400183ed04b60ada001c00302f60d841a4805f00fa4cd40768363028a0b6c19683390422171c2f2811c800705ec1b0834900be06d40768363028a0714189870b073a3e9482e84b306aa125417f832525ae0344819825b07da000c828822f845e4c9a001c1b505b60c6c9618e6f00061d9c21c905b14860b4c824431b85b606d43298663058e4144181876720b5034602f817b06c20d8c07681c506921c2c1ce82ff00fa4cd418d80d104910c6e958870f05ce0c6c4c8808913510cde4ec927313590c960da8dab207e2d848198c2d09121c3450443138bce11d42e442ff82f60d841a4805f00fa4cd40e280ed028a0d8c4da849505ce442c0168dab0bca046423a8583140e192c04584eb133d0716076814502f60d8c1aa834906c2017c24a825905fe0fb416d821106520714189431b93ae278438789e2862705ec1aa8349092a0bfc1f6805f06c20d8c0a2825901da0b6c108832b0492098499a8119005a03b217fc0ed04b61e9a16bc02911190b4e16d83030421095e2f385c8833b0ba433381d081db017c0bd836106c6051412b82590e120fcc1aa80ed033a0b440d981b51e663fcc6958349067a0b4c2eb81b503663fc40c489d105fe0bdc187832d05ad0bfe16389bd0e861cfc4e289cd066615ec92292310ef90b4e3848495000a1934339818902b6215c4b187970fa2488c37082ad07da0c0c16982c684af017c0bd833d06c20d8c0a282d101da095c23a8355033a06cc0da8f331a5606244e08ff30c9a00140ad885712c61e542ef84b3229e1e5c1d188511056031c26e90df1ade35ac213913d0aa2151c4b84257896606cc0da8f331a5600143268fe708e6235442a8ca081db0a3417f82d1028a05ec1b1836100be0c4c12c831b04ae1b846d585c90ce603b4933431b80be05ec1b08363028a0b441898d2b0bae48ac18ac6730db9096612c83c0862712cc0d98005036a19342648dab07823f9c384850b08e6150460842ff82f6058402f42d386661d7a168c2d102f60d5402f84950bae0a1c33a8703061607cc5c3832f058d0b46143817b06aa0d2424a86250cea1b6c274929b07da0c0414dc1f3044a1bd20a2c05f0c1e184431282d302f60d541a48495049221a40bd805f0c1e1844309814505360b4c12483611a560b4410882f7067a06cc0da8303065a3fc416b828d1e650b5e8a9818913a21cf44e642d382f6017c30786110c66090c36f82b303e10b460bd805f0c1e18441aa834905a2090c24a86df05661afa168c2dd056f05ec1aa8349092a1e9c1f6429b85ce0d541a4849504220a6c957832907da0aa415b86de853718cc121825b03e1051602f86110c1e18cc0bd814507c20a6c12181f085370a6c0a2805f0c1e05ec1b18361078211e416d82a3058e0a6c24a817b06c60d8402f83c107e2194c9689106828b05ec1b1836100be0f04307847905360a8c1aa8349092a0fb412d92cd05ce0512151c3550692125415d82a3065226cc96642a38c6618bc15186691252))) (q (q (ReplayFast.packedGroup 6 0xc70247dd80064cb23d4c00314491e9e0018aa08f2f000c45b472980061ca23bdc00312a11d6e001898c8e87000c58241518006054222ec00308b91cfe0018c888e7b000c542472180061c82391c00322291c3e00188028e1b000c89046e980062cba368c00321dd1b360018b648727000c1c946bf8006300a35dc0030ff91ae600187f88cff000c400464f80062012326c003116118a600191048bff000c48145f78006241a2f9c0030c9d177e00191668b53000c40540078006001a037c00300dd16960018a268327000c0c94583800621da2b3c00321fd05c629684dd07ea192431f892902e237b4010915482e30fd4324863f125214b423a85830b4a0fc44c38d3d028205c42b345838b4a14b41f885830cb9169600183f50c9218fc49484dd0a5a11d454c8d0507e2093c23f86450c6e06ac1ee83e704d235fc04f800f1bda197c6c181511b1616ec2e08d7b0ab614fc69e854d0a362e422c1c3f50c9218fc49484dd0a5a0fc41ee83e704d2027c007866d1bd913761fa86490c7e24a41ee83e709ba09a22b3c6370ace1c2412c456786c645fc8d0870709eb1b4c3d244dd8a5a13741fa86490c7e24a423f809f000600fc27a8017151913d601f824f1956007400184f48abb000c5874537802e10c424a452d87ea13ae324863f094d137600181ab035a05941fa86490c7e24a412784dd013e05342758cab194a32a400e807709eb43941668a6e89d711fc8c484b315c5139637f8a8889bb0fd4324863f12520f741f3826889b70f8c1ee83e707aa34f46c38d8d22be35ea26bc0031789133e00191aa892b000c643445387e2438a227c00322550e962c6833d00790e8e29b853b0c950e8638182c685b71bf4670424584320b6c122839f821207521cec21905b606721cdc6610d450e5e2c08bfa872b14f433283bc872310dc342926508490de6173821086ef163409f43738cee0e7a1b7c23d01ce15dc95e436b8cee0c2c15443698f921f3c2d485ef01cd0d0e3bf92450b02142a154c1f7055207e2151c7c925fa0a8c3e643378afa160c28543258af620b2122c009048a07da18dc70314050b6610e82d88627070c0e38736819b198c0664311869a495217fc4570ba60b5e45588f10b490b460108266858b0e9c187418587160264162863b03090b1604c88328573096c11481d2856f0d6c12642ad8dfa0ba436842a7857619fc07342a38a5a47da14fc32b25490a6e304864b0fe62a6a14cc32715250a561938251125e45fa13ac65b058e0b24194920884cf046408f85f10309088637e82c8838b1794308864a836709fc11081f282f703fc119844500d902ae03b8ca0814f0a2c434405f80be029c2ce859f20dd029e83c85a120c9017e7dc8faf0b363eb2001c0a700be000c2c683630e0e1eac24a80ab02f60b141d9824b262209320bdc05f22fe02ac02f80030b1a0d8c38387ab092a0edc14f40d186c6369a055c05f06c61c1c67240a780be1c1c001858d06c60a4c3d4405f800612540d980a70156017c0bd826d04ce08442ea835504ea071406842758cea017a133c1b30006029c055817b04da1c242c6850f2472017c18583070602039c2bb849504ea189411b861507da0d241338246846f19d411b427580be0c1c180849504f209d41f6426d842e3e6c7c8859b1f1d085e8ec85a10b3e400a0bdc05f0cea085c136805f036a12543f28703061605ec163426d80be06d4001858d25761254136827507da0c04143829b0db509d6524805e84db09e411bd29b0db5085e001858d22890716143805e836b0d548e4417b8fca19dc14380d183e622bc124405f8156029c001858d092a06cc0da8d2b1fe616842cf8fe700be3fa2055c0030b1a12540b580d102f602ac1d8863d00ba36b20bdc2dd01a30d84001858d02d205ac0538495036606d42e582c3076218f412582a707160fb41808ff31fd2166c7f391890c3a23da053c495132e029c16d81c501a20ca495740d1838a029c0bd80d105b6000c2c68495036a08440a2847b25964aec25881091a390716053817b05b607140ce80d1066a00c41ec82611bed071605383d902f60344130818505b6000c2c681b5038a11ec0a28211065600b408c41c584c224a427284aa833b00c4903417b842e09d207ed03f205a125c77040d1814e0b6c001858d038a11ec4d285f52215029e24a80a701a203f41a4835507da1a643e680030b1a06d42f985ef08f6067207ec0a701fa05ea0e8c65305910676073814482f7288c3e440d1892a265a053c495132e029a055c0030b1a05ac1b08495058618f412583b500b9029e053849504960934511825b01560fb2053c0d1014e0b9c1aa849506920fb412d817b0ca64b340e8417b86aa12541a483ed0d32000c2c681b5058e05ec0a282a308f505ee2878557061d034624a80fd06920d5406840fd849a0ba437e82c901fa12541a4824307da0aa40ce40fd86aa0ebc31440a7892a029c12d825f07da03b61aa819f01570ebc17382c2814f079405384950d320fb41aa91a2814f000c2c68495036a02ac07681450e12143c07381c50aee192c05384f101fa283425580310cd206d4001814507e61254968800e81fb12540c282d705ce188c108835524120aa45c340a781da07140da8003028a05ec0c2802905ce188c053821101fa48220bdc003036a47cc0bd905d208a) (ReplayFast.packedGroup 6 0x6b4092404582e606ac0d68045024b2d144094045811e05cc54a8d4b091211c40228173152a33fc244808d074a04943904471807e01d44428d4a811b02344f343a5835a06bc54781b1035e2aa40448a2c84a306240aa83a513b5023e0b98a9508e201cc047848904a2011635c8825035a06bc1278093089e144408e82cd092a1ff438e84d70086011468281c3154d1c7638e8cab004249b238ec1af035a00b408d408f82e611c454a807300fa34640c4808d13d6227422780210a2249b2046c1b1035606b40468ad701122902046c1b1035606b4047808d146111c60b98a9508e22744667855d0b1a1b5e1b1803c88e305cc0d881ad067a00f401f86b922062a545ee86d7199e34340548a0d049e25e423846d7807a00fc35c9103000e22ec46c86370c7e05042e28705036206b438e86d70152093c4bc87f91b1229aa3fcccc31afe2f646d1471d836206b450686d799ce093413587f882e727740b986d7101a1c744e88910938334642d08d36922306c40d58cfd19ce1684492855d199e1dec46c8ac709660c8238ec6d702e61c744888925803a2782488c71d0dae203423d858d13ba15749878cce8e3b05cc36b880d028211ec2c688ff0e1227740d881ad015228344e189c10022157449280090022093c01f87fd0d720b3488182c9037a090c0fd8a61194a1c745ec8d231a1a19b40fa480d8dae05cc4c38cd31386270405846d78dae261c406807500e6352a406c6370c7e1b5c4c385c902e6006c4ee81b1035627144c4880d1a9635946a184890d5a27542cd8d5101ce1444618480d8dae261c0b981ab0c6e18fc2e4801b035e27bc406891113da37d42ce89f693db1ab44f6480d82e61b5c4c386370c7e17244f7801b1bba27e46e680e70a2220346e949f9835606bc2cf89f791462e140928ab893df12244f5c4971ba5271631b863f0b92006c4f584891a9634640c484cf03261c24287808f0a82200c44a82f71aea0b1c16689c493d7006c1f183dd07ce0f544f789eb1a9635946a286ad13e7166c4ea49eb93e6133e2678dcd13d637d2267c55d099e16746ee49f39a3234dc68f86ad0f2d27be31b863f0b9224460738511122127b62d089d493d716842ae49118036113a36bc987261e1b5a47fc6370c7e356a411c02108a51b5e03e86d7050e09241ee83e7112a09a236bc8230c6e18fc23d85c708f21c242598cff07e205cc32283e3036206ac1ea8d430dae357c4d0830f0ac20bf447f88ea8daf225403e8559003648d43398d3d096606c40d785a9267e1694581842921ae15046aa806d00421a4436b875c904701f42ac83f102e6006c4ee86370c7e11ec23c858d0b8e12cc2ae88690d7619fc2d488c721b2214c435913d112a056c6998d0513d6343458f884712220b3441149eb836206bc99f897b0852109c652806d02523312238cd0517b232920b9c9dd130e2d2467189df02e611ec2c6898713be2f244db41739a8e01cc6e58637036206ac31f8db30b921684356803d136e001c33f88d910a611cc23881590966023c06f824302e527a62a788a293cf06c40d581ad16822b2c0458a3a93bf00644ef49e586162a1a488c6450c92112c65284311221278e218933e924b249465549e1912a335a4efc8951ae5277619e889516920f741f3914093b7062499c867e93b312cc2d249d78a9a228a4eac89708e1274e127929893a3009c4e1c1b1035a270a4e0c01f138225e24e7c1b10356036c0048608939b0bac3b449c790da19324e2c0190ff9270e05289c182e218224dec5bd110926e6322863f237d26de6a3855d1a2526d628d90dc935f06c40d780250886019a4d6c0270c11250e03a86ab128526a638383630595268e1b185d49343154c6af499f8b522c724cdc1b103562ada4c9c54d15e526461468110931f080c0dd498d8a222a924c5c0770b3e228a4c2c51124cd260e259911692fb25640ef4979836206b400f80a492c716744514959a1b21aea4a8c8c3128a1b9a4a7d1130c5124be86f85de925300740df49258c8a192449248a39146140a492c44b15d5246e23f8494922306c40d68aef162e29c40448be29213198c65d4907835a06bc299926e8823104428649038a662a9247bc95f11e70cf46d448d5802a08043aac52d037d1cb628d87548daf06c40d683dd07ce1fec36b80a50e5922de03985a8916332c46c7897b1ae5228e00388e8913f001c9384567891a159a44ecd19196e135c67348998a9a154c6f8489791a619fa449c21d0ce207ca446c43711171d9c34948898dce221e4a28628910b06ac0d681649107108c00388c6906b36546cd859d1a85059e0d881ab106a059a440c4b90845204e31b81ab035a18fc0b2816306ce170a296c5a910d513761ee83e7102505c629683f107ea192431f8929049e11fc26e8171007a00841fa83e307ba0f9c1ea800f1bda48c44408d8306c636340a88d7e910300740d681af110505c626e824f08fe00fc4408170910729bc08d82cd0a22078a440c01d036206bc24a86b90852440c707806c8007000c5fb487d8006220a43dc003122121e600189c290ef000c5d548718006227a434c00316b1217e0018b289073000c479482d800621c21fec00307f920460018892901b000c5af480b8006326a402c0031211200e0018bf488cb000c232480180062cd23fec00321c91fe60018bb28fdf)) (q (ReplayFast.packedGroup 6 0x227c401883b09660bec8c4858d0aba0db40d581b1148a06bc54e80430ae604e44229181068902260b38189008206b40d8806709be04a402c86450c6e158402281ab19f209444838899148a022c0448b831686225426e4167808206b40d8806709be04a402c80451a66154c00385a509662c8c5798d1e829f1aac39e406780ce1b5a046c0451132227a033c06700810166020890700b201041f786450c6e19cc074808c82532a542ac40658576019202cc04107de016491a4125925e452a075c54d008206c40d684df231233f4259859f226d01660208907008201640758009035a06bc47f840f0235016602c86370c7e172401e80410cc203ac004864507c619943c086510e060f741f383d512ae053c3b0410d808a0434267807b1a3104366a5807919fd03ae02080d987de03aa046c55b23bd0196020802f14dd01664838040808b01140328041035a06c402c84df00220fbc31b81ab0c92261c046803d13120d8c30480d9048613340b38907163e09b400a8128811b016402081ad0362137c033c6370c7e241c2e2404580b20044304806700ca01040d681b109be049431b863f035e241c04685c5007a090c086812914de046c29e89b9008a0afc0b7410d807604320a7c2bb14dd04a631b863f008206b40d8805909be171401e833d0356330c65b8cbd19521aac0c4859d169e291c05d8806821b016400886090082019c057812507de00e41f5406780ce036602089071a3e06c42a681ad00b2137c68c8011024a34a4355847f011a28dc67f408d811a0102033c059008206b40d884df00ce0236483881280cf004402c8041035a06c426f8125035e019414680d90236103c28881ab01be12cc54a83ef0c6e18fc2e48067246a136c00a8cb7197a20b4666406780820fbc1b780e7081e48d2032c1ad0362283402cc059002201043228637035606b444a810d0032004c6558907135e35ec2ad803300ca15345378d0500ce0624046926b1a79043644a80410c8a18dc1f181b103560f741f383d5035e335c00a8c9f120e26bc6328035088633b42ad80330a223374036854d199e07ec55181c914ea24b2046c1b1035a2c040438a6480cf06c40d581ad035e04a45488087145d019632286370a9a156c0334059912a004402086450c6e0f8c0d881ab07ba0f9c1ea81af011a006400a8cef193e241c0228ced0ab610a42a68a39117a230c47c883f00b229140998a9d062e04340fd820300ca00d466e410d8d061a1427182a50aea226a02cc041011a006400a8c9f07aa0f8c1ee83e7120e33b46778011008a10a451c88c7101e153432286370ab60164020801101530fbc00740598362016401a803319ba333c10190f7016e293a046c01100820f8c0d683dd07ce0f540d78cd9002632ac4838d7b008a10a451c88c32226046c28881c880cf06c40d581ad148a021c56e4045836206bc0368a5500cd01060548045008205c432286370c9218fc04684b0819b008c066409f885e1252046c0270535010604f8041002202342c6803d008a11fc08686091b7a093c1b18dcb14de0bac0a88dc081b306c40d5803301b104365e18044813f4b9c046858d035606b41ee863f00ee053c0a58d13021a2b9c54a87cd1b961e1c5724041808a192431f84a7008212cc902808c808318fc32480450962112c6d9808d0b1a06ac0d686b90d76440c86c809f008205946a3409f813e13244e7409f811a163401e81b1035606b450689890486036401988b080831aec41d867f23161ae48818045036206b40d78d1300de062413580c7135a093c04f8a0d1ae606f40fd804119620194036803508524cfc6c7404183f62f6c5ec80411b72363c095866d14c5112e02286490c7e1154253408d808a023427541738a821692046c08d1792344a046c17319c606c40d68a0d1ae605cc67180a908e21824127808d1b6e26f46a38077015e112c4db87fd067a0b342e5447182e6009c671444b808a13ac0468db7035e06b4008811b0a6a05cc6718609049e37040b98ce3008a36f40468db708fe191431b81511b964a7c3ea87df0ac10e964ec918882e718fc3248c550089036e384853505d61cda03fc54d036206b423a88a3164a01fc541408d8c7e19240228c55011a02a62758044811b338c0d581ad011a00f419e80db02ca02a44db40db811a0fc427c86450c6e06c432481af0ab615345418ac114a632c42258043189d023604680a9802213e432281ad0c7e06bc537811b05d614fa046c1b1035a2834022847507e206c40d5808d1a26298452980db139e09ac01b824f265d02366de803f0b5202346a385c11b96023e35485f2811b00fc00388e91ae606b40d7855d067a092c12787fd059a31ac08e4045808a02340b9847908f64894259858d14fe36da046c04502e6023454a8d12811b05cc1b1803d008a261c6a38189011a093c6d9807b02e618dc31f858d0b8a1da4166808f19c6277c35c9103112a07046b9408f808a261c6a38db3024a004425c808e811b01140d881ad0152023467142518c9e21541284045808a004400d8925024b06c40d680a4808b05cc0228c0908f611e454a858d007e16ec25981251a3e1c1c1b1917f059609ac14382f70a9a23ac686412587c60f741f383d5011e275c6a240b18a9a1692047c55d093201ba022c08f008a049466989c312f202c2092c1730356) (ReplayFast.packedGroup 6 0xa0e00b801b0286004433387ff05ea276460082af05e60b640fd8e251c4610bc33a81e71c521bdc18683d707ca387c70a86ab136d079e14183bf117a23e434186e313fe1b6a0a1c83104c2050a0c0c4871359050e008869905060a1422581430caa0604007814703ce4bea508c42f19f5283e17e864494171c141f98d5c848b0c041224a098c824782503c07922b6235c2d480110e4d280e38389dc8c970b74325436b8e06483401a831b0cee0c2c1b582cb075207e2500c38102be062a4ffc25b25be051a4fcc5850ef90e7e01682e7073d17be3ba86f7188e17bc39849f78cc611c48d949ef874e075c0ea8329062d27b6334897e93d716046f449e787de06524f0c67315ed277e354862912c236a24eec3630daf0b2436b82ca93b71c04286850b0b4e15540a545738012101e29991750ca611ec20391f484e301dc13844a78c3a1032203c407094e142219cc6fd0cca1cd41f7802f0d0e047c19c8573001d24de3b38deb0bbd1b5e19386d704990ebe35685a10da10abe01682f303aa075c157814683df24dc0ef41ed83da07bc1d749d9805a02ca05ac7df016927563f8889585e622524e8d2c7139f029c12448e5886e23945ed478f886e2f6c072878f009527162178d0093872fac926925a82a7125c12a815282d3059493b8168938315046b48402937b092c124835b069e26824dcc6ab090e20024dbc487177126ce10189289363456c45c89afa1f6108a496c009125925e632985bd12f2143a07ac0f5014926b625c870c934309e40a3499b91f617fa4cbcdbf023513de25984f68d6b1ad408d498989121b424c3c6ad0e8525e632985bd12cb0014286476b885e1dac59549578afa046a4a9c439041629e44d849378176012a496c179019d249625c8f548e57253497c42bb8ca60aec39547fb894211ea273c60f00121fec20a841b09ce194c266850b0b4e06b2488c23d000a039a483c2c302e2092a47fc48d02a123be1648ce500b923ae3839229052a1efa40dd0df21b2109c40d90d485270a4c3e448b1876e1f923d0c52b11b6194c64b44e1874e0c5a18ec4e1063903be98f87a101dd00f601e82da915f1bec897489d8ad60fdc8f3443f887e259244dc0790e1d162619c92ce8ae7015c8cf408d89e20232271c58906721df2077c4e301dd0c762b9831d22450ea61be83a9028d13ae2cd86d0875f0ebc2754899803a376a44ac699028e0d6c1ee439d8536097c34c81b5073a051a228c4e708a1221623c81ab08f521162508250906b24bc67d4587801214942c383370ca647d2419c07316d5204e00b801b1c3120367048628900f2b8472c47f9925e108a3f9c5df21be20e422d84228fcf0e8c8fa47d5840200544be47b9803a330217fced1090e3b4a152c5fb09a20bfa077c2a501dd1e0601785330ab11c762df9229054e2cea375cbb10f7e0d8431e82dd0daf092c1d7805c8c970d84126805d1b59192630986190479191686a91630265088e10f8223028d18fe30b85608c6f1bfc5b746098a1624dc28745c58df6170629885588b5b0f6419782668aeb166c3874563885e0ffa2acc5590a15002e005865c855b26ec2d6814a807b00f41564559807a46d2275c03d1875029e01e80a689bb00f48d843a3807a0e8a26dc03d23c9001601e800489ab00f45454295807a0a520e2c03d0389133e01e91c4853300f414c44a7807a46f2238c03d1879112e01e88ee87db00f44a943eb807a1fca1e2c03d07890f9e01e899684cb00f413243e3807a158a1eec03d25ed0f5601e8cf4874b00f4946436d807a1baa1b2c03d25e50d1601e8b86864300f49664317807a26ca17dc03d25a10a6e01e92ca84a300f496b405d807a01720d8c03d191906be01e87e6835b00f426a41ab807a47e20b8c03d115d052e01e864a828f00f41f64129a546146c3dc4123885e108c2a288c100022f52086c017159d041e356859b02ed040e634915d18b503ae914870706ca0bdc63887aa811b027408340898a961a6a03fc40500cf43a42ff4065820620cc92340598b1a0e92022c42923e9010e25c9226807b261c01e4041800e231c210403f8cd22c5201ec6370c7e019c01f85c900b219142b0803d047a0cf402281b1035622640208d651abe352c6a8859b0c6a228c25983210219010631b863f00ce00fc2e480590c8a158401e823d113206ac0d7804115822e5409180651839010601f86370c7e019c2e480590c8a15841ea803d047a0cf402284cf11320f8c0d881ab035a06bc4e08989061e01045488b00808300fc31b863f00ce172402c86450ac20f5401e823d067a011426789c1133600cc0d881ab131220d41f1830f113206bc0a58147011a2d7454e8a4500860bf4664403f8082241c02c8041035a06c426f803f19f2357c0338e110c8a18dc2b080450c7e171c6f888ff2312167c03f403f811201142a9803f0b4a12cc02080670c6e46244838258807f01040d681b109be019c02c86450c6e158401f807301d608f46754089808206b40d884df01122f242ac408980ce359402285a9011e3562033c059008a01040d881ad00ce137c0948089134205c44ec8b2282e3019c02c8089134201040d681b109be04a40228d5102cf001c5794089952a0222045c02508a5022602081ad0362019c26f812900b2191431b856102ce02240c48783008a154c12886bb0b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0e384850b04221ccc196875106850ffe8ad88b9161a0ffa5d5c6ab090e17cc45c83fe972f194c5c8c01d170f19fc00388d3170b22ec6c44b838056129420a4b758ca6194458ccb19058d15f62be8ab696df0cbc1d44b6b813a33521c6c38d26792d967c184b921490c5618a85d696bf0ca419782108ab715e42ad429d87a60a72046c14d261e132455a828d02c2092404680de96bb088c6eb499f8ca60cac19882c6925b24b46314645848e05c4164415d86aa48340a340dd81ba037c00483ab02ba0292060c249253a0acc59b89bb04d102fe1269189067a163405540bd817a1914099925f107e030432740bd817a231c21380c3017e267a05ec80f257e02f486a4ab38cca1984559864113fd1d1e3b388870e8d2d661808146820712cc08144c7934a15fc263814a969f1c443a44b4989424c3a15ac4c502950a7615a820c8103020414e8c12968b3c8403d8f4496871aac8194b4180323ab259ac86d1b3d2cbe23f8c789653166c56746b58d6a0482592c5a702952c8e32a8b1e86f7121c66084010a2210a41bd4495892e01c424a47378e621cdc2c08dc2963b0bdc1d04b19946a0b2a58bc437040a24042c9462b802a2c621e4c6f107910f362f386270b910f0e31583cd0786379a58ac02d0cc60b9c0f69327074213840eb4b0f805e3242582c2f1102d2c0621785631ae2109257bc20b002a06fa141c3d305051f3e2f487ce93ff0fbc8ef45398a72470a05ac67301690ebe03d83ae935b01e44d6418180f206020a9c01b02a513ae12f89fe88d71ab427543398a7a0ce21abc6ab08d50ab62da82ac820b0d5c082444b805a112a203c5bd080d29c60138a708bdf197c2f749ed804a27b2409c01d10252bbe1f8923495d70074201423784f208da1cac2eb072906ce33881b28573008c15c497f804625fa573c65f188d138619484e08f370e0c3cd4ae5852249d20f1c01d03c5031603880c48f4f005c3d3444b8d32112a570c7750dee197c3978389188d2b763b086170ebd298e2a68742899f298c2674047a1be011c21246198ec61d7c4d58a630c3215ec0a54047a1b220ec097804703c127ce354848d00ea27ca04dc09b09612b5e30a86170dc12b3e4a7850289d313a437049578aee255a565c5530a9a413255cc4c324050d7e0d8835e81c300cc0704ab78bce18340a54aab8556051a554ca6b1cf2080c733437b9b762e5c1bd4aa798ee17ca04fc01b013d2a6e2218c65210608c454d461f84221c2493391650ec619bc30f4aa18c1a158431c85c8953b029c126429593460a543b448ef86c218f4477824a860b0c3418281468d6b1ad428542e585be0b940a34a2985d608844578535027e04744a68a290bd636ba54dc10f00d92a6621788011c2617ca549c14704ca08a611481ce8253121c0944a9185ea442a3fcc4370ff12a3e38186ea951b0d841614a8b806603cc1064a13917621b445990d903c224a417b8a12951301d424486cc950b0acc11c4a7182f2028a537c59b0b0525c61f98aaa8b8b19942e24095904a43a404a840502da482a3f4c7e912e129ae72c8ff9040a3f9244ec92f077d136626c85d9113929967f2842f1fd51e6e3cd92fc89bb0e94306802b094a1372531c6330c82156a530d2eb249a309a52cc0750da1295624d814a949f080c5894a478b02187c6e182c6948b01c42d24407805e101a521c5af1221290629891f6947710bc44f4a378a0a00124cdc99b0e2d28d615481f926520ea2518c6610f0128be1718310945b05e49164a298a0a057c08e4a27805e19a417389ef058d1cd637d8734944b2a9427684ac8e6b19943c046038ca2195c39a45958b2a180c28149c18ca6187621789c1184d1306260847881af187406b8a76936f1c243c044118cca14c437d8413082247d20d3c1a7034626da511c6ab17cd28868fa8a1d8ca6142a50dc49b074515d635685749433153c68a8c688e1b12343864a178d5a12e42ba4a15843a2762509c2cd03b917c62f8853e936f1aec096c83b0259224e17581dc8bc7146c41641ed85ce47c20e9c6570ca607dc0ea81f503da074a1efc24505ce0b2416387c50d32482218dc2eb0635050e00e814307be0b8c16e8813036a051c12e92a087bf005c00e81430bc639746e4889324920f7a449c143002e00742f18e5d00220c6c73188931cb6204c2a98af31086309471782f706022c843e281791c85178e0a1801d002e0044409831b1cc6224c72d8553184a38bc10889b705ee390c0c485e29127050c00e80170022204c4498e43167645ac7328511136e20b472e49b782f2084418087c49127050c00e801700220c6c73188931cba0fcc108800f05ee00dc7178553031212e492f48938b3a050c00e801711260a4471748938286007400b85831cc1178e00e8017026620fc46188411266396c1f683df9cca023c73043b58bc628d2157c28f03e50a6630685c885070ea41da816283cf10bc3fc4143a532050c33183650fe20f720a1c01b0286005c1419299055e097c34c83f50022388c226842f03ce389c7148e230ece0a1c33a829124ea09340f98e1502020a641ef83970ef1079e217801b0286005c1419299055e38a412f869903f608640a3867503cd0abe00b801b050e097c71386991062051c18688931c4610bc5a882af0e023882418c67704320c140f942af8cee051c18692df2551) (q (ReplayFast.packedGroup 6 0x1444286810f0ebe0b74347868b022a3c6442d817b8966109c86f85df0d5a3bfc25f89da822b3c443308ef50ca60b1c165837d02f501ae78886611dea072c784812d0a82194c16382cd059604ac035810f022905ee91483590b7606c476381471dfe12ac07f84f70345045632886530ebe1d9438c893521be109c259885a821f194c286858d0aae0cf432887d10f3e1d3478c880d0d5a3bfc4ed8445097e1bbc36e86a504fa2dba035c12d0aaa155c32982c705960df43308ef5003a1944282810f00d61d7c1d682dd028e14bc0bd814a80d7043c16687650d221a3c0358115006600140b487191dfe3b1c3bd893c825b198477a8653058e0b2c1be865124ce143c3b0861f0a22043c4f58777075a044c0e2814702f63892084cee702120bdc77a87510ca60b1c16582030cf23b1c166837d067a195432983631e3200bc3e18001002a38948718eb5031209c478491750a66163499a850b02b6046c2a08851026a04b23e1c75500f601dc77f91291d691ee65da8bf30dcd1e9e8aa8b928e8f1f443a3471b80f216a218cc0210631117e25c807911050e3e78886611de9069e32a8ed9220e069c5c481091dce00dc22f838f1d69117e0d38b8902121c6c773438f834e2e241c7845f1e110e3e3d3807900ee0e3c77f47a79712069c76c81091dce1ccc7128653000e231c3d385110f63142c2a08c268e671954011914c8e371954008914d02851afe03c81a4833304240d3801d0332165e35688388333072c0cc8f0888b31d4476341cb823a3c5428d8109034e00744ad854d154621dc2598459153e3bfa089c4310212069c1008aeb179222ea084c11d1e2a0fd432a86790cd60424712802302263c5c3b381cb1dfe062c25c855305fa29420e5c1131e2e072c784842f023a0fd433c866b02123894011845312f23ad47638123877e0bf492e8b208227072c784842f023a0fd433c866b021238940118113084a230c41f81231dfe114c4bc8eb51d8e062409982f706f1048e08e83f50cf219ac0848e2500461954091818ba1c63ad2091c11d0226261c78c81cb1e12062c0e581231e11062e3298c970fbe2f82091c58d0d7e2f9a089c1cb1e1210bc08e86790212389432985410a16143c288858d0bca062c0198eb50aa2151c29485970002044c77f84b902461afe3568199852a3c62089ceb51e2a25e41f685af1d8e066478c8a4b029606240898423164e23041358853097e02fa089c4b308f213b427784f117022df451f87b10225165e2a28403097222ec77f84e58fba0e3e4bc8ec68317195408e83f50315072e217811d16a23c520c5c66b0046003a084c11d1e2a005c21c810910ea456c45c917b13823c22084c11d07ea19e43358c9905ee04240e5839e8213326417b8108823b1c2c09586bf1c4a047428885231166437c29a8ba31e11047638586bf1c4a165c166812b08722cfc105801d09ca22f440e910311f201345ed8685026a093c3b2811d0e660e3c2cc91cb0315139638586bf1c4a04ac3298c1f1746150427246bf8e363c2432a86bf163e3b9a1a1c6530a1a197c164879b06851afe385812b0d7e2cfa38dc70b02562cfc00e845f885e1ea42a68aed08be298235fc203003a2f2450988c71381193e10182fd1625165e385812b167e202428885971e122bdc43290df1745117e23f858d08be11ec77f4597967e2bdc43290df0ca6142c2a08c1e8b232ddc78a44e58a163c22242c6ab0f72121c5e0436987e60642188c36907120c421a6c63709ca0d341b4433985d60ce2240c431169511be1b08ab48843152c2f988e726450dce1858373246a0f1e006917286e70a1c329830b06e60e84165832f06aa0d121a5c2e306950dd625c8634868f152c57943198caa438a0d1c07b0345069e78886631db106967738ae91d69068e00388c7227a193c42a88bb11b216a449d812b0ca62b1c0d38aad0b4a10b421585410aa2143c285858d0a2211b43f5848503464c7445591ed247a0dd418c87708347068c0d2815686330f1c18f87c30e35069e00388d9158e231c89e85a9127604ac329847308de16342c885970902143c28685410a2210840d3842d0fd64c7445591ed247a0dd41a3877106321afa1bac7190e2a0dd43e147eb8fd61fb438a41db8ea23e52095cbc702562e7c0ed8c1709722e84583801d00f2001c46c8ac70d7620ac1f4826b22fe2dcc86641db8caa076c4178bc283b723bc583843102562e7c5d0801d118e22ec556864c82571d445f18bd516e22f8c5dd8b0d1176231c5d08b07003a194c5d289af085201bc25991890b1a1574071c33d0dad01be00e86b92206038c4bb806e81c71aec415864f107e07ec0c4806f018e076c071812b026a01b25d2cbe30caa2c7c5d2498388fe144423c89830a152f66435887512f52eee58688bb118e2c1c5d086550ea22dc403b8073182e2eec5298bd897c72c1c5d08b0d1176231c5eccbc30862463c9098acc978b007c8aa4b0d974221b44078b0d174a2f144bd8bc2978b2f145eac823182d2c365e28c17184a2c8c5e18b0d004e2eea5e4c80f10da194c49490eb03c12f0e5e18e9e978b2f145e3c75116e12f165d08b07003a1f725e1c65f1d312eee78a865f1e212ece0139190961b2e84583801d161a001a477c80f10da23bc5d04b0d901e21b45d08071182e23be574897b17491d4632988a111dd) (ReplayFast.packedGroup 6 0x26e2252c4b308c110f62a0854d0a163e421e6c6ab0c510e96220843c821300941f78f8f0d5617cc8ad893321c63c7a054cf8d004a15040848705015200cc1f6850d0ab23c7c7c7858d14462db2084cf8d18ca00942a08f9b02121c042aa85570e322db4286808f22b6109421492a7156e12943f683cc82133e3408483a501cd04267cd8f991f263e342a0866516d22db413b87670d52266c084888881533e3401280a88b0319cc3ef86430b021d72535c429077d28d651a82c694c33e94475905c8f3b0784217879c88bf10bc22f4a5585fa02f251fcb370db5288663f85f28f7b3cbc25c8fc2812b0b3404a40058e02143400287bc903310dc8a391ba8207040c213475d8eba20643b14a1da206276e407897a938339ac74782031cb926be38089db0b5e143215ac4bf056910661c18418835b00bc4d58533035a10524d5c02f0a66287420d45798afe15e493349a1910a105a4c3c98712ed1e862d387a0930f1494569497788f211ec25f861a8e5f19a415e45ed805e14cc51043898cae180c1c4872e8a13179c2f6850892df1c2436b495189e229b21c4c3890f9925262c4811e927b14cc284444989da112249dc28703e524d61a28249253a0f4c134491d8ca2195c3c044cf93561284015913f099e11ea481c02b22a90c86384832091df00a48aa43218dae2d7c1a48355062e0c8245ac661136d17a633286fb186a17a4520485b8cca1c62379c147014e1bcc36e4851866630fa404d099200a095477e47f7804e45521a0c34102410e9620d83a523e910f621e814a899f06b426784148fdb127c52a41498292104a3f5c5d105ad1f0e23f8c7a8f531ba461488348e8f0d8c16582c91a9e0bdc3a347898852240a3a6c8d917091c6638087808d7f2e643c48b9a8d2301c445144e5955229ac272820b20611a3e17383a08d1700746174649916a1002322c663057911868dd8bcf08c1186e2d78b248c2f13bc25845bf85fa35e4688874a8b23019c200449580361252297c52f0032004c72c452f9da2005470e44f7803a005c72e44e5840229aa230c2050d05116628d87da877319cc1dc40ef81de1b121efcae7123a36ea1d9c4870d8d0eae1aa8146875328e461481c886b31f7457942bb8e0e0d642ea85cb07660aec6a743918a9624ca144c7511406171a13dc27b051201741d4824a871f19241d5437d80ee3aaa1a1c07b00f23a9a13ec2fd22a509e632992d923fa0b2a114c6510db61b7430d87e483eb029c37886da81ef051c1ea80f68397008c12d822881ef00cc07b820c838b00cc10641a78a6a0d0a0d2c5a113bd068e0d181f516ba194c1a48644834700d45ba8301060e194c0d182c904f20d240a341a3806a2dd4180830705c62682035c06b034d066e01683de83330bf42a9818b92a2309a0bdc5ff0c9a440c4078929025b0784084c2cd05ee0842037c6ad0c9901ae0db806b00de0424784838f003a04ac1c7851b07ea1c2c0ec866b16c6043447088e91c4a437c0038a870d7e0c2c77f8f1712de2a7a084c06f00d60424784854d025a0c2c78b412d8ca62dd41638035059a389408ecaf7021f1fdc60f410980de01ac08485911e121d9c2a580ff1c4a00d45ba82f70dce2224528894711ce140c2318ef51dfe00948aa410980de01ac08e801d021e0422089c51b1c15043e3b3842f16a2154c1df80ff118638844a28035021e1d22084c42f1e16152c5308a630f522bb423f84610b1a11ec780406f80de042478b410f85ee2dd2084c109003a01ac0ec8553164638945f588c7000e1afc77f84e503490426037806b0b223bd478b86610aa63c443b380ff1c4a00d432a914281ff082c1c8406f86e601ae773806b0212229443a915b117201bc07f801d138103fe037806b02122294439894510ea456c0db85910e1619e432a86530cd600bc8ba85330a16150460f8427084a1b9c71284291e2e4a9c2aa8ab709363bfc25c818a80df01ac08488a510ea239c8ad90d91e12177c2a684270a0612cc2c6846323123bfa035c1091dce3c443308ef503963c2403592670a22044c71280ff1dfe25e4763812d00de01dc087406f92f23b1c0898e25003a4afc22788bb08fe2bac9878429083a01bc75a40ff9e22198477a819900f61162035cf110cc23bd40e58f090ca215040358f1701fe3c640968eff0d5a18a42f9864d128a456c407874b084e2fa486a412d8cc23bd48c38e25003a25e47638803021f208c75a40ff81fe0fb477f40ff9e2e150478886611dea007407f87d10c2e1d2c2b089490aee1dec6d08ec681ff04ac38583110ca64472035cf110cc23bd42a091871c4a072c784801d02561c2c329806b0aae155418483030eb2043c21384b3025a14340bd8f190b7e0c440d88ec703364cac40181471d6a03fc14080de82f7109c259817b21aa43642ef86ad1dfe276c377922282f7109c25986510fe904b62a0842709661c2c32885110a0a045478c812d21b21fd486a412d9166177c87c86ad08fe11e477f410f8aae150438588c721be203c86a826b021e141408a8f190bbe1ab44888efe822b194c18887a2821f194c286810f1e3216fc2dd8ec70ef63bfa087c65102f61b82084c2f702123b9c78886611dea072c17e8f091e2e04b42a0806b1c4a2fac1008bc9118d01ae78886611dea072c784812d0aaa155c2a0801d0ca60b1c165865100d6))) (q (ReplayFast.packedGroup 6 0x3f041af82cd23e20cf41cf83691f890e7e0568fbb047a16344ef8fbe86d31da47dd435f9f7602b47c7926703a63f042888642857708f4933861f0c221f7c6d541d39f76062c056926706e63e7c2888f8f079e3eb41b4835e8317062c7c780ad1f76499c2c28fc31f7602b4933851103a63ef42178aeb23de22ca0e9cfc3073e39240e9822705750e7e7dd80ad24ce161400a8fbb015a499c28884310aa649420c5cf8f1f863e7c0568fbb24ce14440c58fbd040614cc7d682fd003a1e720c5cf8f1f761c245928fc31f3e3eec0c5801d05fa0e7c0fd823516260b3410882c50b950e7e7e1818b03a60aee7e080ad1f7608f42c692670a223efc35982cd0a5208442e58cb3067a11144ef82ba86bf3ef4101842f14262baa15dc35f1f89074e7dd80ad115d062e0568fbb1c92080417e81e110ea22e4933818b0a223ef459684371f5a222c2c0418b815a3eec38492670a222c9408ac43115d502b640d839f0ed602b42a08fbb1f861adc7e0818b1f5a19a401881151f7a1b9c4a3915b183e392410d803503a61e0208ac39f03163eb401886690d6e02b4338821d1212067495588510d3e0acc0568115060e2d620c5c6b71f823f0c1cf876b015a150415d85f903163ef215dc6b71f820fd47e1839f0ed602b42a08e49028610c45f59251118614444a286e7005a0aec7de86630ce2087434f84f30cf91ade511839f815a15047dd8f8f073e3ef435b8759059a211a35bcf8f073e3ef42a08fc30d6e3f043b380ff0ddd068e0d1865c8d6f249c35b493f81fe2fbc08e49278a823e3c1cf8fbd03721bbe72480ad0dde3eea1cfc39f1037045418580ac873f3e3c0568fbb07e62c7c7dd87091f860454724829f10363f0459280150ed61504218839f17d649443888a2a903728a47dd476b85ee04523acc11d1c921bbe1f98b1e8d6f3eb439a8fba8b8334e493f89288373254c7df41159f7608441738fbb04220b3405685411f1e06e47d681151f7a0474724803516ea26da0dccf8f1f76175410882cd0e1202b42a081b91f1e3eec10882cd015a1504543839f1c9115562f585c8873f10c45f588bd21be440c87485df12d2463c132c6b71f7d06e67de811d1c9200d433a8a34815b06e40568fbd1f3e15047dd85551f1e09947d6834d8cd226da132cfbb069a0c947e182d3085e1d5c0fd82e70c460e7c0e783a704ca3efc3b58ec08aab3eec2a08f9f015a3ef40dc83251f86155438482031bf622943ab8fad10de10a421b91031c9214cc8ba92a71f7e2adc4c08b831d810c967dd8709064a3e3c1a6803d1f82062c3738fad127e19a447d85591336144460d434d804600c47248fad087208143ab43259f761c241018dfb114a1d5c7d68873086e251472486e7004a3f0433285c083733eec17b821105ce15047cf80ad1f7a0bdc7dd821103723eb448e8fbb069a3f0c05682f71f3e08442a08fbd03723eb444983251f821754384875f1f7e45d42bbc33d0b1a1e7c4ef8fc4869b15040568fbd05ee3e7c7c78893132a3f020dcc2cd184e22f488189b305ce3e3a056c0ad1f5a19842a08fbb1f7e282c7e286a9154e10a458741158cc226dc7dd40ad822a19b47dd87090cc602b20d8d0df21b210948ac81e0822b15047cf8b0d022a3f0c7dd8b5f1f1e3f047df81b10a22476c1a68fc50f5e1aa44d186b30bbe17fc0bd8759037106c67dd81151f8615047cf8b0d1f1e15542ab8b5f01ce15dc3ac830906063eec0738fbf230e392401081b10c761bbc2e489e1145e029a0d8cfbb01ce06c40a58fc50bd61aa409085df05c6206c3788146888b11144934b5f9f761c047c78fc105ee15dc28685111347084431fc2cd0c8515de7dd85d5067a3f042c68fbf13be2d7a193d0e31e49045608a8f8e8577138c428811e822b3e7c5868fc10e7615047dd82fd230e39247df82bb0a2215dc8ed86b3059a084408a8fc524721aa43d785df0bfe05ec0dcc81b122e06e46454115941618fc08a42bb9f76039c39d8aa11f761cec50582bb13460c3c19388169347268c7dd4b0d8cda2c325afc9a31f892cfe17a8ae6964f24bc5f54b078cbe2c1a592ca311f592c3632f8fbb160f1bec0564ad39bde1d22554c2f711252a7e4f78fc494db0b9c4cd4a23805a00f24fec1fb264d27be3548fbe933708444f785ca8c871acc7df45858a663eb22c0c5311f81149e3a182a58d563e52084c70b0cf2042435686ab1f361bfc33987df054a10bc28d852724422d2c2a085810c861d742c289fc854b3e345b683ef2441042622a86290bbe444c86f854d183e390c0108df9176a13fc7cd8f8d0a220a9421491f502122db24b2c54b11110a9669d8d3f0f060a947c683ef0bbe437c2118835084a12cc7cc854115664882293c49516a63e5a280c455092a3e5c7cd86ad0a023e44136880a8a031ab40f385f31172177c86f86531602116c35685f31172177c86f86550ca6079c580873d0972122400b8f1f1d76294c72142a58be622e431491130a361ba4280856303ce150c15244958a4e3e3c24a8f911f2a1c2c5d38b7f14c61aa45018f9a8a4f3e543858ba716fe10bc4cd887b1c85125632f849522523c7a24acf9512ca16ec7cd86a90b4e16bc3858ba716fe10bc32984951d7626ec0a585270a1615045534495885e12524b2c65312ca143a4cdcf950caa2dfc3858ba703023c7c5298ebb0036) (q (ReplayFast.packedGroup 6 0x2a1c7de4133808a04cc7248035004207dc32c914c826702b42a5813303723ef2099c0450ce207dc0068b5a807f011411c813306be19a418680ad008a08e4099835f0cee27b4724803f043a3ef4225c437171e17ca01fc0ad008a08e4099835f0cee27b472480310cd200fc0fb824f006e15347928c0f08fe135c1308ec0861b0c34225435f86be3f0a224c43710690d7e0568133047200c42a586690f5108e67d680ad04723f04314911316c508e6099823906be3ef453180ac86bf011433b866712fe39242188143015a0d7c53d4239815a3f0c11c839f1f8108e60568fc30266152c11c87431f7908e650a8044826702b4022823902663ef42f9915b0a9a307c1b58e48826704cc31485f32226456c05681c9147214442148c72847304cc7c78045015a3f0c11c8fc108923ef43b3896504ca0bdc724803516ea00947e182af0159120601282ae889302b47e181330cc210e62a5802f0f5108e60568fc3026619942a582391f7a17cc8ad8c1f1c9200943d442af8a961ea211ccfc3015a152c09986651f1e011433889e71c9200547df864d0e7a1ea4436802b1d82260403881fb0d2a3c92099cf8f015a3eb409982391f82146c4628fbd015a146c02281e913ca392211ccfad1f7e0abc11c8fbd14f217fa11cc2af008a007421c8238855f007405681fb0472298c7de4239808a19dc05682390eea197c351842914f614445708ae705e21bc418282af028d111632685ff21c221b447c8511161224a221cc2271c9210c432690e110da144449482cd15cd04ce0998f8e873f146c43c41339f8604cc4e3804513a637ca099c04503f604cc7248035133104ce09980ac86e34a2402241338be6456c070c54b17d5018e17a868700c60e7a022c0e1008a04cc0f6c703144e07b2099c0450e060dc47e08f9f1f1e04cc7de8203015a35246a684390ca23efc22286a90e9e3f12222c54d0e06483437485f30c5224ac092851522b6239c4b082f71472140c16592a9086617ec19e87d1133a1faa21cc04501c210661f7923486e33e7c7c781331f7a080c07080ad0d0e224c21482f706e10e6e100864d125621b417b8af7059a0e821b8c54d0ead04ce0708661008a19bc1f7916c808f0fbc0c840459f8602b42a7804501c2011c0128f9f05ce46740ce803d1f7a07ec3c58fc0808b3e3c0708047004a02b47e18f9f02663ef4101854f1af2265443a8fc111ce19948938511008a0732099c047015a3f0c7cf80e108863194288854b224e238486c894105fa35e43a481fb0eca19b41cd40479f8604cc1b88fc11c923e7c05680471f7a102e1028d2e808f3e7c05680e10a9627f417e8047039a2384214898d09fd0e7e018853d023d0dc609780e085d324ac32682f710da2bd40ee413381c239247c780151f3e08040568fc3025e04cc7e042658a9603fa099c54f05fa35e4589887510e6239c4a28b4f224d04be017839505d614f44a440e19f3e04bc0708133015a3eb48ce8fbd04ca10bc174832796a23f02174c9d903f607843ab892b10de15044f788f91f8a24c4342426585ee1a3a099cfad1f1e00741328fc105d202b428d8b630a9a02f455188e11e4a12cc41d90d9006645a409942e985ee02b41328fc10a3618fc1d042658dee1c2c00e80ad05d6483444980d505ee0c242a68dfb1f7a2e2c337877505d22abc53d83830852051c11986a281c33f0c0978fad015a09947e080e1233a15bc7de40e19f1e3eb400e80ad04ca3f0428d8fc31f3e04bc2a5832705ee2a8c3ed8a19017a12cc135818701c23c92193c0211f8602b42a584f90abe0bf405e89f1064d099609782651f1e0b16011803c84cb0b147e18fad1f3e0dc41328fbc858b04bc288802105d60b14449426584060bf400e826486e33f0c0978f9f11260dc4288802105d60b1606a811f02760b121b8c65f11260bdc056854b09fe23844a087490cda1d940d84369821a39221afc511167d0b562888ae6825f04bc7d68e491f3e02b416a8fc10a360d7c7c7836905ee2cb458a8fbc86d339241af868f1f1d0d7e056851b06be0bdc100801704cb078463a887521b222e42ef826521f10d7e10080ad07420b3439642d5825e3eb4511870b0e76392400b8f9f015a3e3c44982f706be3ef421c8b2d225a293c349851306e20c7c3b7889105a90d7e72480ad05d207a2192cae708322aba174c51105b70bac573412f9c923e7c7e18fad015a04bc7e081d38a961202097c12f14463e3a09bc49700fd04be10080ad002e153c17e8d790b7e18ac63a887521b20dc442088e70bbe31a40979127176a140c30581370a2e0b543c6888e831f10c4089418b8e02198c0c740ad85d20d7c0c58fbb05b6008c01e8fc1015a08f4933870903da14a40e986510eba15dc7df42e983160b6c7e182e91f3e0c9433a89ec864b062c16d8fc30aa63eec011803d1f820d7c7de87670e1202b49338a471f5a10bc3a18c530af211246478c5f19021ac47df42e98aa60d7c7de82fd06490b6e7dd80ad24ce144472482db05760dcc17b8f9f05d23ef4596858485d30b6c58a818a85b702b47dd823d24ce1c240c58fc306be3ef452382db1f821d9c174865103a50ba67248fbd086e3eec05692670e120fcc2a98c53089a102c32e42db8e12199c17482db0b961e6c39b435f9f76062c33181d3805a29b20c5cfbb015a499c2c2818b03a6) (ReplayFast.packedGroup 6 0x14f645a81b08473003450182391fc61ab40d88629222611747e683c78a9a37e213cc42915d908e65018279047206c400683c7072a149c29ccfe11fae152c4ca43958dfa1994017853d025e0e541758539160a1dfa30fc661055d17a645e8a1d118d177643689da878f06c433082790472280c00682d70c52444c1e382f9090239521e3c5dd0bbd09e611c81b1140609e400683c708bb1c24299845d22e9104e33283ef235d10460fd8dee84af14c420883cf0826183412b42798cc200342f486ad0c1622d47e5806f0c5217fc407890f122e3f243d782791c96110c63286890a2211fc38a86c10eca1b8c34e460b8dfa05ba2f4c661136e3f3a11cca03001a3e6c2938a0303623e443058f931f36003435685e91f2e1d9c314890f04ee34c438a82cd0a22084493382f7047117a629883cf148217a414c460b9f22280c7cd81b11f2a023c8ad8a6b161d16fe49582f7135116162bb8e4c8b031aac4e445778c9a21b41008015007e107687581be84cb1c1c3a341b1801a280c0d882651f72149c7db4279840235e2132c1b11f6e3e745018fb9001a1ab47c68265015a3ec2132cfaf07e63ee435687090bbe437c7d982650b1a08f42a08427126612cc791828d0cba1b8456b827884cb160c7918ab516b60cf44ef8fb48363280c0068265036210747cc44ff885e13fa20ecfe31fb60d5e35685f311ae18a488985ff21d2166c2438357231e10746fc41b19406099400681b10a4e3eaa0d8c5771406099400681b10a4e044e7eb8203085e152c089875715523f820d8c00d0a4e06c217cc54b1bf106c600682d70a96359c6b186790bbe20d486f8941085a10ac21384b71fba1edc28d85171fc2308c47e865f0eca25540d882f90ee515de5018265001a15a67cd85278d5a152c594448f8d5a202a132ca03001a09942478fe289ff1fcc400448f9f323f6c2438fcd07e61ab42ff85f321d2235c92d80431ca63cbc529848f1d961bec12a81511fbd123e1f981f714a63b2a132c2651f420fcc5018fab001a1ab47d284870be622e446b925b008639144178f2087c70fcc52981f71d790996501800d04ca0bdc1f18f911f9e1ab401f8e4b0be6235c2ff90e90bbe2504037880f03c207ec7e484870086463c793842900d23b0c5448a5904aa107439f87870e9511c65298f2887c7280c00682d7001a280c1f185df21be0fcc006870903ee123c2388ec714a6154c4998f2a89e73f74766848714a6010c798448f85ee00fc0068e4f08e31edc28880e708bb2a8493343e39f361ab42f988d70bfe43a4037880f05ee435413582270df63e5c7ca848723d20542113cf9506e2089a1e3cfc71f9e080c03783b7901e35e21b8c487008502b610180ac86d32294726435f9f263e6c193c6ad0553177c86f842f077d0996501800d04ca3f3c356806f0bbe17fc2f9880f21be43a446b8fc9090e496c0218e4b1e4e157c2a982fd227a316c60a84b304d643d42554265801a0b5c1548264861b10c443d430b8aa624ca16bc6ad05571aac7ee42a98c9a21b410882cd12d2093c2ef90d922de316a132c00d1f223e6c35685ff0be643a446b8f95090e010c15442279f2a121c92d8e431e3e0fcc113826521c50aa678f8f95090e496c721803307e61c24007822704cb004475d80751b1108e62a08888844f3e5478f848714a6496c72142238a82087e2148aa68217163408541f9994e091a0fbc48914b2361438f41b98a36063e438845d089e11a441341339f1a3e4c2a585268217150411e40e194a63afa056c2fd12550116101892a807f0804495400d808a19d4022800d01c20c2c01f400d801a01140708133015a3eb41f78669236d02b600680450266038437f89f71f7a02b42178327001a011409983c7021504ce070803f801a00fc7d683ef0cd2468201fc0ad1f860034022803f1f7a15a4288851b1f82199c37c802d180900fe0068045015a17e42388c6f1c9204347e0400d808a00fc33a800c807f06e41858044801b00fc54f80ad02663f047e181b905ee063c7de854b0dce251c8ad80451f1e1d9c1328e49006a00341808307145e051c5ae822314720aac2148c6c831f063c00641b9826600341f7804501c206e433b91b70cf6218c14389e10af618840f941b9808a19d40998fc103723ef47e187671f1e038400683ef008a02b41328e49006a2dd48d041b9801a0114338818f98a20382099c03f153e0114006867501d1038654f803e801b01147d680e1001a3f040c7830b0265063e7d680ad001a3f0428d8f8f003a380c7de4133815a01145438368801b0384022830b1f1e3eb40708045015a00347de8133006a39245688fbe826745cc022400d8dee011433b80ad0eea0644543876121a60034724854103ee07e41548431076e381c28883e281c302b47d68f8f008a3f0c09982f701c23f0428d854b0226063c89387b9085239244708fbd044e2c8c4a0867115a503867e1813305ee3e3c7d6804501c2392401a81b90cea0dc20dcc2f703723ef40708e49004200740228329043e02b406a82eb2412482c70141b9808a19c407089f51c910386056854b003a00fc6a48d4d0862038470388bd1186144c28b90e92226251420085030e961e342fe82d7091e3efa099cfad1f1e0114056813311263f04089818f085e39241138fbc8267011405681331f82044c0c7842f1c92)))) (q (q (ReplayFast.packedGroup 6 0x69e12784d680d301a40c0c373008d01a600680690302089c7d74181808e00340d38fb71fb606041488f2e834f069c023800d05ae085400681a700d20d7c00682d70e12099428888c5047109962868aa10a1508e67eb86ad003a0fcc2a992510be627140fb915b1d8a24cc23841a78e0a01a4023800d221a2ba43358495034e3ecc79183770b05069e00e81a70d56007417281a79fa2117c79540e985d6069a034c0e9008e00340348fb71f721ab410ac5df21be154c49982911e4501a60748069008e003416b85f322b622e446b8215090e463c021828705224a4c6844215850e0a449498f2b1c9e06ee25c8acc825f2edc2ef40e9808e003414a8faf1f9203a425c82911e4d03a62548f2700f20e4a034c047001a3e347c880691f361ab42f988b911ae3e54243925b0086390c4d38f1e80d33e3400687050471011e00680e900d2280c7d586ad021204bc02380a90376000423241bb9f4e3e8c7d5859b0d5a350439d8fa50f5e18a44ef846b0aea243c4b084d1091612dc8cb83990fd21db428a8714808f3eac2cd80471f4e3e940dd80791e4215346fc88e311ee2ad20ddcfab0b361ab4235872308fe144453e412f821201a450180e91f4a3e8438083ef001a00bc8ba81e321c616342c18f20821301a40068a0302123e2c7ce8fab06ae3e92084c0691f163e740748fa11f4a00341f9810900f201d47908ebd14a60c3472241098e022e42054c3ef0cca0852034c0a9055601a41fa83ef01d20034097802504ca0b5c20c85df0bfe436488190e30596042410190f703c209ac17b81bb07410b2e7eb8fd114de3ca2084c10916d104be074870301520aac034800d091e10f409783df05ae177c86c839b1caa0da42cd82f7241a0b2c17492a887bf080c27983df1c9d13ce00a8b66891f3e4c084812f1f2d10f60068e4d0e063f44355857687bf1aac2df421f8b92487410f92a683c71c04017853322ea142c35a85570aa902a6155806901d2003438180a903c60f7c7e38fcb040609947e782d70c5224ac7e4896105ee1ebc90682cb25520cf44fd43df81d21c0c034800d052a0b5c21e83de83770b348f481ba890b18443ae443d8bbe437c29991750a1615042ab84250b9210a490e92a687bf003403480e90e060a5416b82ab07de161410183df246a0e6c2ff9103130248341e18e1687bf0e6c72741e387de19948b640a98e0600347c88f9303c60b5c2ef90df07ea14cc285843d0152307c72141e390b61c0c3ef81e286f7225c2394311802a119215dc59b13ad0aae074806901c31c0c0b7406981c2280c03484f901d200341558f8d00be3ee47d886ad0c52444c2ef90d90e0622946fc82f70a821d8c3e8880d067a0b2a155c0e901c201a4501800d05560aec1bd86ad0c550ba619e87d110190aee27c800d1f3609b42478f968557038403480e90e06280c00682bb003a0aac35685770bbe17cc86c82eb074247c417b830306120ba438d836904063ca41a480f685573f5c101801d05560ba215dc70309f200347cd826d092a1ab42fb895f05d6035419e87950f5a37f439140e1940601a400680e11f7209e635682758be6239c1e340e1940601a407480e1003a003416b82750576166c405831084eb0b5c13a859b0cbe1dd400e82e903f609e435142759fba06c4127825504ea3b321bdc01d05750c461ab8fd885773f741ef8fe081c313e40068f9b04da1ab40708f94821701e450b40e190fa17dc2f98001121622e4242406980d203a45018f8d01c23ec4101800d1f721ab47d7870107e600342bb864d0be624ac723886d22b60bdc15d83a10a820b34499831081c33ebc7c68fb31f720034356870107e615dc2fb85f31c8e234c8ad918d0cbe3ed4070848d1d7e294c1e18f23060624cc2a082ba81c31ab40a8804304aa03847914069801a01a408582279f223f1c3218fc8821701a40068a0305ae03a4113810b0e020b96243801d07e617cc0fb89b91172235c762925b008611c4726410b8e02003416b810a844f1c041f9800d0a024632034c00d140603a41138f911f9e3f2416b806884eb197c3ba87030f6a092c90f82e506921cc42f787cc80d3121c00e85f30bfe22e446b891724b6463c021837b1c9610a47938fcb02a2093c12a8ec30042294c03480f3049609241198b6f04ea028a1e1c7b5139622840a34227940603a4113800d05ae1c040858487003a0fcc33c873b0be617fc2bb86290f6e07dc8ad88b911ae245c4b0851109e6463c6c4837b0a161434215842d0a82155c2c684270b9212dc2e786710cfa277c3d787910d820f0c1cc87e88cfb3b245298c448ce31b2470b410b87e617cc2bb81f722b6235c7278ec714a63cac03c84b91266042c23942278e02003416b822689e70b5c2798e548a0314047c94643803a26e231fc5df1a6a17fa315c6290bfe444c881862b040626cc49582cd163918ae5b18fd28c430bc4573453d917e01a2242c6ab07be0dec7cb43df8d56146c0338cc0862306fc791801121c5099637f89dc84733e5435582278bfe17cc87488d7044d078e188911c8363121c355801d07be144424281e30f5a0b3455740e9801a08e41328fa101d23eac2938fa881d308e47d4853d1f4606c4074800c84cb08e429e81b1001a11747d48fa301d33e9435580e904ca3e9a29ec2390362003429e8fa11f52198421c86ab1f49) (q (ReplayFast.packedGroup 6 0x206c717801d1c65206e00a80171e69204e409801500323852409ce2f00263aa2406ce7300263bb23fece4500263af23f5c0170036050c70d47e999e23ffa3e7ccd11fc91f3600c8ef68f7b0984133406780ce100a3dcc6ab0d5a421a3dbc6ab0d5a40923d4c6ab0d5a433a1d9c7af07651e9681387af20451e860988f5e85c31a640a382e10692172a13fc14704fe2d723a6c4550e991e7635587978d5a41723a6c079168918ae3a690588beb1aac82c417d8c7205f22d6c1b70c551556038855480d303a403442578cca095a09bc01b026d0e26328838882bb0d240ae428387a20a0a19ac3350b59052624d8148813717d404d40cf8012033a172c02b05c9018e03189d88f17127c3d0434380ea0d0a297c8130a5d1e1e00b92c081b703a406d420f8716083a3bfc5a106f518be38486ea8b5721f47a5417d82fa48520bfc62f02fe16ac0b4477d891220023bace5d00263b52358c1890d611dce24390108edf0fcc417476d851a2a2a368c59d0e463124368476b9dfa294c74247698f2e312439446b980f61cf22f4cbd90bd222e435c47598de209a2227c00711b212248e08d85089d1d3e434864c8e930fbc43f474780e63bba39bc54b129e24e22f7cc650bde1a22119c23315091cc612a8497012917a62f48bea8e5b15343904469803a0064778446788d2119c89c46d38da61eaa2dcc367022223b498585b914ed1c9e326880f18b51bbe37f87df17fa18da364c92f07211b062a680bc81ff1d9c07f46b98a8235a408a46b78aa62652359d15b183d1a6e2a0869a89d31f7c33984e913c11ac62a982fd24bd1a7619e858d0ab91a565ce86288bb32ef42a1d1991af11366368870f0bbe1c8c26884b721be176426c84250a86479a349c03918c502a61f79221015227fc5048ab28d1f12e453f467d814e2f940a346378fbe1bfc31b867b8f9e1e92338c8d70be50ba617485f286e31aac1b8464384ba051a296c52d130118ae0ec8201138117be2888b2e8b7f12342df45cf84d643f22dfc6ab0f2d025604a86b88b770d8c92a458b80f601dc5ff448b8036122a2c2c01b147515a600d873c893312641f44557806602322aac01301ca10dc1028539a61a1ae2290c431002e220a283d18f21f210a4288858a882f105c04644d5806630ca156c3f1244219ec431857b055a11ec25184d48a033cd400d8ea889eb3fec00d8ed889e73ffc00d8eda898f484c441448b885e122c04f43cb929e0f2a254c5f3092b239c8ad854b11b9123e21889b08917484c99f4471832204c222fce9303223a5221ed13b08f510663ee89928683144427d8340882f0fc45294413904602321f2d15b11ce0f7a1c6c38d09e90f8e2dd8d8087bf449c6148cfa873710c44d88bd8872b113c28385a4870701cc03b8eb286af007420441338aa604ca04ac0950ff90d4617e8b20864f007400c8ef2835700ac250913f08f619840d58416862b0b343fe42e5862a194442e802b05c90c56328885d223644fc0d084c6862326ec3da84c9029a2ad414686f5062a1b7a172c4a111090b5e4ac81e0855345442ff413385fa200a089c00d006e068c03080f902261ab432c8f911f260aa409983751e3e20d421b887f1c85044e7cd8fcf0ce63f8c0898fb91f363f8c1ca8538823b080c21b811d21d61d5a079c67301e50aa63398f98854b19d47d0429d8b522c0a142c6751f4503e607c803680c300dc339806081e719d47d44061801a00dc14a829d00c20a9414286570ca203ca142c2850d5a19d47d542a5806e195c3288781053a018414a800d05ae080c2ef90d902f635e47db4061801a00dc14a8f9b1f320a7432b8651064e0182079c67501e50a7600680370346195c328829d054a195c15486ab1fa10aa61728fd0854b0a9448e8f8c854b19cc7c98f99054a0aa214ec7811f610a1621786570be623148ad85111102142c2a08c1f0cea39141f18f20848300942e241a38cda00da07cc65713b903ce3c08f9c80d3036c09f80d507064bf2030c7811f19011e4978acc806f011c1b9803680b709040f9403786ae280c0348047001a0f7c01b805b1fc63f340858f2e80b70e6c02d8035082601843568fe11e623f5c8b9855309721d9c17b8a5080c3009401a83ef0bbe17dc86f88d322e60c1c0d186530e4e0d4202dc2d7062100de01b869515d20f941428307053a083456f805b00c203cc07c841719ee47d21cdc29107350f7e501845d00d1068e01a81a28743154c4444377a53608a21abc35700d2011c4f38a03001a0ddc1cd82d706223cbc7f18e531f9a01e400a82ba8623177c86f830b1c5a0c44793439b9f363e6478f83751f210dde45a806886d3154c390435f8efa32cc19982c686af0a440234351855e3c9a186ca070be50ba68ad88d70e4d0b2e4ef8b6c8557320c2f94265802a1cf211cc76704161a12113c541021f043c5ed418180321cf2034c18100d1022628186ad129d01a602380690112089c7db800d1f661aac2f9915b07223c8c1f282850d2a14842708248844f0034113804704723f8c2cd86ad003a0a440068f2f0f7a01e41bd4239803a152c293872105223cc2113c01d008e00341138fdb13723f542548f2f00f2053a113c01d0a96119435582910e423caa044c069008e00347c68f990ad2152c7ca86ab090e02244e18f1f1c861484142835d06a22d7210ac48914b1) (ReplayFast.packedGroup 6 0x5241c4479b8e0214cc2858541144115ee2de80048713199429886fb14820f3c3c583d70b5e15842bd83888f0b1f741a347798a3604da395c48715c51c9e31e933d1b591bb637e86ea8d0f004c76946018cde1a822f0c9df0dda05420c1c073000d033e23d80cf0c1e060c2e3452388f246242db87ec891710bc2284477802e10c4228c5df21be10946b88066880b039c95b823c87bf1014213847f096611da188c54d17590a2612789da819729c4065930a83b701d44e141238026267205bc3f1094224b489f40b5816e4032043c087016a280c80640b5810e02d405bc6a9200d021e05a808714063fcc3548fec810f02d450180b703b6407c04386fd0672400421780d50dd63e6c2458edd06221ed47a0815d024640aa0aac8e907bd021e5019017203e40a40438b532001021e5019029202e021c0178b49094244fc4dd847b1342131414483c3074618e416e881708a21052043ca03203e3b7429187030ce62bbc54792170dae44a47cd833d06923d0441980a701821b74259914b15f2062405888c1010e214c0aa4523940640ac2a58495128e1c9a0edc0b703b60ce437e86a90dd640447fd90191f2a10bc88441db8d5202dc0ed85228afb0bdc5464523a0223fec80c866b204210bc5778b4b0a96408a0edc0b70d5240440ed85230e062bbc36b9129067a09c479d45238d5240440a08a030526408480c90230a961d9c8af84950966251c8c4825903d61d1431887850ef232120edc02f1f2a076c54783610c7a36b455a828b1342192c2508a8d267a0f6418740b7816e24444b7833f8f36036a05bc33f140602dc80f9001205219ac57781992055139e38483370a520b74395433f8d5202dc7fd90190cd640845778199204502de448896f12220d541a480b7266a26dc299802f01b2046c328912924ce139c4cf86f30afa11e205bcb49120644fc29984e6816b02dc802833f200602d45318ff4816b400c291900b005e1c0c80185f311ce456c2a681251472072428184b30852144420a80b50dd609b2291cfe7200a20d4214868720120bf44b2433fa00a35dc1f98709107e3fd421785f3100e079c3a18857117213443008541047a499c2c685110a46019c72d800110e6006c5298f370dd6003414a80ab031240342a3833f02ae1784491483f8e1217cc8ad883f201614cc017917524ce18342a08425084e10a42598415016a179c37585c8907f3f9c80289a91cb60904804853324ce150443144a5886e129240cc665055d02de2c780b68ff710c400b89b08e4f0bf4373458f8be6239c2a6884d02490b2e1818930817314cc01780d90ae61e2c27385af227e11e44cb85870fd902de05b900f1406407c314896112de244419e858d0f2a1eb406d89dc816f02dc7f482cb14ca02e47f245558c3614a44d742cb912217cc45f8e571406155205bc3f10e4e0b2c05b858f1fee1fec4178f388ff7079c2598743085e3e4450191891532096434586330c221ed409191e30dea488a2c7c7091032163c3fd4819903224442c6896f067a17cc42b80aa90331c242c78f8c8ff70fc44178f3488c31ed40ae40b785961c9c11d80b71cba3fdc21b81e70bfe19344d484b311f2203c2309014816f02dc3fd44618ce61182403c5f322b622e458047fb811a1fec79a881b086e268a05bc0af262a02bc22680b70ff7201c72c80b98e8617cc2a0898507fd02de21b8205166602e440c8bbf04d602dc25f82492432293205cc205086e02bc25980c3017211e44e9895114990b2e3938a03059615543fd808b1e711fee3938a030aaa3e4480b83f500ee062480886290be620fc42a811706a240543818aef16f21b5c19e80ab02aa163423d87fb08fe3b5406281508aab25bc488824101160cf42c685f30c52215c4b0855501563d0479e8da91e7515567cd82770f290b2e501808d05963ce47a0896f12220cf42c683391e7a277c79d42cb8e4e0b2c72e8437040a155449b85f30bfe19344f790148aab0fd48098b790dfa0f5c17285551da90b2e16589110b1a25bc19e808d13d90b2e488858d12de0cf41fa8a0307e23e6c72182cb246a26a47cc49efa2b623e44078673094b129421149ed807215740088d568e4f2244547863d202a09ac39349e584da2bb24eed01b13be40624edc47f02a1274e21b8a68938f0d5407b41498a6219940a489ae891701cc24549c380261cf245fc43722b622fc21249c1894206b489f49a9962e177a4d3c431002e268a2c7c5df0be6079c86f88b90966163c58049a3936217ca4cec437113d263603a856885970b2c5b4446b891a11aa2f8c11f0be204624bfc07900ea3ac2462c8c520dd2566354909e92ab1ab43558a03216d254e00e801b1d9d253e6908cbe929310a409742e1848a0b82498c2df058d104603a814e825f193440782fd1af210440974929966a01ba493c0292249247676880751fe9242673983af1c89113e00d844e91fb12241d74763a32a05a21d8d2ff032e0ec43b148f780e21cf246ecf050d523bfa462c6a920d10b8618382e0917f15048874897a002006c76e48918b7a2442447c5a9011d222e354903e91130b343df48858d521932439cb931dde00647fa4871939a01a2431c2fd1111217619e89de90b73f9400c8ede90a3400400a8e80908f1fac73380131dbd1f3e61587ce904f3ccc00e8f428a03140400e8b409037))) (q (ReplayFast.packedGroup 6 0x1a5c491826d078206245ca819707a20f4c183805a80830dcc020862f00b203ac0204195947a09d4075c0eb147a065205cc4070171016e147805a832b19d4384828704fe2a840ca926684ff08f456b8404832b18240ca42378e1215920cac5e505421722075c6750642035c49d4059852a01060758041032a3d8402c8a031eea0074037877b04ea3c9a0cac373008203ac0ca8a0300b208dc13f84b900f200740ec90bd0efe09d4152427f8d5a0dcc85e423786e642520caca030e7603ac0208059003a09d42d2892281d7065402c8041003a1d6c07541b388ca119c4f48463016106560ca8059008206cc7b4836b1c6a043418d8f66836706540208a031ed609d449188a90841065602c801d0e5a0dcc0ca8041140642ac2a6855f15ca09d449183c114cd065639d804100b2007413a855f04fe248a075c2751245010602c8041147a0dcc33a801d036a0a1c94c8a4916ba093c06b81f303f60d140de822510d621b42478b0b1d1d035e143824d149206d418082c1028e0ddc29b404180b2280c020801d0a9a035c3e5867507e2007457d83731f0a2d6c7bd40d78a9a00743e5801d15f619d41f880d71efa2d6c7c3404180b200742a687cb1406016400e804102ce01dc00e8afb0cea0fc41b9827501ae3f545ad8fde81af4a641278287049a007457d86750b1e0d1c354886d025637cc29b81fb058207ca020c3f1008201dc57d867504ea3f845ad8fd6808315340ca8373008200d475282750f0a395205bc63d02d6035c8c44059816e01640758f5506e606cc2538964836741dc1b4906481d7016405b80eb1ea606cc253881a8367280c50a8f5e81d70dcc02c80b701d62b9413a855f0a9a017c49183c103122e52075c1b3002a016405b854d065e12e411b83912272230c2c6859d128a03ac49142378cea08dc73f432f8cea08dc4a841b380b202dc50181b304eb0a1c31e41b380be248c3ee807713d2236483689992119016605b81b31eaa09d41b9805884eb25942d9846880b341dc143824d0c7a0cf47d785530aba01dc02c41b3816e06cc50189ff0b1d084e0398f2283670dcc05b81b300320054109854b147a00041f88287163e093431e8e811c8e0cf468b42139cfe00d410941b3816e280c143863d0a9a055e1ac8fb91f6e12540478fb2816f06cc4f3801504ea38dc05b8e831d221aac0ab83731d29055e2a982aa816f09d400a88871c6e02dc72581890942004400089bb06e644fc23d921b1d2a12cc2c6816d227a191c0ab4275802a004419787d71c6a38ec35584b71c7e1c9413a8e40896f328c2a582af106a21e440c85f30bbe19842b58e3d22b6239c4a08e390a32109c6fc87450dce10cc25b8c208faf25d4409432f86e6005434b8a3d0cea0044143863d0abe248c1e089dd0f6a29241268355028e0c040f9832f058e194c3eb8e8b13e20c423ebcae50a960abc0c489f50b3a2e5234bca3d019d06ce0d981d906e60a1c51e80cf0c7a0a9434b8f611eea1ab435c4697947a0dcc2d2c7dd118e23642d29097110a42422d2c4b9133244f485e41b393ce0dcc1438a3d019e18f42af89230b4a06cc3ad8f68836728f40d987dd11d2231c3eb854d183e4c8c86445a5947a09fc0d9875b1ec638d47b58437221109fe2a5828715ca01dc2d284b31bc6062434b827e8faf3a944f78e8a8e0f153c68b4237806a08da13fca75169908de38391c716320c0413f42138fee3bda0d9c675050e05bc524824d06aa0b040d98212819f0a1c1268355253229240678269253608dc3eb8de29237220c259891b08f129660858ff494a33fe40ca80351cb2153460f915b011e3fea30ec8bb118e1872527c371202129367cb810d1c851bd637a8de28f6f168461b40b58f6e02d2523c02b094226ec89f847b243613142f580b70b8d290617486530ac928ee2a69322946b01dc0388ebe945712e44a14a21800e055250bc48d13592856356846482cf15340b34155918e0552509c6ab0d91084e109814694171aa42c749ff9ebe1aa47ac49fd9c821aa471d4565897201e415585650e1d27ee85586a9214527d674686a91d0d27c675286a91d4127be03c84b906f7166c356837a8aab09540a843e38aaa001211cc437047105261f1814893db1f7458d453787e2469a020c4310a6e484c02049dd802a00644438ac91c3d276e1f98c62933312e456349579e4e01cc75844e1805e1382496c9570ac1138629991750ca6106a253c035032b0a1c94c917313321384126416582ca129c0b440cf8942033c8a480b8819f0fc4250913f032a24b41f884a1227e065406789028127095424b809293a71aac75149c39ff2006c76b46878d0e396a048c07116f501262888121023e05b409a809107ee012205fc26b017d26c638e83ed01f11cc600c87309353007400c8ef88f9b00743e647b38b421eca4d1c019002a387a4b2c01d12c9025e04b820c910f006400a8e208e97221c3a5427f945e09fa4c2c51b1c05259600a8e7692a3007400a8e749263001c1a344c78862131c29b46d180f61b42491c675006d1d1e03d8746854b0a9401b48bf8b3a27a2431c437154d1f063ee87c090ab195c37545b3806a2f12153c70906c22ec43df82a7261616cc5fc433f867e2442426c1e308b920fe7f789df1fd920ce83390008f4f00440a1803519961e9a24ec70108ed0e2624e84c08293) (q (ReplayFast.packedGroup 6 0x127c24d83a50fcd125605389d1091f093412d835b028d118e34480cd16d62a6a230c6ab05d110fe03a8566881f01dc38340938032024a202c07508d50ece35483b287a70f6427343b187ea253a094c6ab02510dde4438774864f0c9c4e1437593461a1a1b9c041104d0dc64a9885a82bb1c0c0ae4369969206aa165c6f705950d160138918813713c404d41a981d63fa2002c0af000903ae1488040810306a40404069940600140758f3900d200141a28f3706d23d021b5c8690c390da600280eb1e723cf479d835f8d5218a44b0834f922225bc2c688f2868b00147a080051e7a3cec00280eb1e720f344b087090dd63c7c2d08da9067a25ba075ca03000a03ac79b8f4114163cea075c00501d50cbe40a83670c6d09f613e9234834f49841d841098c7a093413688f2819f11fc0d34005800a0104067810914060cbc80b86ad0dfa1bac7c8867113310cbe8018307010d0c6e4978880851f48c4043428986c6035211bc4550b1a167407c83670da60442084c005019e042450182370972115414791390dda09b211bc6f708aa1bac136868e8213280c0678041046e0a24043866d060e40347fa900b0a961bf437581092646262c47090df084a0fec05a86e8860f19b41f88b5a854b17cc8ad842507f61ba2144c673019e1bdc11b80050082021c32f91190dd60424136807713ae21cc3da815d01a909fe1a78d6c846f0104067860b010d033e50180ce844b005c26341f58c62131429141dd9342286c8fa4157a2b6239c1d440cf819e0014020823703ea089413f8703151e1b5c19e81570b1e07744f684610689055e8008ffb02ae277a13fc2a50b1d08960fa822504fe146c05a8a8f04da1c8a0fac6731fee404c80b90110e061aa404787af0bee235c4af83710dae021c19e83490f26485c0ae87d103e908de0678005008208dc22a80870cc2369211bc0b5046e0384043423780f212e42f9870f046e281a13fd02902164022112ca592001033e020827f019e001418d8307044a0d7c1448ff31fda0cbc047435f8a960894144832f10ea26d425991890b1a3804470883b068f316c0618c68868b13d43548896865f152c8ad88e71b222b147004289854a12a2112cffd20023fec112808f0842456c7c682891b210c6e8099017202a4044047915b227a12cc8c484790b1a11fc2f0427f819e001405a85f311ae09fc7ff900b06e2408a13fc0b50be6235c18d88e704fe152c3648bb51fe90c6e7fb8a4f20050c5e017849b093e0e8c21f814a851f042c815427f84fe4022067c0050082033c7f98fe91fe20dd47f3808703563fb4354842105423e2a067c005019e0a3c80a8307a056282c811428f800a01040678455010e06ac330802f134211fc147854b054212a40ee8af30603210c1a842a5a0521aa481042a180820d8431e8dad05164cf432583d9061e0b0a147c66d2026405c80886a902a217842ef824f0b1a09248c4826b09661b3c6794289896636b41448478819f010400280cf010e402c330866d016a0652067c4b900f2033c80a8575205508de3a8826c819f02d406786610d9201e425c90110d9a0ba4246802b1da9033e03c84b9016a08dc147875109721fe436480ce851f403c1ba901e84ff404c1ba9028846f09b489c8caf0e1d01661f987010ce6197402c89af0c82126c4bb40598a4a103c4bb400580b202e40024059852a01040028059016a08da13bc58d08d9016645a8086800b0a5402c8277016a00142c680b50af607741f987010ce619744b7833d04fe0a3c2ae427f867a1aa42ae846109e909de02c87010ce609fc1f9865d08aa01040438191000a16342f985f710ae257c4bc896f067a09dc0558f9a84ef1e540558276851f09f444b427f80b21c041f98041231a09fc7f386eb00c22c4413e887284ff1c042b2427da42e0f0a13ac529132d089680086a91ff507768ab8f94832b154c4a4889c80b301640ca80b512de0cf4488858d0e121bac112902b03ba3e6a112c96f067a24442c687090dd61aa48118f9503bb154c13e419580b2010411b80870cda2c1c2fb895f0bbe20ec38486eb032a24444b7858d067a077481583511f3507763ca87a506a209da0dac35f12ee295c30d41958e12177c41d86eb20160d44030405980823fcc384805901af1ab42b240599fce021c488896f0cda2c1c2c6833d107d0106020819706e6016202dc5f30aa61aca020c04101ae0dcc02d81951e71065e1b9819482e3244434e896e80b70dcc06b804100b606547fb405b86e60654020837301ae40542a98a3d04ea016c7c883f108aa01dc3d3889f100610c421782f71cba2a1c80740d786e628f402080d71e7e3cd413a8f1f0a9e3d0499188e111d2437c5f588691c5e3aa42d98f3b10223cda06bc04101ae09d47cc8a3d20562f7413840d784ea13e402080d71246280c136854f0a06238c4298bdd0155035e25380d682af3e342cf900081af280c02c8675008209d414380d7036a093412481f3062e05c411281dd02ae050c528883282af152c0208785149a055a02cc04100b23ce434b8f37140603ae13c8f4080b3010402c90150d2e28f402d40cf9cba0094174405b995e400c13a826d0aa62f9a02cc27507de19d402c8661234201042a6855f00b6248c13683c103122b945ca405b87de19d402c86612342033a02cc9e71406157c020854d0cea) (ReplayFast.packedGroup 6 0x42401f808b035600bc33089a108fe0564150837702aa13140fa866d23121844370826b012216a43ea8e97011e3a42150c2a11ee9056601f81d902b10a867b88f6f0aaa3ac2045c33901150a5e0538a3f049103ee30782970c7603ec2e3817909bd0a5e3078ad5005e0e8c901841500ae046a0aac02f0cc20c5c4d040c180e6059a045c03f052604240ec8155011605640ee80c103020a5c150831d003215344b685f30d523c5c78a89951e210c762c786a90a9a059c1ac8d268543022c0ec815903ba0a5c5058fd11fb61adc7ec4297852e0a8400c8f1b1e3a15344ca8f1285430a8425991890b1a0c741a0cb3513250c76864838313d10a5e7eb8fe10d6e3f8a060ca8f0e06485c57786730dae069c1a480a7126a030436e84b3052e0c742cf8a7e863b0c7400c8a0b1d8d0c762c786a91fa201ac795800316050a5e14b858f0542006478c8eb91e2606241018b390d5e2cf2150c2a1166a231c8a542a1870602c214bcf311d9a153400c8a4483bb022c01784a1227e11ec4dd89a115aa131490183a307860b74090418186c238341504159805e022c330866d08861a24070836903ba126c262806523121844370828b02ae08d418780a70692241a0abc6a309c601b20aac03f005e45540ec808d007100fe19c803f02b205548479097212604241f786b7212a09f45478efb001a0064039888f21210556084835b0302056401783ef02aa438c0ab83c1001a167c1a0854d0abe4c8c47088df11ce437c86c9103084a43dc581801904d6080c5e5800f04920154028824f15822a0c4c7829706390d060178157001a167c1f7827d0b160d0400c88dd0795055e3a885e102ae21d20aac35b0212080c0c0803f02b200bc1f781d9047605541e0800d0b3e0f9455a833d0a4600541ba8e8904fa34bc4ef8ea08a472c0c4738a3a87cb167c101802f05262f4c1f28341166a01dc454864c82ab1d4454785b302aa3a2a1f2c0151d0e1ebc74443418b3e080c2d4867f000e228c3aa886b10ea214c47482cd037a43dc91f85cf06810d6e0c08109007e0564017835b213a426435484f508421d44006435b87de09f45478efd001a006403990990d5220e20c0c15921520564084803f213e080c0c083ef04fa2a3c782800d00324294039852c830334bc8554159867205620b6c35b145a04ec0a341598b02148c1f2803f02120fbc01790e30d5a19342fb880f11a6169402285e105ee05644bf81811d8626647584159901e43dc135886d10b21ed459a8249049a4a74000824f067a0d544c78147059a04ec16381190cae05b401b85a102b116963568f6d05d226643a88fc68b03042401f83e50a4616b4356883704d618f4356862912c219342ee824d1d223a4c725833d0f65148e084803f07ca42cc01783ef0a463a5c8718f7500f2160478780190c151606859810907de09f44aa80ad2179148e00a85b31f9e01ec3538b0287cb09e401f810907ca16042d2864b0c6e148a0aac1550bc1148e084864b007e169410183ef005e438c326880f0bc20d0c29186470d923f8a325c3ef005e438c3398a8f006e0d0c2ce86470d1e22a2323c59d0d721c3c00c84b91d7116961f7802f21c63c4c7be801900ea12e4058458187de00bc871827d0b02169431bc6ab0f521adc86645a5805e011427a82f70ca648041e145819efa430c50990c887cb00bc2c086470c6e00bc3398a8f006e16741f285a48c8f3a7478980150b6601d47eb859d07ca27a4864458187de09f42c086378c6e1aac3d490cd08163a8a31bc64d101e17742f08ea50e6e39522c0ce9d0b02430a305c9550e791786465863c8b4b3a8c21f8e2a87cb167403d801511aa1ca433f88a3059a214c8f8833d0681068e166811e807f182c330810907de0f9401f90972126068c344847f212219b43548151032a095484a827d1df5068e08483e5007e425c74190910d52272201fc3e5007e19b4330802f07de48d487185a50d5a0ba40ca8f72807f0f943308109005e0fbc91a803f0d5a19842f085ff0c9a0a3455a9103101e18f419e897b03463a440d28e928bc30ba42ff864d143a38da2d2cf750b4a0ba201fd0bd1d2e0bf401f85a58d5642da1f2c1090cc200bc1f792350b4a17841f290e318ca22a42888aa313f6030e50c80c30fb50f961f78661246a17842d2802f0c6e1aa485183e51d0d18de8558e8d07cb0f945ec45e18b4a00bc1f786ab0d5a17848718c650a222d9455145e18b4a0fbc33092350d5a1aac3d48ea3002a06ca2d9c63d06c209ac125824f14b51696017866109e915d603a86a68acf10840064155901e055229dc2e70a75042601783ef00d2139c0848567202209e48034567a04a04260ce81088a9f01cc798453b944e0b2229bc6690a4b00bc27a419d8cd20bcc01782e703ae096c1f3819d124e0cd40a3835510ce0b0a291cf891ed6176479844f58bbe13d4314410980d200bc1f7810909cf438c0464109867200bc05a81d90212139c31491130a460f1c04345238bbe437c03483ef203e28e421b90e31cc9042603480b52026405c14685f712be0422273c661005e0fbc05a8523246a139a291c02f00d2198429180b50b360a3455a866d067a153453f8c5714b9148e05a900d079a177c27ad11321be0ea2273c66120060abc80544c79a4a131425bc0a70dbd129e24f85cd11b614ec1d2449f805e))))) (q (q (q (ReplayFast.packedGroup 6 0x197c2ef864d13922c4412d90d910da0cca005c1db05961c0c37586730016224c17580d506120d2419a80f7094d076e2f9873d11ce1d1c0398f0119263c1204bc03f012e0fc413e8aef0e061b5c1a486eb0ce603b40ed84c90e7a107c04844c988d2107e3818aef0dae0d244508673242e0f8c25f86f283b72ac414684c9042e44a204bc03f0e0619cc07681db0dd600dc4e48839012e1ed413e815d07e62ad465640978ce61c0c375803700e63bec70f834307e625c4558828d156a00cc87188a106fe025a0edc01d10e6076c832441795622ad413183aa85af1d1c5d4820305ad0e563268b351f8e2c447b6433395fe0dda077c0ef0e0619cc375845501da1a5401b40ef81de0bfe01f82ff0f6a0ccc0ae80d486670bfc381867308aa03b4375803700f6280c39e87030dd6115400e81db0782017c13e907920ea0a4c83987af143d0bfe339845501da1c0c375803700f6280c41c8703002211a429789a907e6438c06b850085030c0c16383330ec10716881841c81df19cc38180ed03b201a407781c5010e1bac558828d02de2ad41bf917f067a0a043da8355028e0c0c3bb87610ebe15043e8841709f240341368a5c850319e427c80ed00d219cc381821709923fd4136880b20122e34175841e842f1d6436e41c581de03b403485b301da115403487030dd60a34089917f007e01ec07684f908aa085c0e28989200210147fd41c587fa3b42077c0ed00d207640778087038a076c20b9002838b03bc0e2803b01da01a438186eb02de02342978ff504b63b4a0e2c0ed00d219cc38186eb15620a340b78ab506aa0dfc13482810562071472d40ef81da01a42d980ee83b70fcc13e40ef81de1c0c07681db05fe16b476a42ff85fe004c03a80ed0e060e540b782950b2e400217fc45501da1c0c76c86eb02de0a5417f8061075e3b720edc0ef03b603b433984411dad03be07780ed00d216ce3da815d156916b603a845500d21bac146816f1f2245fc7fb8217131103be076845501de01d403487030b5a397450186eb04da1d244c48ff68b5b03b4034870307e60e5401f85a5905e3962077c0690e063b5470c86eb15620a3455a803306aa0dfc04b8d568127125c07780928a7b1934436871f21c211fc214853c87bf146c8c942d785ae43ac3aa416582f216f40b2429f9126162c51488af00420a7a11ec8b922b616f411e80e70a8214441ef458b81aa0bac06d8535027e280409041bf9d36149c74e412d803a080c30e886d101e04b40df441d8406107402245898942261a2c0c8a51ead158e4cf8146877b166c2b140e987e614d417580e9145220bc2c483bc8ae30b342b845578f8e292c64b414d811a05342648ab5051a0ae42eb81f085df08b4177423f857a198c130824b0052155c1ec8385047d155e477930304c200a41c28381039e014450641dfa1d221bc0ef447d8aae11f22b8c51102e90f2684a9093211e2234741422b8cda198c11583c90de227e4350425b8c9a1cf44348075001907960f28249049a096c1d544418c9a17fc2ef880f11f21102140c14d261e132414085e70c2e1b722b1c59f0019129653985c282eb1ebc35481750bfd110686f84a48837106c8fa84410fd908161028437126d155601885c487b716848e0423f87b60dfc11f4275827a18e413a452d93760f8a291c701170d0a662f5829883e311e40f884ef0dbd0e2e00686ad1ca90e0e00b89e2862714d43ff89d9027e0e0c37d831307164bf20c5c3f30315133625c889a861f122457140ed83b21334076865307ce0b9c16482c70396123c18740ed899a03b41ac44fb805a0fc427344cd805a1332274c7b91189138e77c86a91de90c3e1aa815d061d137e78786a91e110f5635586a9212d0c6618c82f307a91336173832907ce075432982c9058e0d24133832b0669075601682e706520f9c17981d506690f2e3d489fa8653249c13089cb0ca6198c0e7921f04920b1c1948a9326350cd61e5826683ab00b4176833503a90f5696283d48983097c68d44a786861cf2247c02d07b204ec3de8afc889f029c22743438b160d0c00644858c62183424243d587aa113e2478248856f0adc0a343f993d617c21f2ca631ef10f2e87987c4872b01d4227427780361224434839511b209da1c1c53515210a76179835906ba1f8c14e43778ed63d8a1b5c01b06d50c6e25c873d0d9a0fe418d4213946a084c75642438486472a1bac26115610d6e57e89ce8487090c3774317885e1aac4dc874300020c5a04fc071013d0d6617982b9258a051a18ec4570ac50c5e5d584fb10f90a863ef86ff09d21b8450484cd0c2a1d7214ec67b0f55075e37f896713c213a459b41a78cd2129a0cec59d087d00fe501803e8303029c3704159a4d219a401781d7114e44020aac78b1381042620a85710c4e2a5a01fc03f0a6600bc1f780e7136e1c2493387510c1a042487186b50bd6139c2e44109807e14cc07392670c1a26dc3a8802f017211742e481e30bd6179c08d841500ae036207dc7ed0981022e4ac9098807f067419c803f07de00bc273803f0116128489f847b120603ec523408b807e0554045810902b22a3c0c041598122069c00c8158834f0a4c7858f071e1e3c247618eb10f5e080c35481890d6e20dc786826b0e06485c3398935034e2cf2048c09112ad056614e90b3053a1cf435490ac82ab) (q (ReplayFast.packedGroup 6 0x11e423f809f057a01a400e80c301662a64079905b15e21aa483140c38cae4154142905109522bc43549056813f027c82a8ee50a96006c348409f8166027c77540b38a9644d450840558ce619b433a865108f6462423f84b3098a1b545718249253a01540598dcf1ba200444a987eb05de125475e40b3a0aa3b942a5801b148901568c484b308f611fc32c86510186028455f816905090016091815b011201fc339866d0cea196432b86510826001482a8f4f085e01dc48d801b003a005c0618eea800b152c0028f49085e0154718801715e64944434851118ba24fc0344055858a0dcc57d40058a960504385878515e621a4008801d002e003c0028c4301660bec62c81c300aa097c168415b8246022403f86730cea40dc2a584131e862bcc42186730cea40dc5548b2082470224339866d0cea195c0919037206240b42a586eb1f3a167403d893911c2238c86f88531266307c7a18e67051a2ad4019833d06c6056c81c818717ae18d2091c0890cda195c09181b3037e1bac14241bf836606fc33a8657062e073429386eb1f5507363c18a60837f195c37580f28367280c33a81998332204482e41998d5a0ff2091c08900fe19cc33686750cae410c81e854b0dd6003414490452646238486f8a10817b1aa421040898cea40bc03f8089017a19d4817866d208e10bc32b84131e8e2a6448d80771f422bc4071d0490d52413a05ec675205e40ec0918675205e01fc044c01b003a3b8c62181a880ff19d4328807f011240bc071903b0246006c00e80bc824719d4336904713724122071c67500fe0224817904b0cea038c73580210cea19b48238673209a196432b8acb09ce309c3a18f471182230c429894514061bac36b8745209e3e8419e878d0155038e33a8673209a19b48238651007602343fd8f471226089411c8071017b06a415e8ee2811301fc05e86730cea40dc2a5866d206240d40718123205a0664733808906e206ca044c0210cea40b432b865105e60a749629039092a0ef404441998a962d0c43141238cea19b481a80e31dbe19cc81b854b206219440cc8fe5029a3d0c03881230cea40d407181991fca40cc32b86511cce0a742c781b98d5240e20ccc6751dbe19cc81b854b0cda40c432c865701fe006473380211326139c0038f430dd628d2071c6730cea40dc2a5866d2062196432b8651057a3f9407f8e6714061bac41790391f3a3d0c071840e817b19cc33686750cb2194405e8199037e152c2b781b90f9640f20dfc98520a9066600d801d002e030c772856f1dd5030e63182bd00d200cc72b40bd8cea194405e801b003a3ba415e8fee817b19cc33a905f0cda414c2178a11106a22f4874840108fe02f42fa9040817b19cc33a905f087a11e203fc07f0ce619b405e8657018642242a58a032116066447093230dd63ed20ccc0c300fe03b47fe866d20fa080c33984bd2111030e03f86730cda02f40618a0321020664354907a833319b450190810ce641fc32b8421023b1bac7d840c38cb219b4339807f017a03b406180691ffe102c2d240c380fe19cc33680bd0d6e19cc501908d0cb2195c2a6811d0dd639fc7db882f1eba038c13840bd81da3fdc83890770d6e41d203fc66d01da19cc03f80bd217242bc809842f1406080c85d835721261ab42ff85df11f2164a05ec07f01da19cc3368675017a030c50190288187030c2178a030406073486840c39406431a05ec0bd218a149c84d858f0d5242fa05ec0ed0cae02f429380c30406021a061ca11117a440c2a5842f01da1d5c04382f721ce26ca05ec0ed204e00741ab8929214d01fe03f8b530cda03b403f86730cea02f406180870cae0d5c101842f212a0f2487585c0818703b406190950d6e400a061c02101da114c1ab8068817b03b4501842f0186456c45c80bd085e00748c78bf10fe5030e22a80ed122617cc3568caf129642f205ec199202901fe05e807f0a3a147c33680ed201e280c8598673216237846f290ad0d52023c3d782fd0aa617dc44e915b12561d2c213890b07ee10ac0ff81fd0fa6181c3638253115901fe05e866d01da403c50190b30ce642c400e80c3037e3c1c0e9908f215a1aa4047855300fe456c3a941d381da403c50190b30d5a17cc29e915b06163db20dfc66d01da403c50190b3003a06fc84784890d5a01fa0dfc0210cda19cc858865708a63db40c7c6eb02663f1a061d0b101da403c7478201264902f6076866d0ce602f419380c31406173a061c0ed0cda19cc05e832703a6280c0c781bf1d0a0f7c07683270185063e07683270bba030e28d854b031e43743e580c31ec5177632c882e817b03b432c80bd00d2407452981d31cbd02f632c801d140602f42e7d0c90bc61e6484e40bd803a01f40e9854b05fa06cc05e87cb06ed07c612486df056607c22e4c85d0dad0efe1df8f4e8b5b04c47a143bb877611ea2cbc02509e913262c7904881f71c0438c917501720f8c32884850c8203ea253ce6f0ede3d2a20bc01908210df6830819120ad0cce77180031e8d0c2683187851ea10b5e16b8f2100e23af216bc07306f9025e42f849704aa247c363400b812e163c00541eb8ec21d7c56e81eb0d96156c352400b80ba002a0edc7b5082d01763da921702ba092c12691f105160172005c03f012e03b443986730e061bac01b8a0303b61c2c005865505ae) (ReplayFast.packedGroup 6 0x1ac47dc4169a0723bb40ee8e72817f00240348019003a03ac05f8e6f1dce077481940bf801201a400c801d140602fc01f84e2817f0024034801d07e2280c01f89ff017e41cc4c98843101e09f4842835118b646a47d940bf807e14b484281650aa60bf47d98b2103121ac441e8a0f0966214c05f414f951e00320a6c423120a1a0a07bc88b20890026004808d10460026501800901ee048c46e8a030d5a1aac78c40f7940603dc35689d281ef280c4fa400994062ad41b080f7071601cc03e8ab106aa0d2414680b504d200641f082b1029a0024106414d956a0d84558824f06920c5419a40f780fa2ad41aa836106922ac413483e101ed048e55a835506c21db2088c249078a092a085d13303e103fe82c82551dd103e6384812c81e700fc7af407f807e41e2031ca03003a005401f8e80800b001401f807f0826001403f82e501f2018c33986750ca203cc7a78eeb003201c40178007118e23a41d440f381e6001403f80f900c60b9433a86570ca2042c07f89310022006415786a914063bb207fc2d709521aa407f410b8a960b9433686750ca23d24755801904aa00bc498810f05ae38c40d080ad0746106a07fc07115e23bb2079c00500fe0b9407c867500c619cc82d8ee7003224c4061c07108263d2a03fc07f0cea018c00286730cae194407f80c3207e416c7a5854b021612e403c839120ba230446188d3222608dc23687c309f9030e33a866d0ce6018c07f80c320aa40f45098f48818719d4339800500c601fc07c80ff0cae194407990430186194433a86732086048c0068025055e19d432b86a9208a472c1b381110b720e32091c0bd023b280c82240f38cea19cc002806301fe194435580f3061a3d3a079c6ab0d92120407940ff81f219d43368063000a19cc32c86570ca203fc821903d10fe030a07fc0f90cea018c002867301fe416c08e84171dd504763558651005613d207fc67501fe1aac3568a9520b903fe03180050ca210e207cc07f0cea19b403180050ce619447f58ff11fda152c07c8fe70d5617cc8ad8c1f0902395a07cc07f016503ce2248e308187152c73480ff183e41044618c67127d02b626285b7231101fe00286570a75018e00286570a76018a037c251034e4b7c26340638cea01bc0318011000a196432881a9003200547718e6b05ca294c81d904908c23d1a031c67500de01fc0d480632092194415e8ee30ce6195c056814d082240ea056cee31e8e0ccc03885f3029e1aa481d8af1209d018e33a806f1f42194403f81a9057a3b8c0028657015a40ec14d841304a2093c7a3833308fe41242f984d70d5239ac8278063053902b633a806f0ca201fc0d482bd1dc601cc33a806f029e412203fc06f0cea01fc81d8673159602b48278a950e423d1a056c06f0ce619d4565807f207619b4823904d000a1ab444e82ab086e3d1c3a48e6a80ff01bc00286730cea1944017807f082626847a3849f0abe2b2c26281f523123e842c68a810b6a18440c4855d209e281435f407f8cea01bc00282e51dc619b482384131e8e412412a8e6b15761e3a037c03f000b01fc037800501e619cc0768ff7140641e483b90730d5202b203fc06f00fe1c2c33980c31b8a371c501908d10aa3edc2cf80f920da1ab403d84d881f3030c03786731406423450590848187195c37580c300de001407680f91406400207cc54b018603cc037800514063ee407c841315e60c047af40f994063ee410185d920dd030e079800500fe215407c80c30406152c08e800d0a864c8a08ec54b01e6001403f885501f2030c10183b715e5030e037800501da030c7fa40f981f21ab422a80ed0842044a07cc6ad15520112079c06f0ce619b432b907f1406420408e9071017a41ea037c0050cda196432b80f30246280c07c90b302d2423c03786eb0ef63f1a0b4c0f30cda03e42098f6d0ce642c400286590246195c0c740f98ce601fc00280f30cb2048c0b482030cae1944217844506ae10bc1018899166a144446388bb122a2ab434280f9212a1d04432416981e60014076865900d205a450181b314a63b520d9c00501da19b4079900f00d219640918413200632bc3be41698ce603cc00280ed202a19b480780690cb2048c72e8b1711664bac23f930f140632bc2ef412381da0074345816909ed03ce00280ed0ce619640798123003a13cc3f4816994a601a2091c0f3000a03b4339866d024601a480e841320160c5c8114123800a280c07986730cda048c6ff90c9142a4272091c00501e619cc336865708260d5c7bd89930fba1bac7ea40f3800a01fc2a58123085e284460588bd0a22440c47c80f301f326cc10182cd0d0a1d9430140f382462844461911301e6152c00280ed0cda19d40348413051a02d4076811101f224e40434123940619b400280f301da458432b801d0dd619b4079854b02463f5c0ad909f08ce258a0adc4130f0a3df2091c0f30d5219b47e880f30d521ab432c866d0a964c8c4c588e111d2437c4348beb06ee104c7bb40f38a9619b432b8743140612a437580f30ace427a079c52707fa3f5a044c0890e79030e00280ed0167104c034409f8dd60032044c54b054901567d283171f450016044807f0ce619d432b8123000a015481b8f9d15e240e425486a92065015633a8657082601543758f2080ab19cc336867500aa163432b865115b2))) (q (ReplayFast.packedGroup 6 0xa1c12683650cea44cc312405181d64a64143824d149219d434c81c703e60e9c12281468047008c028913101d50146501805100da038c029802280db0144011807f00da098411f835a80db02fc5018051082628cc036841900d501b620991a5004501ae7d586a91f49008e04d806b00a201b477390490186008a036ca0300a2026c035841314661aa47768071209e008e01180bf02cd008e028809b00fe104c011829b04a22dac14d825f0cd20ae454d92c500de0d62011c09b00a2280c01180650d523b9c00d903280cb3bb400d903880470144035809b140601fc01184b3013a104c25f806500da02841c280a703c9028625f800521060284124824b0692029a050c25f09d60a5a036c429045a04ec036409d8826220c04e82d70a22130422782ed102d008e011800508f246242f384b10c6613b427884ef04b21b7436c84c1089e22c411682ef25d201b4198832b076a4b0a04ec54516ae40ba04dca03012b03ac34c9299050e02541268633098a0d9437a407f940601fa04ac0eb0cea4a64143824d06ca042c96f84eb10621f92035c0511406065c035805700ff39cc3548e6e80d713ec0044057922216bc4b783490642015c32084bf12ee06bc27884ef00da107c09d806a80a303b4028809480d747f425b405792220194062861a80a30144029c8911376244430d896f06921ed41aa81470b4e0f4a028c3f100d603b4501800500a248d438180f30786133c140405180a6014407680bf00fe1aa4004815b0d5203b4034834100ae06ac05b908480af02dc860405380a203b4004807f0d5202fc0348a0310c23d644c98369166a3dda028c0ed000a0fc4035800900fe1aa405f806914060fd4079805110c23e04204854b1eee1f2c5ad8f7e80a303b4002800900fe1aa405f806900a21c2c37e83d7081204aa028c06b01da280c1fa80f30abe001400f87b5001201a404d83d700a211ec8c484a3056a014c09e8119070a0b7415f8a9c80a711fc00f80a10492092c90f826b06920b0415f814702760e5c19d850703f6077a028c00501360f5c0358a0307ea1ed402885eb02f20eec2e380a10c62092c90f853f06920afc0a3813b1299014650180ed00d60fd4079801f001201fc05f806900a2014c056836102c618f2029c6a902b61aa402985110a36048486590bf059a193a029c6a90f821eec59a8fd080a3001404d83d700d6007c8aa805708ea0294027805300a21a8436781650499015e076800507ae01ac00f915514060fd407987b5001201a423c8d5308fe0274051824f04c605a411a81570852111c02b8a5f0a7e068a0b4c14725be060204ec47900d6007c8aa804f013a092c0b2c2bf0231026e1fa80ed000a01ac00f8a030ea20f0c335899f046a059423c91891aa6096430886310db214fc346806d0136046a0b2c3f501da19ac035801f22aa13140b2844700a60fac15a80a50bd611ea0b2c3f501da19ac03583c3046a267c329801f00da0b74163832d0d4a1b3c124820f0231056e05b90b481e700141f892350e062a3c1e182cb060619ac3bb823503d5031638483210af20cdc036406b81da0fc403f800903b21a4c03540b78aa6295203fc0ed0012076403f80390fee025203fc0ed0012280c06280f3007e00840ad807f00e202dc77c415b81da02fa062c0ed018a0024034801d0812025427c8005001201a400e83f1140609f48d2816902ca2d6c0ad8fd682d33e2420c8fe282cb152c3e589311f0e01dc7f0416394ee058a062c0ed001201a400e8a03018a3dd40b290bd02663f3c056863d06c229dc985809482cb03b402e8094818b03b400480c502ca0252062c0ed0012280c04a80ed00d20074204896f1222031419e858d1efa15747eb40c593760fc438489111aba169c1e183d30c3502560048a0300d602fc0628169012a008472081b31d2d05a60628009140601ac05f8eb909be059c03b81a71d9902560628095001201ac05f8169034e00245018069031a01cc398418d9f9e06cc79840c5812a0024501806b017e05a401f8069148606840c680c5140639040b88e54831b280c75c81711d990316010873100e2153a04ac06b14063c640c6809480d7002405f816907e201a450186a9018a01ac2048f111aba063c38484de831f3ad40b38077034e3b1a062c6a9031e025600480bf02d2069c0da800900e602fc35d882b00d2059c7488f6f0042062409990b50e061b5c19e855d03261634062847b08fe02520dacf2b1f9206ce0388166834f02b431e872714ee4a5a0c7c6a9031b002401f8a43034202fc0b48069140610240c789fd1eee00840c6418f801200fc52181a1017e05a4034818f02e2393a0c7c40902e2063a0d0c40d0b7a452425f8762831f00847e8818d84ea107c38489110642162c0da4169807e280c4ff84e300e201fc354816720e605c44488fb280ff00fc501816700fe05c44488fb8817f002403480eb1406007400c80bf0d5205a40c6803f1df1063605f86a9001201a400e8a0301d600640b480f300c6004405bc9bb140600fc05b84b308f246242c6818d00fe14b42de861b0a5242347dc813d0236154c17e88a71832454a0c6ca03007e0fc44c98843101e09f41a3908c816f00fc50183f1031e244403f854d1326452c4b68843101e230c13e80b7128e444c846818d1f71063e01f858d14fe01fc29685bd211a) (q (ReplayFast.packedGroup 6 0xc0768f4d0bf238f4218889d093a3e1205fc0030be61534232896d1ecd025e1668a03012e3d7c04a80ed00d20b3405a825514060fcc75c80ed00d204b47be81311ab902d600182a8812f000c04a80ed00d21ebc04781750bfe19342fb857722b6144447d880f12be039c93387170b1a15042b689df0f220cf41cc85d505ee025c21281e121aa229421384d3087607f44b588c8812f000c0ba851101ce16344ef833d0baa0bdc2ff864d101e440c076806912d2093c0fc40958006280c7a88095012e01a43848f4b017e3d0c2fb847712be38c416280b4817f3d2c384809700d2280c7a880310cd215542ac899b0ae23d3204bc003012a280c7a88f4b0bee257c04b80b5869e3d3204bc003012a17fc88186fb02923d0c04b86d706920b3416f8969049e273a04bc095067e088204ac709012a3c847a5888914063d4404b8f4f016a3d347a283cd121e1ebc05f8f43019e00ac0ba8d310a223d243308558819f000c75580cf1c62004c7a28c4b0e79033e00180bf1e86025c2f9915b019e10a41df40cf8a6600948fa92a70bda194c90e8108817f1c240018a031ea202d47a680951e4211dc71880cf02fe02fa067c0031e8a0fcc755848903ee201c0348d611e9102fe00180210bfe245c1fa8f4502f23d2c1d9824f137e29c205ac003012a3c847a2809714061bec05a88af062604fc2a080690c1a2c9c0fb8e311d5600840bc892c816b1bec38583f31e862f7c29882410aaa0f3c71880690a8224fc6ae8f48812b280c7a88f450b4201ec04a8709146202d204ac0030282025c5018f490be6456c22e8094816b16ac7a14097812e00e405a80d91e8502d60018097093a38c204bcf4b016a3d0c04b806903163d243808a03017e0c4c7a640bf8006280c7a887af100e18a423f8497090e25847558f4504c245c204bc003017e19bc05a8f431e9600740db870114063d441f980cf01c63c842918f4507ae06447a687af0b5a025c75540e39e960074380857b170e3d12067c1b70e020fcc071857b1e8a033c62540e38cde0b5c3a68f4508e20f5a067d18d0cbe04c205fc0b51e863d2400e80bb8e0201aa05ac003004a17147a68a031ea21c047a587af0e32194433085f30bee456c4af80fb0a6645d47a2850b0b1a150421f87911d561f443cd8425096610a45c192d48163000c3a140959e8610bc1df406b8006122a02cc21b21e1008e39e80039406000a004c0272305000e011800300b202540358009007602348d2800300b2008c04a806b001200ec04683e7034d016603780590006008c004803b011a28cc03b8225000606e481940598006008c004803b011a02d405d8a330d5202c47f680150fba02fc071814900b2416482d891504721c240b79050817f002401180b501761aa400180b11fda005401d808d083228ca058c0090006008c05a80bb0d5200ec0468a33036e094414d80cf016102ee0018023001200ec04680b51ea201dc05c80e3017601a400a81668177000c0118009007602347a8884504a20a6c0678eec816b0e7407540038046002401d808d016a2f643fd8015140607641f8803f13fe000c34984e2816b03b401180090076023403440b19fda2114773408b8e1217a2011ca0300450126145819e8047008c024879d01ed012602484e9001200ec075866903a9012601180090862022c0248291115101261fa8023001210c404580eb226212ac1438ae50d3200ec057810100921aac46e849701ca02d42598848809302bc01180090862022c0759131050e19d400b80b10d5a237403880e5009222f421280bb03f6087402590991042244c0a640bb850e19d4075869903e612bc182855307950126075802d0012005c40e882521d2100c1738048816b00240388520816300248528b65061e3c62045c00901ee21ec3cb4023801203b401f80b509d200541008431011622a4011809b17b2456c41088b90376012c026811501ca04d4288834511b9022e004843101da02d4100801515622f64127915b104231d464e8bea8047002401f84e901da02d4100801500ee10c41c18539017625f2004ca03004601bc058808b0d524114076800900d222a405f90a9007e21c444984e9212e0bdc00e86c0817f280c011806f0162022c354904501da002445480bf013601dc0348e8d007e0084274801d02160f541f981330e620f2c13e88dc821701bc50180230162022c354904501da0024034803f09d2007445480bf01361f7428d88e9039102fe0378a03004602c404586a9208a1bac31e86ed151e1c2413590a90796425c01f845909d1022e5018023016201bc81f80ed001222a4034803f09d2007405f909107e61c2407c86eb0116026c3368d5d00ee030c09983cb242e09f405380f3042e23340ae824681e712cc0b9860881870d2413740bf8162008c037903f01da00240348a03007e13a400e88a9214a02fc04d83bd00ee275a05fca03004602c4037903f007e13a431e86ed151e09ac8508459079502c6037802314061ab4355905d01da002403488a916ca01e401f84e9003a02fc05890b6817f01bc3568a030d56417407680090e121bac011809b007e13a4454807916ca09dc78c805d0d620f2a056c2f102d90296166857c814700fc4a840a1807e39d204ec03f10e5026e030807f800a00da037c0eb00a34a64028806d0fe213aa036c0eb2532) (ReplayFast.packedGroup 6 0x144428d9041000e3b842c2903d15ce36ec16682f50f5a3f9c0a9903e800f146c82085110112410c0ae8007118e2e8c16d903c82bb00746218fe682b7055c7708023003a3f9c5aa8ba30c8a40f20abc0030ad1053600f82e71525013e0ab804f029a056a027c00302ae0524816804f02ea438403382cd1fce005c8418e6882af000c0a4902d0c52258448785f31172177c41d87af09f2365c6c98431085e10ac2168e69207a013c09b81750e2a3b84166831f0246420c04a8fe721f2124c2e58211067a0bdc4ef87930bfa23d445591ed11e21dc459085a2809f000c0a4902d0c9a0fcc288815708620fec1fb8e6902a2008412780cd1fce09547708c6321c602543ee800d068a013c53841578006052481685f31172055c77080fd1ba9055e0ab815b9fce000c0a4902d003a1c2422841578cc601f461c414d800605248168629121e17cc45c85df21be1ebc81e842f16563b840a6851102ae34c482187010f61055e001802d0bbe240416687110d0a07ec8ff414d80060524816903d0c52258448787af0e161c543b3874320861504380850b0a1e14a42c6867310961d720a4c1490ea226da0a4c0031406052482083cf0446095a0a4c0030e12280c38585330f0228c48ba850b0ca211742428541043e078a0a1c073004504fe09180948277048c7344115822a40ea053c7b5014e0ada099c003154d04b632d827b078a0b22095c26b0253000c56140898006022208ac4872091042e00183fc8213000c03c831a8203196c375405b8006016a077c73300b103860018590819f000c2ef40ad800621e204ac0e11e863d2c0678f45012a3d1c08080ad062e3d22056c00301de02547a380e11e86033c7a28c4300d20ff479087b504fe04247a781b1049e487c5d9824b015a051a084c003012a3d1c0678f45100a21e4293858d0a220d4c7a84101800602547a380cf1e8a03847a18f4b006a04a42cd8f510a3621e47a78bed1e420cbc077c00301c23d0c75580cf131a3d12070c003005e02a4332809509ea3d1a054c0cf006a02a407040cf800602542c78f4681533d140548f5101de033c79040ef8006025434a8f46819f000c04a8f47004a033c32984f4819f000c04a80051e8e166c06780ef0c5225843858f4b080a1ebc4ef8eab232e0cf4476930b0fa212145fc86188153000c06780ef012a3d1c31491130e163d1400280a90542150449c82431e4103ee0de910301ef000c2ff40e19c62038400180951e8e112c7a440e181c2033e7a780cf1c62000c04a8f470a96218c7a4802f0006198404a82af1e8d033e00180951e8e3d3c2a58d0b01ee3d243b385f30c52456c47389450e8a033c7a283bf224e0be421a84330b2a146461140cf800602540678f4681ef3d3c0778f43000602541cf8f4681df02547a38c6501ca14443ec40e5800617ca067c4a91e9d02fe337865f01aa0bac8bc8324812f000c4e44093806249a4299817d1449010605f870914060fcc0728041012a03b4034809308aa03bc07b806100f6025c0b78d5d172e3d7a04bc09308aa02fc0728041012a03b407b806101de033c01a8709075e168423f89df0d120cf404b85ca81ef03bc05f80e50082025406780350e121efc01f809681df000c04980cf017e0394020809501da01a438483f301de07dc6038d5c81df1c2405f816f1eb1024e04980ef00ae0392049c00301de02fc0728041012a03b4034803b0cf21c2475786eb0be605bc2ff834310523d947a989170006095404940ef817e0394020809501da033c38483f301de35740b781311ea503be07780e5017e47ac020809501da033c01a870907e6357448881310b1a17247ac40ef817e0394020809501da280c067870907e63dac0b78d5d0f42015a020c5f90081039607780e5012903be05f870913ee0102072c003019e00d40768069017e1c241f985770bfe17dc87488d312be039471a816f1aba1bac71d881b1c6604c41a18d8881cb280c720834f1c75033e05f870907e6490a05fc0bf019e00fc04a40e3800603b403485770bfe071471c40cf80820d3405fc0bf012a01041bc80bf012a0b8402040bf90e200d407182f701f6039405f80ce81cb000c2ef90d901c60bdc07b80ef01ca17ca07dc0ef0045039611e82a701c903de076858100d103be00180ed00d200740228f56817f000c00080ed00d21c242fb8045017e257c1a78f7681c700d40ec87090422038c1668097000603b403485ff220603bc4d98f5881df03b40348f5701cf007401140e5800603b403485ff22061c24280841d1eae3acc0fb8f6281c7000c10880ed00d207643848001112600d404b85ff220610747bb40cf81da018403d80ed00d23d8c07c8f52817f280c7af806b1ef900d605f80411e9a00fc01a40bf800600d433480bf1ee2033c44e87191f09033e3c48034817f00d405f80eb007e3d3205fc0030a6e00d205dc003042900d67ad80351ee202ec7a68003019e17cc8ad80be819f000c02085f907c902fe71e8431147102ee01a8f711eb603b4034801d017d00d60018f5b006a01040348f4d01763e1417e85f30aa61934022915b084e1d2c4078f7909661f4486a866d0fe902ee001806900823d34380812d1ef2007441c80bb01de3d9a05dca8f1b4a3034796403580060fcc7ad80ed1e9a033c7bc842f113a3e1405d8143003600d46318eb6819f)))) (q (q (ReplayFast.packedGroup 6 0x39ac417809502b6032c0148fa100ee039c0d4415b87e203943fd8e6b105e0254771801b02b5034e14680d301bd041600286dc81eb2cdc69280f481a71b7c1dc86dc8197032c0bc8361064604149858613049a1fdc0698a76820b05e4475836106464c2c30985c30bca179c1a2916b0d020cc4171825d028e0a0c31e40cb8e1205e408283f318c6032c15341fd8c0a1d4426d86a083f301ec62040cb86961efc1b082dd0c86032a088c14704ba04420fbc43102e907d624480e08007000c20e400b8006002a0f9c003072907c6001863e83d7000c17f41e7800613220f2c0030881077e00184fe83bb000c12d41d3800613320e6c00310c507260018204838f000c4d341c580061de20e1c003061906fe00186d0832b000c0ca41bb800629020dcc0030d7106d600182e88367000c15541b1800615920d7c003100906b600188068357000c22841a7800611da022c0030089019e0018066825f000c09741a380061da20d0c003159d067e0018264832f000c2f74137800604da0c9c0030aed05ee001817a8323000c157418f8006079a0c6c0030c91010e00180428303000c210417f8006298a092c003024905de00187f882eb000c41a417380061fca0b8c00302ed05a6001887682cf000c41c41658006202a0b1c00316210576001895c82b3000c2324153800620020a6c0030e7d052600186e8827f000c5dc413b80061b3208ec0030c51041e00185f681ff000c36240fd800611ca06bc0030d8502f60018794814f194c06b401f814e3e9c4759061003e001c05e904b0a4e2a3c82f40bd814e18bc7d340a7817a3fbc0539035003e001c00e875b20961c243bd807b0c55029e00f800700f602f47f783ef014e3ba407e904b0b3a03fc738801513d204fa07fc0fd20960fbc00f8007000620bc188809481fb000c0538ee9003e001c03d829520c203f47388123012a12e44cc877f11a21edc415849881fb007c14a814100762132053c0bd1fde01f407e8e71014e1c242998a3101fe499c1139052814f412c05e8fef0032007c053800681fb000c01280bd1fde00641f7801f000e438c04a9059091a029c82585330d36499a05ec01f000e0f9c173802d01a204747d390611dd201ec05e815903da4164825848d1596041a05ec003005a047477480d120c20f9c7d3801f000e40d41ed8489119e43a405e8e7103aa1e1c3319052817b000c1f38fa7005a047477480d120c2007c003903507b6233c874919d20a62cac82c40a78b7e416200fc0fd0006029c0aa89db206a007c7388039086222741c483e320bd029e066904b1486029c05e8fa708fa068205ec0031dd2033482580a70e9e40d2014c0290239007e1f8801f105e025408e8fef017a46947d340bda0b2280c83083f10276412c05e813f84fa417a09dc17102aa007481a411d85ce0ca207ed04b019b000c2c740b9800612a2023c003008d029e01784070f1605542998997014e455424d85730b0e186a053c78b010b06b423c404f8006013c6cc904f1dc606a44438e6b0c9a17fc43688f9122e08e4823904904aa1ebc0a88981010a07043618491040e08243e982cf22ed021600186610bee257c2ff89170c9a21b439d870b04aa1ebc0a8898103821b0c3c9847f03f60b34371833d189a236c16482c30afe195c659869e809f000c2f9915b009e413c77181a9209209544b98150809f1dbc05c400781fa40ec04280fd2076001c7f380cd014e40b481e83e7001a0dac7708003000e029c81680fd20763f9c621904102d2033481e82e70c46084481f82f7074e013c8228a2f029a0b4c1d09042800f029c003902c81fb03f4053902c81fb03f406680071fcd03f60018a6320790336066903b0c8a03f477040cd819a052481640cd819a41041898149205a436c0b940cd8006047481d83f302d203341308ee100361b940ae411d81fa04747708261019903f6001903f01fa40b408e823113b21de482040fd805a198c04fc00309e9021637d870502c64102003c13b2076001c0ba86fd02ce027a003c00301fa410400e813b2076146c4ad800702a61cf40428ee082770074384806b027d03f6820816d10da25a400e8165001a03f40bf903a81fb0fd428d895b03d2001c09d80fc82ff40fc82082cd1676013c822416590d20594770413f827e40f20bac175023a40ea0bac0031cd205a482086fb08ed0476734811d021a41020b9ce6900061be423b416d800619320b4c16300061c1423b8e6882cf000c00e8141000e048c12d8ee0827f000c053902d10e24104384864d0be611dc734919d1fce007409f800d0e3a058e0b49044827f21a43f7813e814f029c0a4903a814f029c82184f902cd029e001814903da1934436903f02da198481e80a71fce39a40b1820b13023b820b6c0030292149481d416782ce029c7344167800640ec2a5802f10c6187c81e40a7800640ec05387510b2d0596501904502ca41040b3903b02d3013c81f41678a36054c0034165867221c4816903b000e048c08e413f827e3b820a9c12302a5058e1f7827c82bb23dc04a415b80e2008a08ec0031cd20ce4175902d086220d48218a6303d20b5481e40a781ca40ec00688e714760472003c095000e01c403b8ee1001a09fc0ad85110a3641048b582f1014d056e0018879151e410a003c00702b5054e0f48e68800f000c04490430a9a) (q (ReplayFast.packedGroup 6 0x18472b40898cda2c1c04780950ede2ad4558837f009e001c0c581e7045e113c33e80891211018604780951562093c0278007036e02d416687090dd616ec030800901120eba049c04f000e121c1d882611fd9023e0278109000d023677280cb1f45022624383b1024639ba042c6e5012901de501800880e7002438281b080df023409184d480af135402b404f80ee1634044804f00e6021403783ed001225bc14f808e80ef11ec0278073010a4aec2588a430c7201da047c33d003e277c07290330ff639ba044c073009e1dbc02b407787c6052c2b0850880e70224027802700e61dbc06580770a52046c08f8387011e092490f80c503aa2aaa047c077009e0614062407780ee013a044c04f00e604f403bca4307d625da039c08d009e01bc01c89da809f0334037804e807b00f47ce40718092008a032c013011d016e3fe859d1cd6004c771405181963b8a004c05120720024003806500a240e400480070412025403c84b907264172028c05100e20fcc0048007028a00940df40518012001c02880711ce6067c81c814320ae016c0f1906280a301c400480071ce6067c81c8145012a00bc065817d1dda41740498ff304aa014425684c309de13c4069407180ee40e482780711fe6002400380ad02fd01c60388fab003a00240dc800680e3002400380cb00cb3bb403a806480a314cc4d584e124d2105453e85410c1a3fcc1d29057021e39ca004c0cd209e00247768085207201c4028847f00e611ec2de8faa810b00bc06c878b0ae614cc20385af132e161c3f680848013022481c8009038e39ca044c19702aa413a004c123012a07fc0044077832e413a004c0af001201dc81c81970b12413a03bc07707e214b48278ba30a9a0df45da88e901963eac05687dd003a3fca03bd063227a12cc89f90390172413c028840d00ee3eaa028c0e71fe60144044854d20c6082c7398017021a07a44ce801f0a222cfc82b420b9fe602b402840718036082c20084311ce6008c1f88071105e0252105c8b901c90826091817f833e39ca056c0ad058a007a056c51b015a418c0bf8b1520ad01961fa80650045014682788911f56014415e8eed10be03920fac07b117d079e1f0822a83ab18e41e941d187ba03aa04ec0ed0139044e0768112837f438c04a419f802e10c40cf81f51dd9067e0cf872b20b9067e00b8431096612e404a8ab1051a093c1308ff320ba121c0c68adb0dc6415c33686dc828b051401781ba828b01e425c845503a605140658eed0e1a41720cbc1971dda153427c811d024a444c2598503227e032c0a24197832e3fcc82e8417019a001a0cbc1971ce6009404f4197833e3fcc2a6905d04aa043c0cb419f8062027e334809e832f050c82b4183837200440df4143828607547d58183000e01ec0cb8e730cc20af40cf8ff28307065c0ea81d1209e05b40aa8fab1dda20340c141d183aa198427c8143223612844d283ba8287065c0ea8fab1dda20340a1419783aa3eac33083ef004a3194221868921c611fc04a8197000e47ac776905d08c63fcc00c81d104aa1fbc49080ff10d61b8c4c0853303f6413c3008308832f31940cb8533209d065e0ea81971f5507560f381d5000d079e0f380cd209d079e0ea8407000d07560658eed20ba01d424681070276242c25984b9012a19b4558828d049e1b7437180fe83a300640c141afa35a03da090c71b01c903060658ede8093032c1b8403d80920304090803d206503061b880c11dbd04860908413012904862a687dd100623a417b8a3b20720ab405c90368093012400340d18b3a06ba024d03300f616744eb803d8022012401e83710f9e048406580d5024640bc7ce833d012a0a2413890388093012481780d1140640e40658f9d039715342cf81a081a30124817801f06e2211c1f382e701a23e740e590390b3e1ebc0ea834903a20bca0eac0d10f92075400383c1095634846304049809200a442383e705ce123c31180c303960eaa024c709003e0dc43e7812303ce155c1b887cf0246032c7ce81e720721ebc98a80950e120fcc061818904fa1ed40249037028e154c0d882dd102e2e6451b800683cf025438483ed0362001a090c9cd0a6a036c1758599024106b603b802280a3014410581ad041203b4333801f085e039445c83ff0a36079c0148b2b1dc5082e0d6820901da199c00f8663208e3e8c1058a0320ad082e2cf8164835b03b4333801f0cc6082c0d6835f20a106b61048653085e03940d6915b13060ffa105c3ed041203b4331865320ae41740d6849700523bb2104c66901da40cc333801f023a258410483ed069e40e2104c66901da033481741d5805a0b9c8aa826704122af40ea42099142158a0f2c02305ae07e41ef800683bf03b40f281df1cb5054e2448152840f070c04a420581da00c404f8e6a840706d404a41498a9a0522054c7050e6a06c405441ffa1be033a0f6c0750045056e4d68094811f1cbc0a18ee2809f280c827808f1f42032c1f38a8f0dda413400f804f02b5023e501904f011e056e0ad902e811f0504501904f0672007c82482930f5e023c0b6915b082602543ee818903da4134565855f227a2e642598a81231107b60f6805d03520064771417982f240ba0adc15b02f3001c0bc8ee301963e8408a83ae82f3039446b848911fa010c7d0846f0129056e1f880e50ff6) (ReplayFast.packedGroup 6 0x93c404885f013621540fe8bb080530394384800101da1efc42f809a800f001c00040258c5e21c400080ed07e6026c01f906b003a022c744802121c606b4020401f86920d54088401b819a3bc2009c001070a0d2494e82c305ee04aa007c01d01ee440c12a8497026e0704389814c8013025c00040078e12064a000c00700520004003802d001e00243338c01112900260008007001e27540048013001e007c0038001005a0b6400d825f050e113c036928707a21f941148633166d007e00380250cd2007a012c00113aa001a00fc0010cee001c16c802d0d32194c00d825f060a0ed41fc811e8037001c00081cf043226f2007c001000e004c016801b07b208643f882670ca2003a00dc013000e00b4000801b0ca20bcc02c83348037001c0008b310002001c009802d0f8a0cd41c081d080270b9c003400f865624ea004c00700021c2417380ef0335001e07580018002288c00086ed001e00240278007007a026c5018198801f0ce4000400980020ce400740018026009400d902f07de00240d48d991b3a013c003801f0002005400c8e6b00a220bc7d080952092062425c81070366074c09d918b0a8e15442e9848307d203c4063401f809e001c0178013004a006c81787491cd6004c01280090352013c00380e502da1dec7d0857500a1006e1fa8013001f0094027817900ed00260838013004a0024817804f022a001c469890b008602541468ab1049e098482480ff1dc6250c37184b30209002601280130cd20af477180091f42003c0328e6a801f19a41f78031009e001c8718206801300940098669057a3b8c1f78031009e001c00782fb049e006c00489910405006e82488ff003d004e0248061009e001c00d801303f20dd43a6401b809e001c7c5859d0a9a0682009c049003e004c0388055057a01cc7ce8ebd0036016a039c2bd009e001c03983b102b901ce15e90331dbe013c0ce800680ab013c00386550cc601542ce810b2066399c2c1808480ab01547ce40718026012400f804f000e01c433180731f3a027c7d140738076013c003859d0372211c00b826120662ac42c1809480e300ec00982bd108e008a02dc1e51f39004e024804f000e0fbc334803100b601c400981a31f4a28844f98fa924420022038c669057a013c038800680b719a415e8049009e001c02d807183063af202dc3ef006219a4024804f000e016c0d18fa51c8a1234871815a80b719a415e8049004a013c0038071012a1d24737805b091a15340b84071806219a402781b5000d01260248075002601c41f7806100e600c40078669004a013c00382fb04be113c0448a17012a1d241024089a58a39ba03ac07107de01840248073006219a4027800700ea022404a84b90cfe0dec51088d3001228ac910905a8113013c003807513220aec0044073809e001c03a80690e92264472b800900260aea038c04f000e012403a80710092013c003807500fa055c027800720663484011813b108e12e418c80948093032c0538061003e012404480c1004a013c0038ecf1dce189c334803105e624340398009094a166c04987af0a222a942ad854d18f901ce00f80610092022406083ef1d9e19a401881911dd601cc046808e814f018400f8049011203041f780cb1d9e00c45b085cd00e61444214808f02ea3bac0498009011b4bc40464093809e20b40034089809e001c4ad80932396178c004404981120f9c024409f8a36039445c8165063a063a044c09f0112002204fc3ef00220184039808f011a1984977819104e502360a0808d0a9a0732039c0610e92027c0344061809e001c0db8061002a00640398049011e1d2404a80998a9a06ca047c0cb1c3502260278279000d01ce0db804f0136280c0e5800880c3013c0ac8006805f048404a4025809e001c012809500571c240d84025804a007c0158061009e001c55a833d0e121bac5018f9d2066069400440258056009401d8061009e001c01786510cbe199c8199031089a3f943e7823b09ca10dc039824f037a239443284b30972240404a8683051a2f32039c04f000e2ac45d78095110204fc45e86bd223d00be37d802b004a00ec03083f3009e001c6ae9031005e3f943e784e501f6093c5588095097205da017c02500c200ac01d804f000e0af476f884703d900ae012803b009e001c039802f00561c14286852b051a2ac40eb873501121f848c2408997a21e8a015c70502de0a345588ab50b1a1e7c2d8808f0a8214141b689b100f6029c25986e1011200ac32884dd01320372053c42721da03f2015c28d15622ad436f8089056600ac07a408f8e0a331a017c04f000e0094039828d156a00ec072915b0a6600bc04786570ca61c048fa84290846109425985410dc2175c49e408f805e14cc8ba86b50a16057c14c40898dbe176c0b080de80e7023c04a402580c2013c0038089015200940448095009e001c0398089012a013c00380610972029c072897122b644f481b4025812a00940dd40a9812a399c047c0a90012029c0e1408980c2013c3b78e670e121bac501884c80c3013c003808f012a2ad4558833d049e01842188017020e05b402381a701c2019c4af886d08ae1c1437d80930382002400f87130179018604780950ede2ac41fa80611cae0984423808f012a1dbc0448e6d009e001c4dc84a68113023c04a876f0112))) (q (q (ReplayFast.packedGroup 6 0x21a007c007000203b45018a8f04da044c0348123021602ec76a400d800600140078123004e00f400080ed001a1d6c04d400d940600340ee81cb1e09009e0038003000a003c09180271df600f40ee4027800a003c01581eb0001003e0008a0301da00f4013800f0135009e003803d000203b404d8cad01cd003e0b687dd0216072c7b5400580060004076882300d2007400080ed0006208c0348409000a1bb418380cd000e3db40b18fc6800b000c0078823004e001c00080ed00d205b4016803d02c6008c0f98091026236947b98005032900b63ee859f02ca00d2013c003019a0004076882300d200f40038f27000203b40348455016e002c7e6400f800203b44118069007a001c00088231406003c0b180cd1ee9003e0038a03019a3f3a001c007000203b400184f702da009c725802d000e000c0198e95242e1c0c013800101da13dc72e8a031d2200c41f886d7003e10247108e8f001e117a019c73b005600da018c031006500de0038003000203b40b684f7004e392c016c7dd1c6d009e003800101da000c72e836101960354710802d1d25000e00080ed004e01a407288e702da00745018003006e00f47298007000203b42a58175013627141f88169000a2d6c728403d800236b431e824f04d602d40528128806f1f747208d7d1c7d000e3818001004e03b4034801d151e000c337803d019a00da01ec001004e03b4034801d0e062a3c001816d0fba042c71a8799017e00d2001c0f7220603b4034800301ca038c3f78e4c804f104c1fa800101da039401e852f004e05641fa800101da14bc70f88b7029d00f600080ed007a11bc72d810b1c8500f600e8a03007a0564746403d800203b406581cb013500ce003809b1d2e0ebc7414031800e3a442438e82805b003c7484025800e000407680690826048c769900315622ad41bf828d000a085c01284cb075a1f948038269038a08cc8044017800e00040768431005a00c4059806920060a340028ab1008e12cc36e8773000e1b8c127801701da06348084031819e10c40008201002e437c40f90d9084a013409381e0805b10c400b8067000200b410085170a2614442188017026603940b680e1008e06bc2a488210b5221b4407847f096613440f7845b059a01340258df308f204d40418081129a33a2016c00101da01a455a8361000e00040768069082600b421889e4805b001c000801701da01a45588ab506fe00141468413005a146c288803b13c20d9c1ae82b30226051c0ef810b20121884802402d805a07dc00080ed00d2104c805843110f6408a016c1f70a2e144c218801700020e6c100813301ca05b407080470a922084436880f09a207bc0b38173009637cc6ec808080570004013c02b0826001c018802d004e001c09187491de200cc24690728067001c0768749140641e455a8361075e026a018c007005a03b40188e5d024600cc3458ed502a6403a019c007000a2ac455a828d06fe085c01284cb23f900c607680e700f600ca016c0071d06001c07690030e9241940918efb08d200bc0ee402b81da104c0168031007a010473a8ff51b6a36c4091809d005501060768749197232d472d80a3005703940f8802a807b104c01680d108de00e600380ed00fd00c6209802d01da00c401c854b140602c4746818102ea3a1404d84290ea22154097403981da042c019c46f013500c6016854b006605b40728843101e456c081402f820220ba016c413005a20bc3a4865b0cb2048c076802f20da3ffc37587cd037200da017c1230cb600bc781809d0dd60772017c65b0cb203b408586eb006d00b62098e8b01da398c01f8e7f003a0562015c54b22b6239c67d8427224e140c2b584d30bf6174439c4027807e39da010c0cb0a5d001e0038455000203b4010807b0c5e026a010c0210045009633687590db5008600883f30042438c020802b000d0086000803f000e0004010806301da115429780cb013616840ec83f318c600e400e8015156a0cf473d89df01d239f2010c007000203b422a87090dd6026c03d8069051a4a745588a0307e600a4010882f0a5e00943288b4701e61b72012c021000203b4014806907e620bc29780250e1248d46ae80271ffa39647ff81c91ff1009e00080ed0e12069c0358e5e804b000407680e900d1008600080ed00d22ad414687090dd62ac40ed9217004e075416e838f04220cac08c820f01be2ae41b74007800203b400380b3000e25bc1a4800114060a8c076806f00820cf4488858d0e121bac010803f00a6036c02b852f02da0474004885912c200940558e50804b25bc19e89110b1a1c24375834f0aba393a010c00700a60004076800700de010438486eb1406015c031809702c63952003c00101da07641f98709000e01a40438a03051e2ac40b7900d200e40241278ff502a2069c24b8e5b02463b4a003c001000e0094050802500021c2407683f30052033c0b6883b0042438c02086eb01361f741a8809d00ba41b2014c03f0001009600080ed000e007407c816d005200b4065809b07e61f740208377105e3a1c0008a03000e0fcc384882f1d1a00943d780f7122e3574558800b051a228412782290dc6035a016c709000203b41f98e1f0042438c02087dd0dd6026a014c709003a00040d5842902f607ec0b6886d01ca030c07c80ed00fa00a416682dd0382) (ReplayFast.packedGroup 4 0x3d544cc807903a600442c6816b030e46a4064400d9406000c01480e511ce00240028099078e3d7a004c0071406000c0148005001a3d4c832906f1b6236d4835800d00020394473884101da0014034854d024a072c0a48503096a12ec00885150a321634316816b109e00240c38138801b000c014800d001e001c0068001000600a40728841000a03347aa835100ba41da007c0cb000e03347d7400d800a000c014800d0426008c0038001000600a4076800500d2006400d400d802600040768726800b00a4002800f0826001c03e8001000603b4004800d1fee24747fa846b1ff5003e2098007000a00ec0008a03000603b400b8015001e21440108ff7002201740c087e8802f001c0028001000603b400b80091fed005e0028001000603b400b80091fea3ffc55a81f506c200e200bd2170012000c00080ed03b63b42006c0011406000c07680092001001601580050019004601c8000800b0014417400d805600343818001000603b42d9803f1cb2387473d825501ca05b445b886d1c8e22240e0400d8e060004006800f242e007c36b400f81da00fc297400d8022438c002d217005e04b494e89c70499000e003800101da005c0018005001a0074034802f0246044c345810b1725003600280030002280c07681d9001a01a4015800f004a)) (q (ReplayFast.packedGroup 2 0x264003400b800e003400486fd0dd6004400080ed000a01a40058099000203b40dc805d0a0100360668007800e002437e800101da00140348003001a41941f8924320e22aa4022400d800e00140018f5508aa280c006805f03a500363768009800e001450180030052002422a80e5022e235c0069079124a) (ReplayFast.packedGroup 1 0x803f000e002437e80051406000c00686eb0022002c0078f5f03023d72007c00b001a002437e86eb0022001c5018003001e41bc0c0906c801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43665 : (runProg 6 (evenMask 217) (s43665,get4 s43665 0) p43665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h35 h50 h51 h57 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s43665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7530,(R u1 Z4 1)⟩,⟨Z992,Z4601,Z992,Z992⟩,⟨(R (R Z1735 u33 33) u50 50),Z5576,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6672,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z250,Z3528,Z7758,Z250⟩,⟨(R u119 Z1184 119),Z4878,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1925,Z5857,Z1925,Z1925⟩,⟨Z2648,Z6847,Z2648,Z2648⟩⟩,⟨⟨Z400,Z3764,Z400,Z400⟩,⟨(R u89 Z1388 89),Z5132,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6112,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z7013,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z714 74),Z3902,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1548 96),Z5275,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),(R Z6384 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,(R Z7165 u118 118),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3357,(R Z7558 u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1022,Z4705,Z1022,Z1022⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5695,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u48 Z2457 48),Z6724,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z293,Z3613,(R Z7809 u118 118),Z293⟩,⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨Z2677,(R Z6876 u118 118),Z2677,Z2677⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3817,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5167,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2159 u10 10),Z6144,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2984,Z7069,Z2984,Z2984⟩⟩,⟨⟨Z777,Z4041,Z777,Z777⟩,⟨(R u32 Z1580 32),Z5305,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6428,Z2315,Z2315⟩,⟨Z3150,Z7416,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z158,Z3428,Z7609,Z158⟩,⟨Z1041,Z4775,Z1041,Z1041⟩,⟨Z1859,Z5742,Z1859,Z1859⟩,⟨(R u112 Z2481 112),Z6747,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z316,Z3645,(R Z7835 u118 118),Z316⟩,⟨(R u89 Z1293 89),Z5042,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2007,Z6008,Z2007,Z2007⟩,⟨(R Z2755 u50 50),Z6938,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z618,Z3852,Z618,Z618⟩,⟨Z1482,Z5213,Z1482,Z1482⟩,⟨Z2189,Z6297,Z2189,Z2189⟩,⟨Z3009,Z7094,Z3009,Z3009⟩⟩,⟨⟨(R Z908 u50 50),Z4217,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1629 32),Z5376,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨Z3181,Z7465,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z186,Z3456,Z7631,Z186⟩,⟨(R u85 Z1127 85),Z4839,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1881,Z5809,Z1881,Z1881⟩,⟨(R u113 Z2551 113),(R Z6801 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3699,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1338 89),Z5069,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2048 48),Z6052,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6963,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z660,Z3870,Z660,Z660⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5255,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R (R Z2240 u75 75) u99 99),Z6344,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3049,Z7145,Z3049,Z3049⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4357,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),Z5459,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6629,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3251 119),Z7487,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7543,(R u65 Z19 65)⟩,⟨Z1003,Z4613,Z1003,Z1003⟩,⟨Z1750,Z5624,Z1750,Z1750⟩,⟨(R u48 Z2410 48),(R Z6684 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z261,Z3540,Z7766,Z261⟩,⟨(R u85 Z1188 85),Z4904,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1931,Z5862,Z1931,Z1931⟩,⟨Z2664,Z6860,Z2664,Z2664⟩⟩,⟨⟨(R u74 Z497 74),Z3771,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1399 89),Z5140,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2131 u73 73),Z6116,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7017 u118 118),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u11 Z735 11),Z3977,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1558 96),Z5287,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6396,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,Z7172,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,Z7565,(R u65 Z67 65)⟩,⟨Z1027,Z4721,Z1027,Z1027⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u48 Z2466 48),Z6729,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3617,Z7816,(R Z297 u69 69)⟩,⟨(R u96 Z1232 96),Z4957,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1972,Z5970,Z1972,Z1972⟩,⟨(R u49 Z2686 49),Z6887,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u11 Z531 11),Z3828,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1444 96),Z5184,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2166 74),(R Z6150 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2989,Z7076,Z2989,Z2989⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4137,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5309,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z6442,Z2327,Z2327⟩,⟨(R Z3156 u117 117),Z7421,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3434,(R Z7613 u118 118),(R Z163 u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4780,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1865 u99 99),Z5746,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2485 112),Z6785,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3652,Z7842,(R Z326 u3 3)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5057,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u119 Z2019 119),Z6022,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2818 119),Z6943,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z626,Z3857,Z626,Z626⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5225,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u35 Z2200 35),Z6317,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7101,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z923,Z4236,Z923,Z923⟩,⟨(R u32 Z1633 32),Z5395,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,Z6564,Z2345,Z2345⟩,⟨(R Z3206 u118 118),(R Z7469 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z190,Z3493,(R Z7743 u118 118),Z190⟩,⟨(R Z1147 u118 118),Z4848,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1891,Z5816,Z1891,Z1891⟩,⟨(R u113 Z2558 113),Z6810,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3706,Z366,Z366⟩,⟨(R u89 Z1342 89),Z5077,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2064 112),Z6071,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2864 u55 55),Z6968,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3876,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z5259,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z6348,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3055,Z7150,Z3055,Z3055⟩⟩,⟨⟨Z969,Z4413,Z969,Z969⟩,⟨(R u96 Z1656 96),Z5480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),(R Z6634 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7494,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3331,(R Z7547 u118 118),Z35⟩,⟨Z1012,Z4665,Z1012,Z1012⟩,⟨Z1756,Z5669,Z1756,Z1756⟩,⟨(R u112 Z2430 112),Z6710,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z269,Z3564,(R Z7798 u118 118),Z269⟩,⟨(R u119 Z1193 119),Z4915,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1940,Z5872,Z1940,Z1940⟩,⟨Z2669,(R Z6864 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u74 Z502 74),Z3794,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1413,Z5145,Z1413,Z1413⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z2962,(R Z7022 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u11 Z741 11),Z3997,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1572,Z5292,Z1572,Z1572⟩,⟨Z2304,Z6412,Z2304,Z2304⟩,⟨(R Z3126 u57 57),Z7404,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3393,Z7591,(R u65 Z71 65)⟩,⟨Z1031,Z4751,Z1031,Z1031⟩,⟨(R u35 Z1822 35),Z5720,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2473 112),Z6735,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z302,Z3632,Z7821,Z302⟩,⟨(R u96 Z1241 96),Z5003,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1976 u118 118),Z5990,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2737,Z6894,Z2737,Z2737⟩⟩,⟨⟨(R u11 (R Z537 u3 3) 11),Z3832,(R u11 (R Z537 u3 3) 11),(R u11 (R Z537 u3 3) 11)⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6160,Z2170,Z2170⟩,⟨Z2994,Z7081,Z2994,Z2994⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4172,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5330,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z6537,Z2333,Z2333⟩,⟨Z3164,Z7447,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z173,Z3443,(R Z7618 u118 118),Z173⟩,⟨Z1108,Z4796,Z1108,Z1108⟩,⟨(R Z1869 u99 99),Z5775,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2506 113),Z6790,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z336,Z3663,Z7852,Z336⟩,⟨(R (R Z1328 u10 10) u25 25),Z5061,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2032 48),Z6032,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2830 119),Z6949,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z634,Z3861,Z634,Z634⟩,⟨(R u85 Z1501 85),Z5231,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u35 (R u11 Z2207 11) 35),Z6322,(R u35 (R u11 Z2207 11) 35),(R u35 (R u11 Z2207 11) 35)⟩,⟨Z3035,Z7106,Z3035,Z3035⟩⟩,⟨⟨(R Z931 u81 81),Z4249,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1644 96),Z5407,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6608,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,(R Z7474 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3500,Z7748,(R u1 Z195 1)⟩,⟨(R (R Z1171 u21 21) u55 55),Z4859,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R Z1896 u33 33),Z5834,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2605 113),Z6815,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z379,Z3735,Z379,Z379⟩,⟨(R u74 Z1349 74),Z5097,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2071 112),Z6080,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2873 119),Z6994,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z680,Z3880,Z680,Z680⟩,⟨(R u32 Z1530 32),Z5263,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6352,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z7155,Z3077,Z3077⟩⟩,⟨⟨(R Z983 u81 81),Z4492,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5529,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2387 112),Z6646,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7499,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3339,(R Z7552 u118 118),(R u1 Z41 1)⟩,⟨Z1017,Z4693,Z1017,Z1017⟩,⟨Z1762,Z5681,Z1762,Z1762⟩,⟨(R u112 Z2434 112),Z6717,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z287,Z3577,(R Z7803 u118 118),Z287⟩,⟨(R u32 Z1210 32),Z4927,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1950,(R Z5934 u118 118),Z1950,Z1950⟩,⟨Z2673,(R Z6869 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3811,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5152,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2142,Z6138,Z2142,Z2142⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7030 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z772 u75 75),Z4025,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1576 32),Z5301,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,Z6421,Z2311,Z2311⟩,⟨Z3135,Z7409,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3399,Z7596,(R (R Z139 u75 75) u99 99)⟩,⟨Z1037,Z4763,Z1037,Z1037⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨(R u112 Z2477 112),Z6742,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3639,Z7830,Z309⟩,⟨(R u96 Z1247 96),Z5024,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1990 35),Z5999,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2748,Z6900,Z2748,Z2748⟩⟩,⟨⟨(R Z591 u10 10),Z3847,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1458 96),Z5204,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2178 74),Z6168,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2998,Z7088,Z2998,Z2998⟩⟩,⟨⟨Z894,Z4197,Z894,Z894⟩,⟨(R u96 Z1608 96),Z5360,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,Z6546,Z2337,Z2337⟩,⟨Z3175,Z7452,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z177,Z3449,(R Z7624 u118 118),Z177⟩,⟨(R Z1117 u21 21),Z4817,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1874,Z5787,Z1874,Z1874⟩,⟨(R u113 Z2513 113),Z6796,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3670,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1333 u10 10),Z5065,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2041 48),Z6048,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6954 u118 118),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z643 u9 9),Z3865,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1505 89),Z5247,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2236 u99 99),(R Z6330 u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3044,(R Z7132 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z936,Z4333,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5417,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6623,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,(R Z7480 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3510,Z7753,(R u1 Z207 1)⟩,⟨(R u85 Z1175 85),Z4871,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5852,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2628,Z6842,Z2628,Z2628⟩⟩,⟨⟨Z386,Z3760,Z386,Z386⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z7000,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z702 74),Z3884,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1534 32),Z5267,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6372,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3099,Z7160,Z3099,Z3099⟩⟩,⟨⟨(R Z988 u81 81),Z4533,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1725,Z5548,Z1725,Z1725⟩,⟨(R u48 Z2402 48),(R Z6656 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,Z7539,(R u1 Z6 1)⟩,⟨Z993,Z4604,Z993,Z993⟩,⟨(R (R Z1736 u33 33) u50 50),Z5585,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6678 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z251,Z3536,(R Z7760 u118 118),Z251⟩,⟨(R u85 Z1185 85),Z4889,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1927,Z5859,Z1927,Z1927⟩,⟨(R (R Z2651 u50 50) u51 51),Z6856,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3765,Z403,Z403⟩,⟨(R u89 Z1390 89),Z5133,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6113,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7014,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u74 Z715 74),Z3938,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1549 96),Z5279,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6390,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,(R Z7166 u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z7559 u118 118),(R u65 Z64 65)⟩,⟨Z1023,Z4713,Z1023,Z1023⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5696,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2458 48),Z6725,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3614,(R Z7810 u118 118),(R Z294 u69 69)⟩,⟨(R u32 Z1219 32),Z4935,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,Z5957,Z1959,Z1959⟩,⟨Z2678,(R Z6877 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u11 Z518 11),Z3823,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1431 32),Z5173,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z6146,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2985,Z7072,Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4101,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5306,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2317,(R Z6430 u118 118),Z2317,Z2317⟩,⟨(R Z3152 u117 117),Z7417,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z159,Z3430,Z7610,Z159⟩,⟨(R u85 Z1070 85),Z4776,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1860,Z5743,Z1860,Z1860⟩,⟨(R u112 Z2482 112),Z6779,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z320,Z3647,(R Z7836 u118 118),Z320⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5053,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u119 Z2013 119),(R Z6010 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2756 u50 50),Z6939,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z620,Z3854,Z620,Z620⟩,⟨(R (R Z1487 u21 21) u25 25),Z5216,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u35 Z2191 35),Z6298,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3018,Z7097,Z3018,Z3018⟩⟩,⟨⟨Z920,Z4224,Z920,Z920⟩,⟨(R u32 Z1630 32),Z5381,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨Z3182,Z7466,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z187,Z3488,Z7632,Z187⟩,⟨(R u85 Z1129 85),Z4840,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1885,Z5810,Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z6804,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3701,Z353,Z353⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5070,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2050 48),Z6062,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z6964,Z2840,Z2840⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3871,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5256,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6345,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3051,Z7146,Z3051,Z3051⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4361,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1653 96),Z5464,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6630,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3252 119),Z7488,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7544,(R u65 Z23 65)⟩,⟨Z1005,Z4617,Z1005,Z1005⟩,⟨Z1752,Z5649,Z1752,Z1752⟩,⟨(R u48 Z2411 48),(R Z6686 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z262,Z3542,Z7767,Z262⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4910,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1932,Z5865,Z1932,Z1932⟩,⟨Z2665,Z6861,Z2665,Z2665⟩⟩,⟨⟨(R u74 Z498 74),Z3773,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1401 89),Z5141,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2133 u73 73),Z6117,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2946,Z7019,Z2946,Z2946⟩⟩,⟨⟨(R u11 Z736 11),Z3981,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1559 96),Z5288,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z6398,Z2292,Z2292⟩,⟨Z3115,Z7398,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z7566,(R u65 Z68 65)⟩,⟨Z1028,Z4732,Z1028,Z1028⟩,⟨(R u35 Z1819 35),Z5706,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2469 48),Z6730,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3618,Z7817,(R Z298 u69 69)⟩,⟨(R u96 Z1235 96),Z4992,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1973 u118 118),Z5974,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2687 49),Z6888,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z3829,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1445 96),Z5185,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,(R Z6151 u118 118),Z2167,Z2167⟩,⟨Z2990,(R Z7077 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4148,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5310,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,Z6444,Z2328,Z2328⟩,⟨(R Z3157 u117 117),Z7422,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3436,Z7615,(R Z164 u3 3)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4782,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1866 u99 99),Z5749,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2487 112),Z6786,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z331,Z3656,(R Z7846 u118 118),Z331⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5058,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u119 Z2023 119),Z6024,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2821 119),Z6944,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z627,Z3858,Z627,Z627⟩,⟨(R u89 Z1498 89),Z5227,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u35 Z2203 35),Z6318,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7102 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z924,Z4240,Z924,Z924⟩,⟨(R u32 Z1636 32),Z5403,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2346,Z6566,Z2346,Z2346⟩,⟨Z3207,Z7471,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z191,Z3495,Z7745,Z191⟩,⟨Z1148,Z4849,Z1148,Z1148⟩,⟨(R Z1892 u33 33),Z5823,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2574 u118 118),Z6811,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z372,Z3708,Z372,Z372⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5078,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2065 112),Z6074,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2865 u55 55),Z6969,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3877,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z5260,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z6349,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3056,Z7151,Z3056,Z3056⟩⟩,⟨⟨Z972,Z4433,Z972,Z972⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),(R Z6636 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7495,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3333,Z7549,(R u1 Z36 1)⟩,⟨Z1014,Z4673,Z1014,Z1014⟩,⟨Z1759,Z5671,Z1759,Z1759⟩,⟨(R u112 Z2431 112),Z6712,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z270,Z3566,Z7800,Z270⟩,⟨Z1201,Z4916,Z1201,Z1201⟩,⟨Z1941,Z5883,Z1941,Z1941⟩,⟨Z2670,Z6866,Z2670,Z2670⟩⟩,⟨⟨(R u74 Z503 74),Z3799,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1414 32),Z5146,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6130,Z2138,Z2138⟩,⟨Z2965,Z7026,Z2965,Z2965⟩⟩,⟨⟨(R u11 Z742 11),Z4005,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u32 Z1573 32),Z5293,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,Z6417,Z2305,Z2305⟩,⟨(R Z3127 u57 57),Z7405,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R Z7592 u118 118),(R u65 Z115 65)⟩,⟨Z1034,Z4757,Z1034,Z1034⟩,⟨(R u35 Z1824 35),Z5723,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2474 112),Z6738,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z303,Z3633,Z7822,Z303⟩,⟨(R u96 Z1242 96),Z5007,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨Z2742,Z6895,Z2742,Z2742⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z3842,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1452 96),Z5198,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2171 74),Z6162,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2995,Z7082,Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4173,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1605 96),Z5353,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,Z6538,Z2334,Z2334⟩,⟨Z3165,(R Z7448 u118 118),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z174,Z3445,Z7620,Z174⟩,⟨Z1113,Z4797,Z1113,Z1113⟩,⟨Z1870,Z5776,Z1870,Z1870⟩,⟨(R u113 Z2508 113),Z6791,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z343,Z3665,Z343,Z343⟩,⟨(R Z1329 u25 25),Z5062,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2035 48),Z6042,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2831 119),Z6951,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z638,Z3862,Z638,Z638⟩,⟨Z1502,Z5233,Z1502,Z1502⟩,⟨(R u35 (R u11 Z2209 11) 35),Z6324,(R u35 (R u11 Z2209 11) 35),(R u35 (R u11 Z2209 11) 35)⟩,⟨Z3037,Z7129,Z3037,Z3037⟩⟩,⟨⟨(R Z932 u81 81),Z4277,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1645 96),Z5410,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),(R Z6610 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3224,Z7476,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3503,(R Z7749 u118 118),(R u1 Z199 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4865,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1897 u33 33),Z5837,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6817,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z380,Z3756,Z380,Z380⟩,⟨(R u74 Z1350 74),Z5104,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2073 112),(R Z6084 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2876 119),Z6995,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z694 u10 10),Z3881,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1531 32),Z5264,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6362,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z7156,Z3078,Z3078⟩⟩,⟨⟨(R Z984 u81 81),Z4493,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2388 112),Z6648,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7500,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3341,Z7554,(R u1 Z42 1)⟩,⟨Z1018,Z4697,Z1018,Z1018⟩,⟨Z1763,Z5692,Z1763,Z1763⟩,⟨(R u112 Z2435 112),Z6718,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z288,Z3589,Z7805,Z288⟩,⟨(R u32 Z1212 32),Z4929,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1951,Z5942,Z1951,Z1951⟩,⟨Z2674,Z6872,Z2674,Z2674⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3813,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5160,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,Z6139,Z2144,Z2144⟩,⟨(R (R Z2971 u50 50) u57 57),Z7035,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z773 u75 75),Z4029,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1577 32),Z5302,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,Z6422,Z2312,Z2312⟩,⟨Z3141,Z7410,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z141,Z3424,Z7605,Z141⟩,⟨Z1038,Z4769,Z1038,Z1038⟩,⟨Z1844,Z5733,Z1844,Z1844⟩,⟨(R u112 Z2478 112),(R Z6743 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3641,Z7831,Z310⟩,⟨(R u89 Z1281 89),Z5027,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u35 Z1995 35),Z6000,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2749,Z6932,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z605 74),Z3848,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1463,Z5205,Z1463,Z1463⟩,⟨(R u74 Z2180 74),Z6293,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2999,(R Z7090 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R Z905 u50 50),Z4200,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1624,Z5362,Z1624,Z1624⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨Z3176,Z7461,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z179,Z3451,(R Z7625 u118 118),Z179⟩,⟨(R u85 Z1122 85),Z4820,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1875,Z5788,Z1875,Z1875⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3672,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 Z1335 89),Z5066,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2044 48),Z6049,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6957,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z644 u9 9),Z3866,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1506 85),Z5248,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R (R Z2237 u75 75) u99 99),Z6338,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3045,Z7134,Z3045,Z3045⟩⟩,⟨⟨Z941,Z4341,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5448,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6624,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3235 u55 55),(R Z7481 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3512,(R Z7754 u118 118),(R u1 Z212 1)⟩,⟨(R u85 Z1177 85),Z4874,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5854,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2645,(R Z6843 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z392,Z3761,Z392,Z392⟩,⟨(R u11 Z1379 11),Z5122,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2084,Z6096,Z2084,Z2084⟩,⟨(R u113 Z2927 113),Z7009,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z703 74),Z3885,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1535 32),Z5272,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6374,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3100,Z7161,Z3100,Z3100⟩⟩,⟨⟨Z989,Z4536,Z989,Z989⟩,⟨Z1727,Z5558,Z1727,Z1727⟩,⟨(R u48 Z2403 48),Z6664,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3318,(R Z7526 u118 118),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3323,Z7540,(R u1 Z13 1)⟩,⟨Z999,Z4605,Z999,Z999⟩,⟨(R (R Z1737 u33 33) u50 50),Z5597,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6680 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z257,Z3538,(R Z7761 u118 118),Z257⟩,⟨(R u85 Z1186 85),Z4900,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1929,Z5860,Z1929,Z1929⟩,⟨(R (R Z2652 u50 50) u51 51),Z6857,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3767,Z404,Z404⟩,⟨Z1395,Z5137,Z1395,Z1395⟩,⟨Z2110,Z6114,Z2110,Z2110⟩,⟨(R u113 Z2936 113),Z7015,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z721,Z3954,Z721,Z721⟩,⟨(R u96 Z1556 96),Z5280,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6392,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3107,Z7170,Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R Z7560 u118 118),(R u65 Z65 65)⟩,⟨Z1024,Z4717,Z1024,Z1024⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5697,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2461 48),(R Z6726 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3615,(R Z7811 u118 118),(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z4942,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z5958,Z1963,Z1963⟩,⟨Z2679,Z6883,Z2679,Z2679⟩⟩,⟨⟨(R u11 Z519 11),Z3826,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1432 32),Z5178,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6148,Z2164,Z2164⟩,⟨Z2987,Z7074,Z2987,Z2987⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4124,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5307,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,(R Z6432 u118 118),Z2319,Z2319⟩,⟨(R Z3153 u117 117),(R Z7418 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z160,Z3432,Z7611,Z160⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4778,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1863,Z5744,Z1863,Z1863⟩,⟨(R u112 Z2483 112),Z6780,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3649,Z7840,(R Z321 u3 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5055,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u119 Z2017 119),(R Z6012 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2757 u50 50),Z6940,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z621,Z3855,Z621,Z621⟩,⟨(R (R Z1488 u21 21) u25 25),Z5217,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u35 Z2197 35),Z6300,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7099,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z921,Z4229,Z921,Z921⟩,⟨(R u32 Z1631 32),Z5389,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2343,Z6561,Z2343,Z2343⟩,⟨Z3184,Z7467,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z188,Z3489,Z7741,Z188⟩,⟨Z1133,Z4843,Z1133,Z1133⟩,⟨Z1886,Z5813,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z6805,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3703,Z354,Z354⟩,⟨(R u89 Z1340 89),Z5071,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2058 112),Z6064,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2861 u55 55),Z6965,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3874,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u89 Z1511 89),Z5257,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2243 48),Z6346,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,(R Z7147 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z967,Z4385,Z967,Z967⟩,⟨(R u96 Z1654 96),Z5476,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6631,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,Z7545,(R u65 Z27 65)⟩,⟨Z1010,Z4620,Z1010,Z1010⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u112 Z2428 112),(R Z6688 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z263,Z3543,Z7768,Z263⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4911,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1934,Z5870,Z1934,Z1934⟩,⟨Z2666,Z6862,Z2666,Z2666⟩⟩,⟨⟨(R u74 Z500 74),Z3774,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1404,Z5143,Z1404,Z1404⟩,⟨(R Z2134 u73 73),Z6118,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2958,Z7020,Z2958,Z2958⟩⟩,⟨⟨(R u11 Z737 11),Z3984,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1560 96),Z5289,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6400,Z2295,Z2295⟩,⟨Z3119,Z7401,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3385,Z7589,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1029,Z4742,Z1029,Z1029⟩,⟨(R u35 Z1820 35),Z5707,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2471 48),Z6733,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z299,Z3619,(R Z7818 u118 118),Z299⟩,⟨(R u96 Z1236 96),Z5001,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1974 u118 118),Z5978,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2698 49),Z6891,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z3830,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1446 96),Z5186,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,(R Z6152 u118 118),Z2168,Z2168⟩,⟨Z2992,Z7079,Z2992,Z2992⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4153,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5312,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z6446,Z2329,Z2329⟩,⟨Z3158,Z7445,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3437,Z7616,(R Z165 u3 3)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4789,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1867 u99 99),Z5760,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2501 49),Z6787,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z332,Z3660,(R Z7847 u118 118),Z332⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨(R Z2025 u99 99),Z6026,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 Z2822 119),Z6945,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,⟨(R u89 Z1499 89),Z5229,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u35 (R u11 Z2204 11) 35),Z6319,(R u35 (R u11 Z2204 11) 35),(R u35 (R u11 Z2204 11) 35)⟩,⟨Z3031,Z7104,Z3031,Z3031⟩⟩,⟨⟨Z927,Z4241,Z927,Z927⟩,⟨(R u32 Z1639 32),Z5404,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,⟨(R Z3208 u118 118),Z7472,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z192,Z3496,Z7746,Z192⟩,⟨(R Z1169 u21 21),Z4850,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1893 u33 33),Z5826,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6812,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z377,Z3710,Z377,Z377⟩,⟨(R u74 Z1347 74),Z5083,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2067 112),Z6076,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2866,Z6970,Z2866,Z2866⟩⟩,⟨⟨Z671,Z3878,Z671,Z671⟩,⟨(R u32 Z1522 32),Z5261,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6350,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3066,Z7152,Z3066,Z3066⟩⟩,⟨⟨Z979,Z4449,Z979,Z979⟩,⟨(R u96 Z1658 96),Z5508,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6642,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7496 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3335,Z7550,(R u1 Z38 1)⟩,⟨Z1015,Z4685,Z1015,Z1015⟩,⟨Z1760,Z5674,Z1760,Z1760⟩,⟨(R u112 Z2432 112),Z6713,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z272,Z3569,Z7801,Z272⟩,⟨(R u32 Z1206 32),Z4921,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1942,Z5895,Z1942,Z1942⟩,⟨Z2671,Z6867,Z2671,Z2671⟩⟩,⟨⟨(R u74 Z504 74),Z3800,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1418 32),Z5147,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2139,Z6132,Z2139,Z2139⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7028 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u11 Z743 11),Z4009,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u32 Z1574 32),Z5298,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,Z6418,Z2306,Z2306⟩,⟨(R Z3130 u57 57),(R Z7406 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z7594,(R u65 Z117 65)⟩,⟨Z1035,Z4758,Z1035,Z1035⟩,⟨(R u35 Z1826 35),Z5724,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2475 112),Z6740,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z304,Z3635,(R Z7825 u118 118),Z304⟩,⟨(R u96 Z1244 96),Z5015,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1984 35),Z5997,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2743,(R Z6896 u118 118),Z2743,Z2743⟩⟩,⟨⟨Z565,Z3843,Z565,Z565⟩,⟨(R u96 Z1456 96),Z5202,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2172 74),Z6164,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2996,Z7085,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4177,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1606 96),Z5357,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,Z6539,Z2335,Z2335⟩,⟨Z3166,Z7450,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z175,Z3446,Z7621,Z175⟩,⟨Z1114,Z4803,Z1114,Z1114⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,⟨(R u113 Z2509 113),Z6792,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z344,Z3666,Z344,Z344⟩,⟨(R (R Z1330 u10 10) u25 25),Z5063,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2038 48),Z6044,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2832 119),Z6952,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z639 u9 9),Z3863,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5236,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2218,Z6326,Z2218,Z2218⟩,⟨Z3038,Z7130,Z3038,Z3038⟩⟩,⟨⟨(R Z933 u81 81),Z4293,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1646 96),Z5414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R Z6612 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3232 u55 55),Z7477,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3505,Z7751,(R u1 Z201 1)⟩,⟨(R Z1173 u55 55),Z4868,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1899,Z5838,Z1899,Z1899⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6840,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z383,Z3758,Z383,Z383⟩,⟨(R u74 Z1353 74),Z5105,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2076 112),Z6090,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2892 u118 118),(R Z6996 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z695,Z3882,Z695,Z695⟩,⟨(R u32 Z1532 32),Z5265,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6370,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z7157,Z3080,Z3080⟩⟩,⟨⟨(R Z985 u81 81),Z4512,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u112 Z2389 112),Z6650,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7523,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3351,Z7555,(R u1 Z45 1)⟩,⟨Z1019,Z4701,Z1019,Z1019⟩,⟨(R u35 Z1770 35),Z5693,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2436 112),Z6721,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z289,Z3591,Z7806,Z289⟩,⟨(R u32 Z1215 32),Z4931,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,Z5951,Z1954,Z1954⟩,⟨Z2675,Z6873,Z2675,Z2675⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3814,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5163,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,Z6140,Z2150,Z2150⟩,⟨Z2978,Z7036,Z2978,Z2978⟩⟩,⟨⟨Z774,Z4033,Z774,Z774⟩,⟨(R u32 Z1578 32),Z5303,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,Z6423,Z2313,Z2313⟩,⟨Z3144,Z7413,Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z152,Z3425,Z7606,Z152⟩,⟨Z1039,Z4773,Z1039,Z1039⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨(R u112 Z2479 112),Z6745,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z314,Z3642,Z7832,Z314⟩,⟨(R u89 Z1284 89),Z5028,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2001 u55 55),Z6002,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2750,Z6933,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z606 74),Z3849,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1466,Z5206,Z1466,Z1466⟩,⟨(R u74 Z2182 74),Z6294,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3005,Z7092,Z3005,Z3005⟩⟩,⟨⟨(R Z906 u50 50),Z4205,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1627 32),Z5368,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,(R Z6550 u118 118),Z2339,Z2339⟩,⟨Z3177,Z7462,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z183,Z3452,(R Z7626 u118 118),Z183⟩,⟨(R u85 Z1124 85),Z4821,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1879,Z5801,Z1879,Z1879⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6799,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z349 u69 69),Z3684,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5067,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2045 48),Z6050,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6958,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨(R u85 Z1507 85),Z5252,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2238 u75 75),Z6340,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3046,Z7135,Z3046,Z3046⟩⟩,⟨⟨(R Z958 u51 51),Z4349,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1650 96),Z5453,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6626,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3236 u55 55),(R Z7482 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z247,Z3514,Z7756,Z247⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4875,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5855,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2646,Z6845,Z2646,Z2646⟩⟩,⟨⟨Z395,Z3762,Z395,Z395⟩,⟨(R u11 Z1380 11),Z5127,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6098,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7010,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u74 Z704 74),Z3886,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1546 96),Z5273,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6380,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7162,Z3101,Z3101⟩⟩,⟨⟨Z990,Z4564,Z990,Z990⟩,⟨Z1730,Z5561,Z1730,Z1730⟩,⟨(R u48 Z2404 48),Z6668,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3319,Z7528,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3324,(R Z7541 u118 118),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1001,Z4609,Z1001,Z1001⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z6682 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z258,Z3539,(R Z7762 u118 118),Z258⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4903,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1930,Z5861,Z1930,Z1930⟩,⟨Z2660,(R Z6858 u118 118),Z2660,Z2660⟩⟩,⟨⟨Z405,Z3769,Z405,Z405⟩,⟨(R u89 Z1397 89),Z5138,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2130,Z6115,Z2130,Z2130⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7016,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z724,Z3973,Z724,Z724⟩,⟨(R u96 Z1557 96),Z5284,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6394,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,Z7171,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3375,Z7564,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1025,Z4720,Z1025,Z1025⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5702,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2462 48),Z6728,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3616,Z7815,(R Z296 u69 69)⟩,⟨(R u96 Z1229 96),Z4943,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1971 u118 118),Z5960,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2680,Z6886,Z2680,Z2680⟩⟩,⟨⟨(R u11 Z522 11),Z3827,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1440 96),Z5183,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,(R Z6149 u118 118),Z2165,Z2165⟩,⟨Z2988,Z7075,Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4129,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5308,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z6440,Z2326,Z2326⟩,⟨(R Z3155 u117 117),Z7420,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z161,Z3433,Z7612,Z161⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4779,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1864,Z5745,Z1864,Z1864⟩,⟨(R u112 Z2484 112),Z6783,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3651,Z7841,(R Z322 u3 3)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5056,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨(R Z2759 u50 50),(R Z6941 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z622,Z3856,Z622,Z622⟩,⟨(R Z1490 u21 21),Z5224,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u35 (R u11 Z2198 11) 35),Z6310,(R u35 (R u11 Z2198 11) 35),(R u35 (R u11 Z2198 11) 35)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7100,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z922,Z4233,Z922,Z922⟩,⟨(R u32 Z1632 32),Z5391,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z6563,Z2344,Z2344⟩,⟨(R Z3205 u118 118),Z7468,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z189,Z3491,Z7742,Z189⟩,⟨Z1138,Z4846,Z1138,Z1138⟩,⟨Z1887,Z5815,Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z6808,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z3704,Z356,Z356⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5072,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2061 112),Z6070,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2862 u55 55),(R Z6966 u118 118),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R Z668 u69 69),Z3875,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1512 85),Z5258,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2248 48),Z6347,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,Z7149,Z3054,Z3054⟩⟩,⟨⟨Z968,Z4401,Z968,Z968⟩,⟨(R u96 Z1655 96),Z5479,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6632,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7493,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3328,Z7546,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1011,Z4629,Z1011,Z1011⟩,⟨Z1755,Z5668,Z1755,Z1755⟩,⟨(R u112 Z2429 112),Z6704,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z267,Z3563,Z7797,Z267⟩,⟨(R u119 Z1192 119),Z4912,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1936,Z5871,Z1936,Z1936⟩,⟨Z2668,Z6863,Z2668,Z2668⟩⟩,⟨⟨(R u74 Z501 74),Z3793,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1411 u75 75),Z5144,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2135 u73 73),Z6119,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2959,Z7021,Z2959,Z2959⟩⟩,⟨⟨Z739,Z3989,Z739,Z739⟩,⟨(R u96 Z1561 96),Z5290,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2302,Z6410,Z2302,Z2302⟩,⟨Z3121,Z7403,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3388,Z7590,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1030,Z4745,Z1030,Z1030⟩,⟨(R u35 Z1821 35),Z5712,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2472 112),Z6734,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z300,Z3620,Z7820,Z300⟩,⟨(R u96 Z1238 96),Z5002,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1975 u118 118),Z5980,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2736,Z6893,Z2736,Z2736⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z3831,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1450 96),Z5189,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2169 74),Z6158,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2993,Z7080,Z2993,Z2993⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4169,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5317,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6448,Z2332,Z2332⟩,⟨Z3163,Z7446,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z172,Z3439,Z7617,Z172⟩,⟨Z1095,Z4793,Z1095,Z1095⟩,⟨(R Z1868 u99 99),Z5774,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6788 u118 118),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z333,Z3661,(R Z7848 u118 118),Z333⟩,⟨Z1325,Z5060,Z1325,Z1325⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u119 Z2823 119),Z6946,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z633,Z3860,Z633,Z633⟩,⟨(R u85 Z1500 85),Z5230,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u11 Z2205 11),Z6320,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3032,Z7105,Z3032,Z3032⟩⟩,⟨⟨(R Z930 u81 81),Z4248,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1642 32),Z5405,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,Z6604,Z2348,Z2348⟩,⟨(R Z3210 u118 118),Z7473,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z193,Z3498,Z7747,Z193⟩,⟨(R (R Z1170 u21 21) u55 55),Z4854,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z1894 u33 33),Z5827,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2603 113),(R Z6813 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z378,Z3733,Z378,Z378⟩,⟨Z1348,Z5092,Z1348,Z1348⟩,⟨(R u112 Z2070 112),Z6078,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2872 119),Z6993,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z679,Z3879,Z679,Z679⟩,⟨(R u32 Z1523 32),Z5262,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6351,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,(R Z7153 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z980,Z4461,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z6644,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7498,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3337,Z7551,(R u1 Z39 1)⟩,⟨Z1016,Z4689,Z1016,Z1016⟩,⟨Z1761,Z5679,Z1761,Z1761⟩,⟨(R u112 Z2433 112),Z6716,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z285,Z3575,Z7802,Z285⟩,⟨(R u32 Z1209 32),Z4926,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1943,Z5930,Z1943,Z1943⟩,⟨Z2672,Z6868,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z505 74),Z3810,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1419 32),Z5148,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,Z6137,Z2141,Z2141⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7029 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z771 u75 75),Z4013,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1575 32),Z5300,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,Z6419,Z2310,Z2310⟩,⟨(R Z3131 u57 57),Z7408,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,Z7595,(R u65 Z126 65)⟩,⟨Z1036,Z4759,Z1036,Z1036⟩,⟨(R u35 Z1828 35),Z5726,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u112 Z2476 112),Z6741,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3637,(R Z7826 u118 118),Z308⟩,⟨(R u96 Z1245 96),Z5016,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u35 Z1988 35),Z5998,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2744,Z6898,Z2744,Z2744⟩⟩,⟨⟨(R u11 Z573 11),Z3845,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u96 Z1457 96),Z5203,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2177 74),Z6166,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2997,Z7087,Z2997,Z2997⟩⟩,⟨⟨Z883,Z4181,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5359,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,Z6542,Z2336,Z2336⟩,⟨Z3167,Z7451,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z176,Z3447,Z7622,Z176⟩,⟨(R Z1116 u21 21),Z4808,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1873,Z5785,Z1873,Z1873⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z346,Z3668,Z346,Z346⟩,⟨(R (R Z1331 u10 10) u25 25),Z5064,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u48 Z2039 48),Z6046,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2833 119),Z6953,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z640 u9 9),Z3864,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1504 89),Z5242,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2227,Z6328,Z2227,Z2227⟩,⟨Z3041,Z7131,Z3041,Z3041⟩⟩,⟨⟨(R Z934 u81 81),Z4317,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1647 96),Z5416,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6620,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3233 u55 55),Z7478,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3506,Z7752,(R u1 Z205 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z4870,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1919 u69 69),Z5849,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2616 113),Z6841,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z385,Z3759,Z385,Z385⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨Z2079,Z6092,Z2079,Z2079⟩,⟨(R u113 Z2921 113),Z6999,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z697 u10 10),Z3883,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1533 32),Z5266,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6371,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,(R Z7158 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R Z986 u81 81),Z4529,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1723,Z5541,Z1723,Z1723⟩,⟨(R u112 Z2390 112),Z6652,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7524,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3352,Z7556,(R u65 Z62 65)⟩,⟨Z1021,Z4704,Z1021,Z1021⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5694,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2437 112),Z6723,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z292,Z3595,Z7807,Z292⟩,⟨(R u32 Z1216 32),Z4932,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,Z5954,Z1955,Z1955⟩,⟨Z2676,(R Z6875 u118 118),Z2676,Z2676⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3816,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5164,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,Z6142,Z2153,Z2153⟩,⟨Z2979,Z7068,Z2979,Z2979⟩⟩,⟨⟨(R Z775 u75 75),Z4037,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1579 32),Z5304,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,Z6424,Z2314,Z2314⟩,⟨Z3147,Z7415,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z155,Z3427,(R Z7607 u118 118),Z155⟩,⟨Z1040,Z4774,Z1040,Z1040⟩,⟨Z1858,Z5741,Z1858,Z1858⟩,⟨(R u112 Z2480 112),Z6746,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z315,Z3644,(R Z7834 u118 118),Z315⟩,⟨(R u89 Z1287 89),Z5030,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u119 Z2006 119),Z6004,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2754,Z6936,Z2754,Z2754⟩⟩,⟨⟨(R Z616 u75 75),Z3850,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1476,Z5211,Z1476,Z1476⟩,⟨Z2183,Z6295,Z2183,Z2183⟩,⟨Z3006,Z7093,Z3006,Z3006⟩⟩,⟨⟨(R Z907 u50 50),Z4212,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1628 32),Z5374,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,(R Z6552 u118 118),Z2340,Z2340⟩,⟨Z3180,(R Z7463 u118 118),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z184,Z3454,Z7630,Z184⟩,⟨(R u85 Z1126 85),Z4828,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1880,Z5804,Z1880,Z1880⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3697,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1337 89),Z5068,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2047 48),Z6051,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6961,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z654,Z3869,Z654,Z654⟩,⟨Z1508,Z5253,Z1508,Z1508⟩,⟨(R (R Z2239 u75 75) u99 99),Z6342,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3047,Z7136,Z3047,Z3047⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4353,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),Z5455,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6628,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3248 119),Z7486,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z249,Z3515,Z7757,Z249⟩,⟨(R u119 Z1181 119),Z4877,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨Z2647,Z6846,Z2647,Z2647⟩⟩,⟨⟨Z398,Z3763,Z398,Z398⟩,⟨(R Z1382 u25 25),Z5128,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6110,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R Z7011 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z706,Z3894,Z706,Z706⟩,⟨(R u96 Z1547 96),Z5274,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R Z6382 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,(R Z7164 u118 118),Z3103,Z3103⟩⟩,⟨⟨Z991,Z4569,Z991,Z991⟩,⟨(R (R Z1733 u33 33) u50 50),Z5574,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6670,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3320,Z7529,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43665 ok43665)
