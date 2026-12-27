import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s16330 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9224480012531250675748) (lf 286731) (lf 286731)) (lf 16711622837) (lf 1117024664621449384) (lf 900803493189935128)) (node (node (lf 30238650343447) (lf 135251876560946) (lf 30238650343447) (lf 30238650343447)) (lf 117661570236615) (lf 9298276040563618513076) (lf 7822104113566684741648)) (node (lf 1368103) (lf 14027432081) (lf 3260675) (lf 82472901722126)) (node (lf 11879686289) (lf 121510733373595) (lf 3440975) (lf 111060741341206))) (node (node (node (lf 1006739467) (lf 135251071254566) (lf 1006739467) (lf 1006739467)) (lf 1126004372998078618) (lf 16174915757) (lf 927828389891694622)) (node (node (lf 118759605084310) (lf 130855977467986) (lf 118759605084310) (lf 118759605084310)) (lf 120410416455883) (lf 1117028513516011702) (lf 7896017195049270280216)) (node (lf 3288670245) (lf 134154915848402) (lf 3277077) (lf 7453232281387094294542)) (node (lf 1482805) (lf 14832853149) (lf 3228003) (lf 134150485868566))) (node (node (node (lf 94568470151309) (lf 2015350) (lf 94568470151309) (lf 94568470151309)) (lf 4228341815) (lf 1144045712696787118) (lf 963865983540813870)) (node (lf 119859250970779) (lf 990906280989769868) (lf 140204713140411) (lf 8855392010868080934952)) (node (lf 33538124849165) (lf 122609976631495) (lf 3227943) (lf 9076599803072016171022)) (node (lf 1098981675520925860) (lf 14967038111) (lf 3211639) (lf 130852219371546))) (node (node (node (lf 13892722831) (lf 130855977467986) (lf 13892722831) (lf 13892722831)) (lf 1564857) (lf 16309182643) (lf 1116994970222878778)) (node (lf 999903581552459926) (lf 122609439694991) (lf 69827243729007) (lf 7453232280287582666764)) (node (lf 131403519221927) (lf 14564384921) (lf 3473729) (lf 9224470993237368012814)) (node (lf 135801968418967) (lf 1990891) (lf 711647910458277904) (lf 127554355527716)))) (node (node (node (node (lf 1630351) (lf 111061815083046) (lf 1630351) (lf 1630351)) (lf 67624193450035) (lf 8255299691) (lf 963853888912646168)) (node (node (lf 1252030385236410391) (lf 9224416969833048768562) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 128107668906183) (lf 69827109511223) (lf 7822203192758487072784)) (node (lf 1324087980348203042) (lf 1522263958689046594) (lf 3326211) (lf 9224047654872394416142)) (node (lf 1466419) (lf 122610245001371) (lf 3227987) (lf 134150485868566))) (node (node (node (lf 5033287691) (lf 111062620389426) (lf 5033287691) (lf 5033287691)) (lf 4094074925) (lf 1135039063197843628) (lf 963857187447791646)) (node (node (lf 32437673631771) (lf 134156391448686) (lf 32437673631771) (lf 32437673631771)) (lf 128656686547147) (lf 13872496543862660726840) (lf 7895963155152276619294)) (node (lf 101716168335525) (lf 65426781003847) (lf 3293463) (lf 108861181181966)) (node (lf 7852171301) (lf 16980353229) (lf 3178857) (lf 9224281846451064619030))) (node (node (node (lf 1171471) (lf 127556637229126) (lf 1171471) (lf 1171471)) (lf 12819325111) (lf 132507192074417) (lf 1144009971319988270)) (node (lf 121506572230797) (lf 43435743043599) (lf 138004481663163) (lf 7822338320538517733428)) (node (lf 11879686285) (lf 118211661586583) (lf 3457325) (lf 127552879132686)) (node (lf 65424633258023) (lf 1585318752055656528) (lf 3449251) (lf 108861986488346))) (node (node (node (lf 1140973581) (lf 130857453863016) (lf 1140973581) (lf 1140973581)) (lf 1515697) (lf 1675407239156768820) (lf 963883575726948419)) (node (lf 319523) (lf 8781587041621250719886) (lf 140204578824383) (lf 111060070252556)) (node (lf 1071953480082833550) (lf 16711885001) (lf 3211591) (lf 90170020102166)) (node (lf 9076653869361651925142) (lf 15638241445) (lf 837748700024881168) (lf 137449960325156)))) (node (node (node (node (lf 108862792450190) (lf 137450094542886) (lf 108862792450190) (lf 108862792450190)) (lf 138001394393267) (lf 2056427) (lf 1134990677302861848)) (node (node (lf 12282224791) (lf 115462009143366) (lf 12282224791) (lf 12282224791)) (lf 1044953874766045382) (lf 1684415537923153974) (lf 6641539518842936737816)) (node (lf 12282355879) (lf 133055269994707) (lf 3211529) (lf 6567779558648170446862)) (node (lf 1378133375436873762) (lf 138003407790235) (lf 3424599) (lf 8781451902290172985366))) (node (node (node (lf 24740957921293) (lf 135251876560946) (lf 24740957921293) (lf 24740957921293)) (lf 12685107357) (lf 62129856700463) (lf 1116985074618007587)) (node (node (lf 10404369013426501148682) (lf 8560235117180634153034) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1495245658989871116) (lf 1121531562716496056) (lf 7896134291938117009438)) (node (lf 128105521160357) (lf 65426780905495) (lf 3490079) (lf 130851414065166)) (node (lf 134702859460787) (lf 8523604055) (lf 3285391) (lf 9224470997635414523926))) (node (node (node (lf 43433863553039) (lf 137452242026566) (lf 43433863553039) (lf 43433863553039)) (lf 12819292335) (lf 16846332147) (lf 963870381587218467)) (node (lf 120958896808076) (lf 100949364644899552838074382) (lf 9372081034554964132026) (lf 78074720927756)) (node (lf 12684992653) (lf 9076770979996205891734) (lf 3195187) (lf 137448483930126)) (node (lf 101717107957927) (lf 1810649) (lf 3244411) (lf 91270471270436))) (node (node (node (lf 936845489248256140) (lf 134156391448686) (lf 936845489248256140) (lf 936845489248256140)) (lf 680003) (lf 139104664576213) (lf 1080980466318344227)) (node (lf 1315079681179164706) (lf 5436465225) (lf 1148555360443547838) (lf 135249326424076)) (node (lf 3288719401) (lf 1794139) (lf 3342663) (lf 9076536757075279380502)) (node (lf 3825655849) (lf 66528037642313) (lf 963849490866135056) (lf 9224173767756588924964)))) (node (node (node (node (lf 145138219417616) (lf 115459861659686) (lf 145138219417616) (lf 145138219417616)) (lf 138001528610971) (lf 16846250187) (lf 783713199668355102)) (node (node (lf 1253401) (lf 137452242026566) (lf 1253401) (lf 1253401)) (lf 58829174300683) (lf 140204444672183) (lf 7379454317788934766616)) (node (lf 2751782949) (lf 7852433491) (lf 3211535) (lf 8781388847497343172622)) (node (lf 1089973376620331187) (lf 8389369933) (lf 3440993) (lf 111060741341206))) (node (node (node (lf 95118293082253) (lf 1720402) (lf 95118293082253) (lf 95118293082253)) (lf 16980091061) (lf 140203907735727) (lf 918829986596020270)) (node (node (lf 102265185861787) (lf 9224471046013926146158) (lf 102265185861787) (lf 102265185861787)) (lf 121509793849485) (lf 69827377979451) (lf 7822230227550390878248)) (node (lf 1044936280432255142) (lf 119311441748167) (lf 3309861) (lf 97866064740366)) (node (lf 846777897163571364) (lf 17114587355) (lf 3178869) (lf 1261594))) (node (node (node (lf 9961448981879765196810) (lf 134153975529546) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 17114325167) (lf 16577880275) (lf 1144014369366499382)) (node (lf 87421577519247) (lf 122609439695047) (lf 16980599029) (lf 84671790792716)) (node (lf 11142112670088899641358) (lf 5973401673) (lf 3359035) (lf 9076842997451894620174)) (node (lf 105015642841239) (lf 876579) (lf 3506559) (lf 97867541135396))) (node (node (node (lf 151736094523416) (lf 137455329034356) (lf 151736094523416) (lf 151736094523416)) (lf 1468216364308684866) (lf 139104664461525) (lf 1144031961552699427)) (node (lf 1026919682631073957) (lf 14027448521) (lf 3195139) (lf 6051207674188580175886)) (node (lf 11879702701) (lf 67626072629275) (lf 3244363) (lf 7453232285785140805654)) (node (lf 12416639145) (lf 1621357445551554600) (lf 756688302966595608) (lf 9224416962136467374116))))) (node (node (node (node (node (lf 141841429446666) (lf 97867675353126) (lf 141841429446666) (lf 141841429446666)) (lf 12416524441) (lf 1080992018976014504) (lf 927825091356811288)) (node (node (lf 47830836387863) (lf 8781560004074392862770) (lf 47830836387863) (lf 47830836387863)) (lf 1646665) (lf 9298262528114529304756) (lf 7822122127965194256400)) (node (lf 30239724216359) (lf 16174948553) (lf 3285391) (lf 8559964868217642598414)) (node (lf 16174686381) (lf 122610245066955) (lf 3490127) (lf 115458787917846))) (node (node (node (lf 1812045835) (lf 9224281855247157641254) (lf 1812045835) (lf 1812045835)) (lf 1548349) (lf 1135039063198040268) (lf 927828389891956766)) (node (node (lf 118759605084310) (lf 135254024044626) (lf 118759605084310) (lf 118759605084310)) (lf 129207314800843) (lf 1144050111280234678) (lf 7822194192156302082076)) (node (lf 3825541157) (lf 134155184283858) (lf 3326229) (lf 9076545759876487626766)) (node (lf 3557187621) (lf 14832804045) (lf 3260771) (lf 135249997512726))) (node (node (node (lf 112160656195725) (lf 2048122) (lf 112160656195725) (lf 112160656195725)) (lf 8523341879) (lf 13577312605488242360368) (lf 1080959575597277230)) (node (lf 1286173) (lf 1695823) (lf 140204578857179) (lf 9150539916047970631720)) (node (lf 1351112876781576204) (lf 135804653068499) (lf 3260711) (lf 9224173755661961019406)) (node (lf 1499191) (lf 17114587343) (lf 3252619) (lf 134150754304026))) (node (node (node (lf 13892837519) (lf 134154512400466) (lf 13892837519) (lf 13892837519)) (lf 1564849) (lf 9224480056519836713138) (lf 1144016568389754938)) (node (lf 999903581552459918) (lf 131405532717199) (lf 14093884496544365527102) (lf 97865930522636)) (node (lf 131404458746023) (lf 14564368585) (lf 3522881) (lf 9224480000436622770190)) (node (lf 135802505322663) (lf 16242262244) (lf 756683904920084496) (lf 130852890460196)))) (node (node (node (node (lf 1368215) (lf 130853024677926) (lf 1368215) (lf 1368215)) (lf 67623924949019) (lf 7449960523) (lf 981868287690563608)) (node (node (lf 1252047977422454807) (lf 9224443991430813040690) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 118761216090310) (lf 66528440148023) (lf 8855247882485865283600)) (node (lf 100617059377319) (lf 1522266157712302146) (lf 3350935) (lf 84671925010446)) (node (lf 32439284441139) (lf 138003407855819) (lf 3277139) (lf 135249997512726))) (node (node (node (lf 5033385995) (lf 115460666966066) (lf 5033385995) (lf 5033385995)) (lf 4094009373) (lf 1135035764260307116) (lf 1080950779504255006)) (node (node (lf 50031738740763) (lf 137454926381166) (lf 50031738740763) (lf 50031738740763)) (lf 128657491853515) (lf 136905775554793) (lf 9371729702649489375262)) (node (lf 128104447402149) (lf 47834326425623) (lf 3326231) (lf 111060204470286)) (node (lf 101716973740197) (lf 14832738461) (lf 3309929) (lf 8781695096670051434518))) (node (node (node (lf 43431850270731) (lf 130855172161606) (lf 43431850270731) (lf 43431850270731)) (lf 12819325103) (lf 132506789224625) (lf 837769590745808950)) (node (lf 120956816408716) (lf 61028197556239) (lf 9372081034555501134042) (lf 8855392028460266979400)) (node (lf 103915460010125) (lf 135804116164759) (lf 3457327) (lf 130851414065166)) (node (lf 65424633258007) (lf 1827037) (lf 3539321) (lf 115459056353306))) (node (node (node (lf 10035389090457605750796) (lf 134155988795496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 104466222612656) (lf 1675405039931916340) (lf 1117005965339246659)) (node (lf 417827) (lf 8781650092566125297806) (lf 140204310388927) (lf 127552744914956)) (node (lf 1071961176731410574) (lf 14564270233) (lf 3227975) (lf 6567779563046216957974)) (node (lf 9076626847213796245654) (lf 2007269) (lf 900799095143424016) (lf 7453286336677250744356)))) (node (node (node (node (lf 2751668241) (lf 97867675353126) (lf 2751668241) (lf 2751668241)) (lf 138001394393243) (lf 1925323) (lf 1143997876691820568)) (node (node (lf 14429708439) (lf 127556637229126) (lf 14429708439) (lf 14429708439)) (lf 1663051) (lf 1684412239320891446) (lf 7600770210677578252312)) (node (lf 100067236446375) (lf 133055538430163) (lf 3293449) (lf 90169483231246)) (node (lf 102816619602099) (lf 9224371956933029675210) (lf 3473751) (lf 9076599807470062682134))) (node (node (node (lf 42333143965709) (lf 137450899849266) (lf 42333143965709) (lf 42333143965709)) (lf 16980091067) (lf 69826438324303) (lf 927836086473351212)) (node (node (lf 120407194837147) (lf 9076743951245441122378) (lf 120407194837147) (lf 120407194837147)) (lf 14027432139) (lf 1121530463204868280) (lf 9150512888952648220702)) (node (lf 8560118009301034123428) (lf 103366625961301253300994070) (lf 3178789) (lf 134149948997646)) (node (lf 134702322573477) (lf 6376054815) (lf 3342703) (lf 9224480004834669281302))) (node (node (node (lf 25840603750411) (lf 115462277578826) (lf 25840603750411) (lf 25840603750411)) (lf 12819292319) (lf 16443662547) (lf 1116992771199516707)) (node (lf 1302559) (lf 114912858300615) (lf 9298289549712696230074) (lf 78074720927756)) (node (lf 1433647) (lf 9076798002144061472918) (lf 3277107) (lf 7748542316153569624078)) (node (lf 135802102669491) (lf 1810641) (lf 3359103) (lf 91270471270436))) (node (node (node (lf 114361021636750) (lf 135255903092846) (lf 114361021636750) (lf 114361021636750)) (lf 1630279) (lf 136905641205973) (lf 1117009263874179107)) (node (lf 1315079681447600162) (lf 5436448841) (lf 1148555359906676926) (lf 137448349712396)) (node (lf 3288703017) (lf 67626072694859) (lf 3424585) (lf 9224110709665224228886)) (node (lf 3825639465) (lf 66528037642281) (lf 1116971880478433296) (lf 108862657576996)))) (node (node (node (node (lf 145140366901264) (lf 127554489745446) (lf 145140366901264) (lf 145140366901264)) (lf 138001260109979) (lf 16175161517) (lf 783713201077731358)) (node (node (lf 204823) (lf 127556905664586) (lf 204823) (lf 204823)) (lf 58829979607051) (lf 140204310192311) (lf 7895963151853741735960)) (node (lf 57727112241189) (lf 134704738771155) (lf 3244303) (lf 9076536752677232869390)) (node (lf 133053122248883) (lf 14832853205) (lf 3514795) (lf 115458787917846))) (node (node (node (lf 112710479126669) (lf 1900648) (lf 112710479126669) (lf 112710479126669)) (lf 12684992669) (lf 1144046262788374734) (lf 927837185984806947)) (node (node (lf 119857371906203) (lf 9224480053213180903534) (lf 119857371906203) (lf 119857371906203)) (lf 13758980237) (lf 68727732002907) (lf 7896026211044618059816)) (node (lf 1044936280432255140) (lf 135804250415315) (lf 3326245) (lf 7453286324582622838798)) (node (lf 1098981675520925874) (lf 14967070879) (lf 3277173) (lf 108861986488346))) (node (node (node (lf 9961593097067841052682) (lf 135253487173706) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 17114325151) (lf 16577880243) (lf 927843783054745658)) (node (lf 122606218076303) (lf 131405532717255) (lf 16980598973) (lf 90169349013516)) (node (lf 11142328850567662002214) (lf 14564384981) (lf 3473723) (lf 9224416950041839468558)) (node (lf 135802505322675) (lf 194620672196642) (lf 684626310546522128) (lf 1343524))) (node (node (node (lf 151738242203672) (lf 137455463252086) (lf 151738242203672) (lf 151738242203672)) (lf 1468220762355195970) (lf 139104664330421) (lf 1144031961552699459)) (node (lf 125355869667493) (lf 14027448465) (lf 3219847) (lf 6124994650483552600078)) (node (lf 11879702697) (lf 121510733439179) (lf 3260747) (lf 97866601611286)) (node (lf 16711622839) (lf 1621361843598065704) (lf 783709902542848024) (lf 9076870031144286797860))))) (node (node (node (node (node (lf 1237135) (lf 1359910) (lf 1237135) (lf 1237135)) (lf 16711622809) (lf 1117020815994978472) (lf 927825091357073432)) (node (node (lf 47832447000599) (lf 9224281861844227407922) (lf 47832447000599) (lf 47832447000599)) (lf 7047028807) (lf 2023543) (lf 6862945479326081286160)) (node (lf 1324083581899038754) (lf 16174948497) (lf 3293443) (lf 9002686725987477143566)) (node (lf 11879653521) (lf 122610245066907) (lf 3162451) (lf 127553416003606))) (node (node (node (lf 5033271307) (lf 1458226) (lf 5033271307) (lf 5033271307)) (lf 4094124085) (lf 1135039063198040236) (lf 954849988058570782)) (node (node (lf 14497022105) (lf 130857453863016) (lf 14497022105) (lf 14497022105)) (lf 1053962173398221003) (lf 2039929) (lf 7822338307344378200092)) (node (lf 7046766629) (lf 134155184308437) (lf 3211543) (lf 97866064740366)) (node (lf 64324987412517) (lf 16980353237) (lf 3309923) (lf 8560181045397803286550))) (node (node (node (lf 112161729937549) (lf 111063962566726) (lf 112161729937549) (lf 112161729937549)) (lf 4228243487) (lf 16175194345) (lf 1116988373153112110)) (node (lf 1946378253) (lf 44535523106831) (lf 140204578791611) (lf 7822338316140471222316)) (node (lf 97318390243469) (lf 122609976631447) (lf 3309863) (lf 108861181181966)) (node (lf 31339772698647) (lf 14966972575) (lf 3277175) (lf 135250265948186))) (node (node (node (lf 927837191354318991) (lf 135254024044626) (lf 927837191354318991) (lf 927837191354318991)) (lf 1548473) (lf 2007157) (lf 927851479636181059)) (node (lf 999903581552427150) (lf 131406606491847) (lf 14093884494345342271550) (lf 1146892)) (node (lf 855780697969049742) (lf 16711885013) (lf 3547567) (lf 84672461881366)) (node (lf 135801968320663) (lf 1908965) (lf 783705503086960656) (lf 134151425392676)))) (node (node (node (node (lf 1630359) (lf 134151559610406) (lf 1630359) (lf 1630359)) (lf 11585104751533025091610) (lf 8255266891) (lf 1080947480969109528)) (node (node (lf 1252047979033067543) (lf 9224480020227832070194) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 127557309112518) (lf 69826975031351) (lf 7822338300747308433424)) (node (lf 11745435815) (lf 1522266157846519874) (lf 3482023) (lf 84671925010446)) (node (lf 1378131176279400482) (lf 120410684874907) (lf 3293523) (lf 137449020801046))) (node (node (node (lf 9814001127880497659915) (lf 127555295051826) (lf 9814001127880497659915) (lf 9814001127880497659915)) (lf 12685107381) (lf 1135039062795190444) (lf 1116979577060089886)) (node (node (lf 10404368998033204142090) (lf 137455463252086) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 128657491869899) (lf 1121531563521933496) (lf 6715425577628246376478)) (node (lf 128104984289447) (lf 65426781003799) (lf 3244315) (lf 115458251046926)) (node (lf 134702591025331) (lf 16980353181) (lf 3342697) (lf 9224416954439885979670))) (node (node (node (lf 25840603766799) (lf 134153707094086) (lf 25840603766799) (lf 25840603766799)) (lf 12819325087) (lf 1085498367650955440) (lf 927841584031383587)) (node (lf 120958896808090) (lf 61028197523471) (lf 9372081034555501134010) (lf 9150539933640156676168)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 3506479) (lf 134149948997646)) (node (lf 34638307581975) (lf 1827033) (lf 3187075) (lf 134150754304026))) (node (node (node (lf 97316511015053) (lf 135255500439656) (lf 97316511015053) (lf 97316511015053)) (lf 581699) (lf 1675407238955171892) (lf 963886874261880867)) (node (lf 1351717) (lf 8781650092566125265038) (lf 1148555360443678942) (lf 130851279847436)) (node (lf 1071961176664227982) (lf 16711884953) (lf 3260743) (lf 7453223278585886048278)) (node (lf 9076653869361651826838) (lf 1876133) (lf 927820693310300176) (lf 8781451909986754379812)))) (node (node (node (node (lf 4899151889) (lf 7453286337776762372134) (lf 4899151889) (lf 4899151889)) (lf 105015911276699) (lf 16846282987) (lf 927827290380328988)) (node (node (lf 118209782210711) (lf 130855172161606) (lf 118209782210711) (lf 118209782210711)) (lf 58829979639883) (lf 1684415537855774774) (lf 6715371531134182948888)) (node (lf 1384489) (lf 133055538446547) (lf 3326217) (lf 7453223274187839537166)) (node (lf 133602945179827) (lf 9224371956933029675162) (lf 3539287) (lf 9224173760060007530518))) (node (node (node (lf 42334217707533) (lf 1622086) (lf 42334217707533) (lf 42334217707533)) (lf 12685058221) (lf 69826438094895) (lf 837765192699297838)) (node (node (lf 120409073885339) (lf 9224444004624952574026) (lf 120409073885339) (lf 120409073885339)) (lf 114912724082829) (lf 2056315) (lf 9371873817837565493278)) (node (lf 1044931881915957412) (lf 103367511432038939215151126) (lf 3195173) (lf 135249460641806)) (node (lf 134702591025317) (lf 14967070935) (lf 3457393) (lf 90170288537626))) (node (node (node (lf 43432789794827) (lf 127556905664586) (lf 43432789794827) (lf 43432789794827)) (lf 17114325175) (lf 16443662515) (lf 1116992771199623222)) (node (lf 17044242358287) (lf 131405666967755) (lf 9372076526007534436538) (lf 82472767504396)) (node (lf 34637770711055) (lf 9076798001593970114710) (lf 3309875) (lf 8781559984283183562766)) (node (lf 135802102669479) (lf 1777873) (lf 3383707) (lf 7453232293481722200100))) (node (node (node (lf 114361021636748) (lf 137454926381166) (lf 114361021636748) (lf 114361021636748)) (lf 47834058006599) (lf 136905641205941) (lf 1117010363385823267)) (node (lf 125906229469349) (lf 7583965201) (lf 1148553160883421374) (lf 115458116829196)) (node (lf 3288702993) (lf 50033349713947) (lf 3457353) (lf 91269531746326)) (node (lf 8120639513) (lf 62129453998121) (lf 702645107102547992) (lf 127554355527716)))) (node (node (node (node (lf 145140367032336) (lf 130853024677926) (lf 145140367032336) (lf 145140367032336)) (lf 1126004373065261210) (lf 16175112397) (lf 837756396606275614)) (node (node (lf 12349284502) (lf 130855440597066) (lf 12349284502) (lf 12349284502)) (lf 99740291233316286277107722) (lf 1144050661371822294) (lf 9371729699350954491928)) (node (lf 3288670247) (lf 1098999269854716114) (lf 3457297) (lf 9224110705267177717774)) (node (lf 133053390684339) (lf 14832853197) (lf 3162467) (lf 127553416003606))) (node (node (node (lf 112711552868493) (lf 1949806) (lf 112711552868493) (lf 112711552868493)) (lf 16980091053) (lf 1144046262788374702) (lf 927837185984978990)) (node (lf 981886983952629915) (lf 14027432077) (lf 68727732002875) (lf 7379535391378320605224)) (node (lf 1417261) (lf 119311441748119) (lf 3162407) (lf 8560090969007209201678)) (node (lf 1098979476296319140) (lf 14967038159) (lf 3309941) (lf 111061009776666))) (node (node (node (lf 9961593105863934074890) (lf 137452510462026) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1441185969646010416) (lf 16846315731) (lf 954865381221548067)) (node (lf 855771350710796430) (lf 113813078204559) (lf 1139548161054572732) (lf 7453223273088327909388)) (node (lf 11142328850567662002190) (lf 14564384969) (lf 3350935) (lf 9224443971639603740686)) (node (lf 100617327796375) (lf 1925349) (lf 702640711203520528) (lf 108862657576996))) (node (node (node (lf 151738242203676) (lf 108863597101106) (lf 151738242203676) (lf 151738242203676)) (lf 1468220762757849154) (lf 134705544077493) (lf 1144050653250650147)) (node (lf 125356406538405) (lf 14027432137) (lf 3227907) (lf 82472901722126)) (node (lf 16174686383) (lf 121510733439131) (lf 3342667) (lf 1228822)) (node (lf 12416622761) (lf 136904835899561) (lf 810731499300347928) (lf 9224443983734231646244))))) (node (node (node (node (node (lf 1368207) (lf 108862791794726) (lf 1368207) (lf 1368207)) (lf 1531963) (lf 1925227) (lf 954846689523687448)) (node (node (lf 47832447049751) (lf 9003056040948131495986) (lf 47832447049751) (lf 47832447049751)) (lf 12101532535098593321030) (lf 69827109511255) (lf 7822194185559232315408)) (node (lf 1324087979945549858) (lf 1728595) (lf 3318163) (lf 9076473702282449567758)) (node (lf 16174686353) (lf 138003676356811) (lf 3195219) (lf 130851950936086))) (node (node (node (lf 1812062219) (lf 108863597101106) (lf 1812062219) (lf 1812062219)) (lf 4094124077) (lf 1080992568731861164) (lf 963857187447529502)) (node (node (lf 1269787) (lf 135255500439656) (lf 1269787) (lf 1269787)) (lf 119860593524939) (lf 66528440393833) (lf 6715371534432717832222)) (node (lf 97318121824421) (lf 1761367) (lf 3277079) (lf 1163278)) (node (lf 7852171315) (lf 14832803997) (lf 3342691) (lf 8781559988681230073878))) (node (node (node (lf 112161730035853) (lf 115462009143366) (lf 112161730035853) (lf 112161730035853)) (lf 8523341871) (lf 16175194289) (lf 1135002771931029550)) (node (lf 103914386186381) (lf 61028197556295) (lf 140204578660539) (lf 7896026217641687826484)) (node (lf 11879686309) (lf 135804116164807) (lf 3326247) (lf 115458251046926)) (node (lf 30239992635415) (lf 17114587295) (lf 3309943) (lf 137449289236506))) (node (node (node (lf 1187857) (lf 137453047332946) (lf 1187857) (lf 1187857)) (lf 1548465) (lf 68727597867093) (lf 1117002666804314147)) (node (lf 303139) (lf 8781650092566125297862) (lf 140204578889967) (lf 108861046964236)) (node (lf 1071961176731410598) (lf 14564368537) (lf 3162439) (lf 84672461881366)) (node (lf 9076653869361651925158) (lf 16443580645) (lf 783705504496336912) (lf 135250937036836)))) (node (node (node (node (lf 1630375) (lf 135251071254566) (lf 1630375) (lf 1630375)) (lf 103916399648923) (lf 1958123) (lf 1116976278524944408)) (node (node (lf 1252047979033116695) (lf 111063962566726) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 127557845983430) (lf 1684415537923154006) (lf 6198817661073102192664)) (node (lf 12282306727) (lf 119861130461395) (lf 3178761) (lf 90169483231246)) (node (lf 1378133375302656034) (lf 138003407855771) (lf 3342675) (lf 97866601611286))) (node (node (node (lf 1155085) (lf 130853829984306) (lf 1155085) (lf 1155085)) (lf 12685107373) (lf 1957999) (lf 954855485616750627)) (node (node (lf 10404369013426366930954) (lf 8781695123058330501190) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1679437) (lf 1121531563521802424) (lf 7896017198347805163550)) (node (lf 128104984289445) (lf 65427317907479) (lf 3277083) (lf 127552879132686)) (node (lf 103915996995749) (lf 6376054863) (lf 3244399) (lf 9224443976037650251798))) (node (node (node (lf 43432789811215) (lf 135253218738246) (lf 43432789811215) (lf 43432789811215)) (lf 17114325179) (lf 16577896691) (lf 954863182198259747)) (node (lf 990895282651873420) (lf 100949364644900102929465414) (lf 9372081034555501002938) (lf 9150666041026793046100)) (node (lf 11611185293) (lf 9076798002144061571222) (lf 3162419) (lf 135249460641806)) (node (lf 65424633159703) (lf 1827025) (lf 3219847) (lf 137449289236506))) (node (node (node (lf 114358941237388) (lf 137454523727976) (lf 114358941237388) (lf 114358941237388)) (lf 614467) (lf 136905641320629) (lf 981901273039798307)) (node (lf 1315075283132653602) (lf 8781650092016033906830) (lf 1148555360443678910) (lf 134149814779916)) (node (lf 3288719405) (lf 9150562459341049888920) (lf 3293511) (lf 8781388851895389683734)) (node (lf 9076653868811560468630) (lf 16443547813) (lf 927820693310562320) (lf 9076599815166644076580)))) (node (node (node (node (lf 4899282969) (lf 108862791794726) (lf 4899282969) (lf 4899282969)) (lf 138001528610995) (lf 16040943819) (lf 954848888546943004)) (node (node (lf 963870386419859607) (lf 135253218738246) (lf 963870386419859607) (lf 963870386419859607)) (lf 50033081278475) (lf 140204444672243) (lf 6862945483724127797272)) (node (lf 26940786663461) (lf 1744981) (lf 3358987) (lf 8560027918612425900046)) (node (lf 102266796671155) (lf 9224371956933029609626) (lf 3318163) (lf 108861718052886))) (node (node (node (lf 42334217805837) (lf 1654858) (lf 42334217805837) (lf 42334217805837)) (lf 12685058205) (lf 13503584176538449985582) (lf 900815587818102830)) (node (node (lf 120409073901723) (lf 9224471042715391262824) (lf 120409073901723) (lf 120409073901723)) (lf 14832738507) (lf 69827377979483) (lf 7379508369780556333096)) (node (lf 1044936279962468516) (lf 103367511432038389123694614) (lf 3260709) (lf 137448483930126)) (node (lf 134702859460773) (lf 14967070927) (lf 3482023) (lf 91269800181786))) (node (node (node (lf 43433863667727) (lf 130855440597066) (lf 43433863667727) (lf 43433863667727)) (lf 12819226783) (lf 16846348531) (lf 1144014369366392867)) (node (lf 10551960982613777399822) (lf 114912858300559) (lf 68727732084829) (lf 84671790792716)) (node (lf 61026049777679) (lf 1777753) (lf 3326259) (lf 9224281842053018107918)) (node (lf 105015642841255) (lf 122060556402896) (lf 3441023) (lf 9002758795676143108132))) (node (node (node (lf 5704687645) (lf 135256305746036) (lf 5704687645) (lf 5704687645)) (lf 12027664488512367419458) (lf 136905641074869) (lf 1117010363385823299)) (node (lf 98967590600869) (lf 14027448525) (lf 3162371) (lf 9224281840953506480140)) (node (lf 7583703057) (lf 67626072694811) (lf 3195211) (lf 91269531746326)) (node (lf 12416639157) (lf 66527500509225) (lf 711652306357305368) (lf 8781559996377811468324)))) (node (node (node (node (lf 145140367032344) (lf 134151559610406) (lf 145140367032344) (lf 145140367032344)) (lf 1126003273486450842) (lf 16980517069) (lf 900806791725080606)) (node (node (lf 14496768150) (lf 135253487173706) (lf 14496768150) (lf 14496768150)) (lf 99740291233317385788735498) (lf 1144050661371822262) (lf 6715425574329711493144)) (node (lf 7046766631) (lf 120960776315090) (lf 3178773) (lf 91268994875406)) (node (lf 133053390700723) (lf 16980353243) (lf 3195235) (lf 130851950936086))) (node (node (node (lf 112711552966797) (lf 1998964) (lf 112711552966797) (lf 112711552966797)) (lf 16980091037) (lf 1080995317913600174) (lf 963865983540641827)) (node (lf 119859250954395) (lf 14832738445) (lf 13946306040904549089338) (lf 7822320299542938452008)) (node (lf 26941055082509) (lf 135804250415255) (lf 3211559) (lf 9002812826777043746830)) (node (lf 1098981675319574692) (lf 17114587351) (lf 3342709) (lf 127553684439066))) (node (node (node (lf 9961593105864873598986) (lf 127557442535506) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564861) (lf 16846315699) (lf 963872580610580538)) (node (lf 999886538786652302) (lf 131406606491851) (lf 2089087) (lf 91268860657676)) (node (lf 97318524477583) (lf 16711885015) (lf 3375425) (lf 9076897040647423164430)) (node (lf 135801968418983) (lf 1990885) (lf 711647908310794256) (lf 111061680865316))) (node (node (node (lf 1237015) (lf 130853829984306) (lf 1237015) (lf 1237015)) (lf 14430101703) (lf 9298276040563618513108) (lf 1144050653250650179)) (node (lf 125356406571173) (lf 16174948557) (lf 3252619) (lf 6567716508253387145230)) (node (lf 11879686313) (lf 138003542139083) (lf 3457357) (lf 108861718052886)) (node (lf 12416622745) (lf 1117024664621449416) (lf 819738699561877528) (lf 9224471005331995918372))))))
set_option maxRecDepth 524288 in
private def p16330 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109a10fc411120906fe10f825f044106f60df8265037926fe0108504937b11b418589bb8b1a16f24dcc5b9061526de08a80fc936b0b7415649b388c20c524d8c527011123d607488f4935f047c082417781d20cc40e78176935b071c45e4991804e264202ec51900b90ba617485a6935723744d4c8d51179269e074853f021126961c682aa9347046c08249a1835203c2365c3f30d95267e227899a91cf239c0c745ad8a1616b24cec00702d5266e1f583e29333070c0d0819a932f04544b04995881e0f8a4c9c8f904f9264606a805e931f15bc46b498d82ae04124c5c0270a0926261f683e291c709c44714987838e14c2473c8e70615261629a88c1020d260e46481068a2b14542b8498188260aec154497f881e10ea4bec413055125ee1cd839692f3003c0b44203840602924bbc36306b60a024bac45d071e0c4a4b9c32904f9238e19688e292e30dc406180be92df0724083496d839e041a4b5c38f129525a60e5819092cf08d40bc826a92cb114423d84d292c7072445e45d588be06bc2ea40a386ce028a4b0c1a101f9250e08381151285257e2e285429287250c07e495d8386041a2e9c32904f5138e2e984e292b707f409c49598366066a0dac32d128104c609881b50b392486180892092af0c9c13e495589a6133412a891e83df07ec25741eb83de09840f54953839e254608f8106929f0dc4193894a929b073c177494b88ba0c524a4c06d0081251e16489458ade09f24a1c1a111791f3618c87cc92830c64184493f88a22462268c1cb1261133e26883e1099d24f6163827c9277002449cc00d0e0124de0e788be8aef15dc14f493586be12ba499c371061924c60d288bc925f046427e4913850a09ea235c4a708d523e62b4830891c7026c046852711dd236628288c38aaa22f22eac2110339086610982188b9f06d4094859c8b9b069c45e43ad860201ca10cc21904d508fe1d6823f01a1172612980e48b770b2446640ef824a03ba2dcc58d0a7116de18c81a70b630c2447388bc8b5307742c54597882a165a2d2c1cb0925166e13880028b33117c10d819c8b2f114447c4525917a1494046448f89be123a2c1c2c904f903be07380ee84ef09b413b427b84da09ea078c0e701e10a76137829c853f09bc14f455d8b36160a001c55d0005155e2ae85568a57157429545238aba148a28ac55d0a2914a62cb85288a27165c289457f8b6e15fa2a5c5b70a9515262db85488b2317242c845738b9215ca016c5d5005915862d885ba8a5f16c429745218b621482288c5cf0a21145e2e685b88a1317342d443db8b4a0f6a1e4c599079109762b0825c805b145c01640038a12000a184c27106110c36138830c8b5f03ac46c418f81d6063a083c0e9020d0416074810484fb09b413e456581ce244a2afc55f04b9158e12e85650ac50bbe07488e285d30f6c46185ae82db0bbc1e782e882d305a4131816c8b4f10242d3492b84da24aa496c8c70a6924ae074817684f3232c13c492987d20702493c33104f911e601384788927129c2494925871a0ab2491c4930ada17162d885c481e7039c079419181d6064246bc26d04f1170e2b5854d8b8616ba298c0eb11ad05760ae85310b361532466c26d119923d629f81068b4f138421b451b8b4e0f6a27ec0e911e911e606a805f000613f428d447188e211e41f14921830201c248fc3b909e90a3e182818700e50a3614683d5051d247617e839d07ad151e23d83a509b90bd622d831481430d8405041778a8e041a035c17705ea01aa48dc44f12330f9c1f14917889e0f8a28ec3eb08491436286851c8b83173c2e0418d81d206322cec3ef01f910b62ce83da885310b41ee84288aeb16dc2ba491587d6114c1f1458b88be086c0cf4501861a000c2c585b10a0123c610d80b88a1f173428745478a8e23c413d4913835203ca488c3c307ad2396118824904d5174e2e9825c8a4b239429245d38abe17542e9490f8b9e1492296c5c30a5924361058824921710442154909842e075c22f819e920f115c1f1490587ca0f8a481c45f07c5162612680dc8af315e42c4490180be23f42b548ff8a8223f62e1851a87630ec427248fb89ce128a2acc5d50ab116d620a83e28887110c12e85b50b6e15822e8c5c30ba123e61f783e291ef116c1f148f58a7e04122cfc59f07b523ce2a185278b62149a2b7c5970add142e285854691e3142c2b848eb84e223aa28cc5cf0a31154e2b785970a89140e2a9850311df140400148ed84e20ca4475c27d061a15a62b485cf0b0d15e62e1857889ef13dc001453b8a1614ea185c2710615233e00188cf01e5147e2e6851e815f008c06280ae821303a4084458d8b2e16322d1c3db0616168c474c5b10b1514fe1ed853f0b9e167a473c58d0b2e1552084c157021123962e7855091c7046c08348e181d2072446bc3db11ae064246fc0c500f913ee4608550831b06342a884fb0a7e041a46ec5a307b514ce2e6853291b7236446b83da91b306940c748d78b4623562d8855289fb170c27e44ff89fe0a7a469c4fd000513fe27f85788aef231c2bb48d182122326464853e8a0f0f6c2d285058a0e141400148cf8a66173427b48cd84fa232e2b488c989f613e627c8002918f173c2b444ff89fe16862d083da918b0f841a4c3490629230e2e185a09183173c29f48bf81d2042245ec0eb0319) (ReplayFast.packedGroup 6 0xba620482e88a5f151408340b18a5e02c2562c1c702112b0e10588508cfb128412a867c95830a1404d811f003d2afe18c830a853f00ac1648a9f053d2af60fd84b295770b242bb8582852f0cac13683db0ade1634548830d052e141a23cc26d059211e255cc3e507d621aa465c26d11962a3a556c0d51559248e4918a4e956f008c3dc49578586255a55aca9b023614f42998a529567139c26a4a6d94da128a51dc02301ce06a451d4621951e15a4310454f8a3e153a28cc3190c4113ee1f5883e86470c8c27d8a9a80b7146402d4ab18aaa063a480c90111ad1efe1f287be930b26145294aaf827203da556c331011d2aae1c882ac9553068c0e38aa782322a964c280f09547009c283498b84da262a550c11b01e1258e19489629537046c54d4a6d89be10da4b1c9630aa229b42aa4a9f84da28a254ec11512dd2a6e0e38106953306840784a978ae2163c5354a1983520c6450c4a7994ba29e22dcc5b91341286603d8a191341148e291807a952b077c2504a93850a04944f84a91865609f2547c32b04f529b64638a6c951b010402283ab01990afe15f83d6875b01041d680469517080425940a183fe0282544ca670e552a1e1168a5a857308dc11a82b904ce08dc11a807300812a161ad83249507077c08949d58ae209ea15cc0470602010215ac2b5057127364e6804493531cac20587308d8f0ab451289d48d5f0f2c1e6832487a70f4c1ea83248d5b026c03d469f8d8e1ab4041869e8d430eec06f46918d221abc04086a08d23021c042869087370c441cd83148e7f03c452981a90e7d0e6e1cd832482a303c44d48536829305440a4826a95030ef41764a7f80161bf253ec1df033529ee1038a5894f314e40784a7787360e8c1554a758232041a539c53b134129c6015800294df06944b148eb930224a4161837111d529b62c68a6b84fa24ce16189330559275e1c589c713ae0ab2534c365062126b6487808c864706944d6432186460f4419045618ac211b2533c40d0e6d15862b0853694cb0dcc20685a285730ae41eb4a6386c20a02530c2db130126ae07589aa8a0303ac28045bb805216ea46dc0e711b5297e0758a28943f0fbc50f4a5d81ce1412524c26d144d249e20a8906869b002c1a6413784da249a09ac13704d204d250bc415142d286e22c8a1a9387103c4e149c5881e27124fbc3e913ed0de60158378938f10644e348fb88ae23ea4e9c45713a517b61f685ec8477093c524403f847600fa515c365145511be1f6846e9413096c5044a5b88c2067a52cc461033923e62e9832911f1295e1b8832706292956222840094a7068c0784a518632168a527c33104f5293622d81e10335292e1cf84dc9493131c523c3b909e5291608581669487115c10f4a4188ba0f8a51fc40f133d28f627d81069477237c28f84f69473054c032443d881e111421e4a3788b20d1c18a4a35881e2412519c4e1092924a620982bb05550f261f384ab08010bd622d819f09360bd219ac3c90b220cd2286c50d04b906660ef845b0336116c0ef841509ce066424f88fb04020d7c1f18475125212ca518c45b033d06661088a0b04720662517c329128128b61d080cc841f083c0ce40ad8a5a02b2052c1ff06ce029201fc03f140128ae1008477096501d60c080749453009c0014a2781d2000a512c2ab05ee0ab2511c41108a21364269429f8afa0a7a510c925071a0f8418a4a1f849203fc4f4859c93af0bdc22e89c108ba252c4eb8312943b105c1564a1b842e076c0cf4a198a4214da2d1c2710b45285e273843a942b0fac509c45507c5284619581c70b6d283e22c83e2941b11540cd45038a060642505c45f04221332237c14f01fd0d56200840306d2080423784af08b606ea1a8c355079a0d42504c3c701c902562308095033e162412680e3068a282204ac46104a602540718a0987760c520a5c3a10729051e0a6814704d505160a2814b04d5281e12a83bf093613d22a3c2390a8d281620c890693b3105c17182a88ccf03ac412463b8a1e0072310c32b06110bee17d83b705d9186615d814f008917b60a780fa8bd70cc44ec45e584b60f1c07145e3850a129c33345db80d2176c2f580170bc5177e2f286210c32177a2f2c63b0bca015c2f6463b809a186431d4a0382560fa410080fc8c330144027861894030eac06849ff81fe07f407d49bb937611aa4fec35b06a527ee253865293f303ec11a80fc93ef04ac07d49f5893e128c4f9c35f096519f61e184f28ca7194c33a848d0cf927c604d801e93df129c2d583fa8af30dcc2bc420386d6080a4f6c38b1295276613e89d9011915e614f8579061927ae1ce82c0816b08c405a80cc93d307e44f3409584a602541e080e493cf05fc117826a8a47148c2c749e5813601a42ed49e3865623aa4f0c461062105de1368176875310942138239075213722d5c56f0b55277e17f844c93bb0f0406f49db811e09f44ecc52b0ae1275e1ad89d5877a0f5a4e9c4e70939274622f819c86f310341bc829e89ff09bc27f49cf88be066a4c1c0e9038e260a4e6c23b0199272e1af84b093930d2c22c8310840b0db410280a48b5b047c1fd85ad020d271e1c582aa938b11144e182590875270e222843e869b0f4c1e883cb000e003c1a9834d08b2270402183a1074e0c4a4e0c39d07460c4a021c047008606040394221888a)) (q (ReplayFast.packedGroup 6 0x296a07ac36903dd004e41c817f0cce03d409385db02f22a0c0c0826304d205141818b33000e10e448f80128bc70ee44d9401380260ef22edc0f5024e033a1a6c7890dde27943994013869a004c253872f0bb61baa258c6750ca2122433c43bd8e6a176c378434d8dde176c39940138c1e17cc009863085230d4c1cd40f581ea199c58d8a5904d20924135822f021e03da07ac2690cce11840d7826b03ae242452d8215049a092c14883d107aa0f341a6835b16260e5c07a800700e6177c393434d85220f341ea83d104d2199c0d7826b03ae296c125824d042a093c48481b306060d3423089b3072e0ef407ac2a3022603d41f143bd800e01cc2ef872f0e6a27ec39942918cce06cc230839b0cce09a40d7826b03ae296c126800b0496003c0d98303069a0d4c1e783bd000e0a4403985df0e5e1cd439985e30e510d36134866708c2077c52a849f14b606bc127826a860711841a68a55145606cc4f989e082ff20e4134866708c205fc1a681df14aa0c0c52d822d04d604ec1ecc24b02250d3625889cb14d10c0e13382630cce039c1ec81df14aa296c5158007001e2c4c4f0870f0fba0dc4193835f15762a2c3ef8475140a0e3410e417f81ce1f8441c82690cce11841ec830303be295424f84a114b6137c193834b06760d1c116824f0fba09ac003870f14120a1413d85670ad6143c2a6817f0226054c0b087e3059a10da0bfc0e7000e1c3c08a817b02fe061400e85df00d21b6c1a6804505ee2442181c0e710721f9c3f08b330016003c3b487dd0bf20cc408a80e7001e1f743f0828500161da404d83030c020d7430449f18fd203542c587b4923f003c146460d8662199c07382cd04fa276c2b680d50b8a1ed451985990fd113d627a891f077e26ca2fcc331050a09ec2b3850f13e109a6599866708c2074458d82690016199c0d580e703fa08043b48b370607039c3f0800f0fba026c142860f0bf218041f982910606183259bc0e70cce06ac3b487e1035a1f940fe820103a2026c073860f0bf20fdc25386010fce0d7425042698cce074458d81fd040209a41308113000e266c0b54b338cce2ccc0e881ff16350d861b0836706212cd625386749667002c04e4b31849e067a597c45b093e2c84596c35f15152cae0cf824b12ce033a58ac0fd07be066a53ec45b14f911fe1ad83a507ad06e60dd81b908a60fbc23f49d184222742067c3ed01f500ee01d80ce937f0c1458a452f937e14ba06bc24501ad2ca608f828502ed2c9e13885048d3f103c22383a88d231a4434f4b2582c204b40894b2388c20c545428b1388c20c4a4e4ca771625195e1ce82a1072d074e0d581d31635194e1f684248c7f27241a581e1149a029605280968c4f194c243848b0cad17c6313863f009a17c2590c45b03be128a40fc8190632207a58fc0b9163b094c0cf4b19844a2c6258dc46103351136182844c8757116c22f84ee819b0e9c06640cf8756033a58cc1f30abd2c5e13380cc962b061c0384a1f8c1219440408626887311540d9819b143e06721e4c4ab089e001c088810d093e0f2421c825902fa05aa527c8bd0aa2231c527441b883627da1ffc3e507fd2c4e1ad86c684f30a1413c4b11907a055c4024b0f86ee02c2464c0e900422322509c157105d0f9e1f38a12961b0fa41f1431f87d60c7a585c2dd15552c2603180c095a709bc5694abb80522aea564c26f15912c1e136850494e309bc538435587be0d52531c0090571275e20c89d68b3703a42cd4a5588b229f24cdc3e514a90dae1b58a62923b0a2448e418d81fe063407d48d188a210444cd44cb89b2132a075c0eb11a1120e0e38482829703ac0a54b05800e1ca2581c419127d236607588d893c70dc450e490b801e212a280c4d912150ffe22283fe863f1064228831e8987026404b4299855a130c21d429586560a5414c829b13c50a5607588cd052a1402563c419158d2aae20c8aaa91bf068446f45598ab20832219c4330929250e0e38942932f06840c58996960303f407f812902892bfe209884495fb00943734afb86520c2257cc75d08161d5a57bc417122d2bd6209891a95e72144206884495e32144204884a95df15144c648b9881a22e2445c40b081a222a576c0250dad2bae0c2807295d30efc276438188260e02573c40d0f192b962228402863f136418f448388de17b40c6c1a1022a0632240c25b09e90c7e241848114ee0c7a56ec4d915ba288a520c1c902112326464810890cf026c046453d8a3e14f23a9c02b004e1d4a3d7c853081a219a1cfc39f08451e9e42e840910ad140e075850287030b4c16c83d7056e0e04155467d88121e32337c66f081a10243d3466f8f52102c3d7431f86ca0c7a32ec3bf09e5185e20a8a40811f009c06a808f11dd052e1bb820b0163009c06a80b111dd02ae33e849c8153189432e80ab015219bc0a58616811f149c0474ae388320ab2570c0290e3d1a0604d80690d012b7e255849c8b6b117c2da49038832240a4cbc9b7020d14fe075853f132d2b76265824f09e92b6e014872c932f071c4d58997020d2b6610089ca954703a455148d1838e2342235c1a908d52b36073811b159923660e388d895af055c02f4503838e140a56ac1a713550afe15e82be95a7102c28d4ad1824a294a567c34711f52b36464898c95970e444944ac988160f6a563c3910555) (ReplayFast.packedGroup 6 0x175a00fc515003d093605d824d017d1f9621f86a7087514be0e4852e8f6b103443c46bb858e263c23c43dd87be0e3418a83df07ba0e344e483128d5309c4011835084b726cc4e48b1281c3096c070416b84be099c0b542eb876e0baa353c25909e109de13682768d3700ac01186e88d2b04641ddc1c91309038e1dd80e2849b093407240e1878e0382043c3a305fa0f5a040c6a701021a6c04386948103020404186ba8d4f1aa434780850d4d1bc6116824b04d51bae22d89948db711144bf408d839e0cc404646a387ca2b9217cc36905f20f5a343c41b0e6919e61b880be8ceb2094421820b0f7119ce18c88388ce3068c0d488868aff15fc12e409d83fe0272056c0c5015902de31f834b0c6202dc4d9466d87760f044d946678812269a328c457082a2aca327c3730779193601482c90af1154e2a9827c8c6307845184075807a01d2317c40b0779184e13686128c4f1044483462581d215544b44621868e25aa309c003152d18462ef8a908c1f105c1f1460d882e23da305c09b06a2148403c460987da240a303c32b025914061f58500815b035405683548af310342bc4603865614b2300c3eb132917f629d834c8bf323040bf45f7858628e22fac533134117ce01180e88be3009c51345eb81d21512019c6a300661a1a296c2710a59177e463817e8a5b16b418640af815e14b41aa45db81d2230a28dc45d043d09de28d82768b4709b42d145bb823229e22d5c5ab0b5d16b6001858e8993132449f45ab81d215522d1c00313a9168622b84f68b3f0cc4096456b8256044a297c4a70b59146e00185708a0f117427b4505881e262227fc371077913e622f84f788222622000c0010a5d12de0008b2684f3000413c44b180022992256c00115a5023e000808e88f30004564429f80020a7a14bc001052d119e0008a28889700044674449800211e2216c0011315106e0008a9e88070004465440180022c1a1fdc00114e10fce0008a5087b7000428343d9800216ea1e4c0010b450ef600084fe85d3000417443938002238a1b6c00109f10d7e00084f686ab00044694351800223ba1a6c0010a350c0e00088dc85db000421641dd800216820c1c00107b505fe000859e80070004001412d80022332088c2cd04f902c600080b0821f000458740e980021412073c24f043902a622a8958800303a44028667000210e407387da8003000407380a90fca0c640058769021e003c04d87dd065619b43048367013d043e0058001060e044419380e70152002c3b480010fca0c6418481dd0b0a147c35681a101a2199a054c17f0002199c0ee81790152043c12b800b0cce07740bc809d0c0e060c33381dd02f2027430386730c9e0004183812d0cce06bc0ee817904d6049c31786730c9e116c24f8007150628244b3817d0c4a27dc338808107e61e120c1c67303ba199c0c1845b1662127a0c1c1dd0c9e0004183812d8306122c096418381361e2a087c66703ba05e40548001060e2c54095818307be116c0cb82ed0016003c07f809d06a2043c4f342ed8002095e18c883e8307199c0ee819a82f304a40d58b148153077433380a9162a02a40ee8667025612b4068c45b033502a60ee8667035e02a40958127095a2cbc135845b166102a633381af02fe07740008307060612b449a84af07d227dc1e883d5079a0da41b6811312ce003c201800b000e060c125816304ae242420d828f02f20bb42f682a901a20d341de8393017e0c641aa80a90ec90c0e33381dd08b62cac541417f80020c1c190410f80020c0c087825b06aa1e243bf817f0f090d56000832d143d0c0e000878b109e21b4142862083df003c3bf41dd8cce07743be866703be00040f7832d065609ee007884e83df199c0ef81dd03a207bc00042698b0e243c43341ef860e027404d81110c11075e2e3852910cd060e09581130496067a0bfc329166905e609589f708420d52096c66d0223003c1a8410f8c4e12c207ac28507f616ac13d400181d20004402407788c2093458e4013842a2c7a000c6671072039c599826900260004095812d00161da403b826b03ae296c10a824d000e1ed438780d5013617da03bc0e7000204ac00787dd025a002c3b482691666199c0c087e7066203d40878a591636239404d86090bea17f41ad80770c0d043e33380e7047206c43f2809b0c1218441af835b0c1e119c30340f581ce0004095800f0fba002c3b4866703021f9c1988b3308c2026c3048353076a0efc305861301ea08b4087819e81eb199c0738a5913a208cc3f484b70c21000600780f501ce199c0bf8269000209ac0c087e700161da43ee81790fc60444003870f059a060c08981c30c19060e3338461045a067c0e1809b0bd506060ef8a8714a905e6333815f88c228d2088c66702fe2674000c0f50cce2ccc07380010302054c0bc816102be05f43f1870f02222c6c4bc800b0fba1da416681830fce0f240f783e50752100c209828302da240432680810c0507be3338461043d060e166866701ce000409b856b11fa153402f85a713e10446088818181ea199c073800b1506044c3b487e7000e003c0e1870f0fba0cc41f281810892112c0c387e3059a276c06985df150217c20c0c3310806100414184a5124503d6333817f04d20fa421c80fb13f203f4135896703062a0c089840301ea10020bfc1d707b2))) (q (q (ReplayFast.packedGroup 6 0xaa2159c413056e0acc1ce86c686ff0b4c1a7436b837e18d218ec26f106d04a6094829885b709c441c429984da20d20bec4530c0104a6138833910710216006800181021df453082db143a0dc40078271001204a4393880510761b9408f8069004200042d6852d010a05f2140c4c1063a049440d426984d20c320dcc207033e19d2056c19f045a066a040c08110720dfc05682db082e06e41e7828106a60a64154428185b6105c17e82a883730034140836b03720d3c144879c86d70b6c20b830f054a0d0419c8164869f0e0c2ef428185b6105c1408339143a0e7415441b9850600341c1837b07820f5c3d18339001e278418887770f1e114c29787a08103020441c4165856e0d3a040c37f082e0b6c492812900fe02b4004800f143a0aa41c1837b0d420acc1e083d706720dac14089e106220da40f583df08a606e4220843b088e108420f816513c2097c1308080837301fc4f081eb0d4e13c421f825f04c2098c210841f010306e409c80ff0d22020426584c086ff0b6c20b8977143a0aa453b8383069f0acc1eb429985fe1f92065c90d0f7102b616d841700122aac00689d715c60aa41b8837f05321e6c4c088cb01961bd43e5874700d203142ee80ac8533143416d8aab13ae0034571837f070e105c154834f07ae0dac1b88299001226041d088cb0be21c343a686d30d521a064748abe8be317c43e686810db117c613880ad0dc9143616d8aab15c60dc4138800d0a1a0e842c78abf0f411436006800f0ece24ec2f88776892b073c49b895f09290d3e1ea82ff05fa285c1a78280863b0464260429985b625dc20b89d714ee0e8418e41b7905a26bc401412985b60f944e186db088a04a40db86a7053214320dbc2db0db604a41f28417143a0aa44ca891d092e0ffa094c2db0772287201bc127025209aa01ac12702520fbc58081b704d500c60188683006a1a92018c031006e1a32491c3290b05248653b836307ad247e1ef808f14ae02c2488c0270a2d240629d850b07be046c17788ff933203c2477c1a103862c6a472c40d0699238e4b686530a8923762b3892d122503d609280f48ca709bc32944cf88be067c26984cf082a281a226c32906321132469c329152d233e0ab8ac511fe2642466c0f11332041a01ec03d124107e60fc81fd1635232e180806e8443103c1f2822091870aec4ec48bd8586278a443c2cd026d1fd651282ab056e0f5a170c2e107ad1f4e16f83d68de3009c52e46bd881a0f6a34bc11b0d2e294a1bac37507e517f62fe8a528b7316e455f469794ba14e223cc26f01d211e2342c1c314d919760e4811b147a24c232bc1c9154d194e01480e88c9f047c4c6461196221c9a2efc37b07ad170e46883b08b2312ac24084a104aa291a2bbc1a50acd0e862288600816b0e8405a4567824a03c223ac475165902960528b1a84a3102c128439784da0e5a2b2c4590941157e0ef8b2e821f09c4087414b84e2052a284c4110a1115661b18324859f0ebc16741c586320712286c41907c512062278ade876f0edc32b408786c6021a1e3c3c709010a6620b82988a13114456e43bf89420efc24f401f850a047c00f8912814b00144f08095014911361388590860b139c4fa410d860a04320c3c187089911ee2ac855e87f3134c1dc84cc83cf064c4aa824903cd0ed6125896685830f441ea82c0873b0e741da83d6872f0b3420485df04f90d4e1a3828085eb0784318834b0476078a128c2c70aee24f20f1c4610945039e27380e683ab0ed41a983d1072d06c60f181d504d506b60d681b104d508a61c789750b32086c2c5847b12ca133c12a841505ea13d20ffc2d905a60f5c1b283c0839b116418a41c593721592051c1ff014505ee142898f03c9058608380f1038605820bac17b04a2291207cc38d134a0a9c1f082d905a60c4c18a824d06b60e9c1eb40ef81f2169a035c11f050a0cac547892b0ace07340e2850f0a66142400e80ef01e20fe40ba806b0452143213cc26d04f1147626c851c8a2f09b41ed44f388b22652277c7a106321e6a265c1250ce1090e246824280e30aec03842cf84ea0bc416744c5801e00340f5421384261332260c7f5023e1f4a234c1a505da145c23440158d7a1a5c00a8684876319cc41f424384860ec21e6c11b15490eae228841109950966138861083cb09b40c141d18942127c127865c815f008c057419786e20f220bec5110031059e20682c90c9d05860d08a0c828f072c527412f83ca23ea086c301084d03de20780f68217074c0a240f787da260415d814f0c320b8c1478426819f09ac0a2812f01f502a605480cf04b205e40b0826b045e1bc408680f68153074412c83ab02f2042c279865d09de0f340ef8a9513ee02a4259410b83a20964067816702fa1314260865281f3170c13e40cf84b205e407c83ab03a206740d7826b02f6033a07cc25902f2058413581af033a09640bc816104d606bc1ef80f90216065a07cc17902c209ac0d7814701f102b601080ac83a309640bc814682cf0844135816702f307440bc405b804201a402d836c8d5b10240c1439b88b20d1c1cd45d786d212ba2d6c27106d903f612480ff13d203f22c8c5ad0611153e1ba830b005609c42d643c5917a153c35643c188b20c4c188837b06760f5a118c3c1078a28820cac0c1017608c45004193832606544aa45158b22) (ReplayFast.packedGroup 6 0x70c13f4455822a0f82225c0e9156110ee20380e283a3116c0e8819e82cf00a40b3443581d21512218c3470b2228da01dc03b11c9109e01d891e884300ec37843fd80761a5a1f0c03b14f10f6e01d85fc87af00ec49743d1807617e21e7c03b08d102be01d80ae878300ec30543b580761ab202dc03b00b50ebe01d8624875700ec33343a58076176a1cec03b0b550e6601d85f2816300ec05840eb807603aa14ac03b05290db601d88d886d700ec4c34367807623221b1c03b0a050d7e01d853e86bb00ec566408f8076023a1abc03b15450d5601d8ad486a700ec23343518076112a1a7c03b14750d3601d8a5e866f00ec4c142e980760ba219ac03b06d90cce01d835e863b00ec1aa431b80760d42181c03b06990c0601d830285db00ec17641dd807607720c1c03b030505fe01d817e800700ec00142f7807614c217ac03b11c103761a580dc85e7118417042f1807616ea170c03b069a14ec08c88ff050d0b7622a860085b7009420042d182a60b42074c03b01d10b5e01d88da859f02b416742d382a60454168c43d1336137c2528490859f087413081c08547068453d421f88be087a150c1cf03c50a6608d81e2851f069432b42878232078a13fc1a1154d075e0eb8a3284e30cac0e385b084df00ec08c834d03c614ec0e1856703420342136c32b003d094e194828513de244a123c32d039e219c479896c847700ec0e485db01d206842a28a9d0b39078e01d88f482c300ec08c817f05da2304299816082a326cc4f08a5b03c60ee411d84e712f503764d989e105ea078431f88fb01b9051e0d281cb066213440a381510aa2005c4d64243807626aa11ec56b076a27da00fc09b003d023604d808c846700ec2f581088457101c4c442238d5e25ea07ecb1b01fa29620fdc3ff0db6129424741f580761af2040c4e713a60d9404041eb807613f20f4c1c70f1506462a98106831f25140f2416f84161c2a0b5c459062627240e6412987fa11d207cc3ab07861422071c03b07b503863bf80090df900ee137803b106d027e1b0809e81bb19b44bd4081893a2af4251403d801a027a01dc271107200ec14c8009138e03841388299010200f41d280dd02d61374209847081bb03842a3803b0532015c0948a59163608cc124821c807b00ec14c805701c604a401e80e3053209c4040803b00ae038432380f905a60b6413f86410c720e644d9809506f60a8c1a7861b015624841ab836506ce0ecc27686370c8a17ec06e8648825300f433a836a81f300ec4be40e3853209c4040897881c3104c01d82a90076038414c8057138e0b4c1a7833913c219d401d89c701c209c414c808105a60d3c02b80090672278401e81bf12f218d2070c03b08420aaa06fc2d50fa50376243808305e60cd2043c20b031d01d616b82e080e3109c211823d1495015e1c689a5054e231407c403d863a00f414c839d001e1842028c36306ba2782027c41705520aac16a834e809b1164189403b84de20dc01d803d80120a6201dc27104da013c06e804f00e204a40f582db144202544d9838313c2021c230827104da014433486230cca0ecc122804d06b217bc180803d069e18cc1b0836502de1814335808303ea0ccc2ca8563044608ac01d861480a3013c038812903d60b6c510809513660e0c4f0808700a2015c18086290c3e0d3c1b2862d00ea18ac4c089be80eb0bc41ac826f04da10c41f882cf05ba0a1a027c071025207ac16d8a21012a26cc1c189e1010e118415089ed04e209b431e86410c3618dc1d9835905e201d402785e706020d3c1b083650bf6191404183330b2615d414383f1051e190a03ac27104da1d143a8808106a61d2c276874f09c21922038c2a103d604a416d89ed144201d40388675037e037a028c05700a2178206fc27104da187431a865b00ae03763a2800f0a1901c603a82a103d604a416d89ed144201c40df867500fe179413686630c6a196c06e84350c96094c071800d062a22541f0844081bb09c413686630c6a196c32f8435091a0ebc1218515066d01c603a812903d60b6c51082a113da037c06e858901c20f3c13186750c6a196c02880710bd101d615081eb02520b6c4f68a21009201d4032800501c101d60f5812905b627b4510826d0602001400480070f92226443e879700ea205c10581c703221544460810712a2045408c88930fe60fa407d40e184de09b407081bf0cea18d4331865b0cbe091c21a83af05a215742ec84e504861214243864b0cc2094c0fd81e8854309c414c808105410b762b985808543003c004816883ff10ec41341eb85320a8416e800d025226cc26084b505b209c404082f707a202ac27681eb0f3e1e3c3d1800f09c213143bb81c90cb102ae22c81ff015507ae4d9800f061e0d941b381eb063621fa17bc2a105ba0b6417b812907ae0e8c187431b862e0c6c00788a9103a069c0e383c483d712d427681eb0916208444081c70781122e27084cb0cf6122c32c450d8102184216ec00f05ba09c404082f7057609c437a8747114220640ab806f00d205a42f344cb8cfe19dc2468654898304a416d89ed108510fe229891888772b0c3dd442187c20c4a07cc2dd01f1107e10089348783026c2ff439d84da021441a438782360eea1c0c47f09a504a60948299063a0b6c1a0837f82ca104c3fa837f05510ace15984130702)) (q (ReplayFast.packedGroup 6 0x2ad4070439b803e095c01e800500122aa43d2406b803e095c00085c500fe15ca00fc4e504ae00f4000801f009220b4414811b0012209c1cd802500d50e6e195807f01d216b40968545058e153c260401f803e134401585ba803f139412b803d0092000442a839b003e1ee4011806b0b010e861d0802b0945176612b803d00122122272c5c509ca0c7a2e4c0050f0913962e484e50945172612b85750f09128e3dc85990946162a18fc31f0079171601e80010b29170e55087848b77007c3dc44e5805613922d8c40b107911d6205847483d3046432b81e915490a5e14a82968b5700143c1459d804a1b522c4c94904d5095e01e8257023226140e3833e84af095c00f88248a9f041441742578a3620e43dc85890a9e234412b4595800a1e022c9c32906561e8a2c4c001106d160600488448aef002401e4575800a00f22b9c855156a1e021a7c0210dd100f63938001007a20dc014834f07fa20ea1a7c001007a20dc01481a30a8e0d3a2b5c36d09ff00343be403d807a20921e6c40b059613fa01ec56b007a1ee42c581c30b3206841e6883a8acf13642b3456b843e2092267c96b071e08a42cc858b0436133c0fb856789b6070225bc2c70c5d00f6000803d096e1cac01585670ad503d625380f48ad703a429c874915a21ce22b3c72b0abb00ac268c11901d21342296c7490e021d3419187388a1b26a40714427834a1c121eac02b07410d8621a896c86bb15bc489403d807a009c286403d804e0cd446083d5096e00f4164811904f20bc408381a10386273c296403d804e0cd44608101096e04d41ae8119007a0d8421389510386209c567800d004e0cd44608119098320c44b6877a884f03a429c89a11572185a1b0c027074221242da800d05e206844e78a590386081c2138784807b009c260882f004e130408c845d014e02541d088af001a1eac06a809b0d1e0d8401e43d5896e000401383d50a1b03a429c811914a50f56013839b8a1a20a2175c347146e0e6c18883d505d625da2a9c2cb119d145655c83e28a1b0e8442a44b78a360d72177c11b0a72151417741ad882206b21aec4b706ba1cb21d0c0e90a290d7600084b70ea614342a9882b10be046c1ae83e110c206941d088628aa7000425b850d0ea60004429885f0ca614562a285148a1b10443a983e5043e24fc483850c896f12dc3934531801a1e0225bc0010a6212dc2e1854e8a2b046c28a44b7804e12dc29c855310aa20a4550835d034a215c1d088588aa7009c27288548a6310441f28907043e009c25b8545104a04644b788408a1b03a42aa850c8a57003437f44678816119a284c5c503f500064eb800089bf055c07543c380d20a1408f827f8c760cca000c83900022b2c28440918f7602143e0400180021f6a031c3911556086c584401f8b3209fc2c540018a122b1c0008aab0722018c0ca40018dca1424555801f0002024415ac0210e4d02460c48531058604b419484190569017e1c88aab0832024200fc5090002007c1c88aab0832017c0108725012302441e1405f95560b0c1c88419025a0cac26f83c30ef5000602f852b106a00043be883d0e4e1b94297c1c706cd14ae02f850907222aac20c88250787117c10d85190786135228cc58b043617240604509803e1ee202fc01f0a122aac56383910586040439386e5106a0084042831d0c2223f402f80d30329142600687c889bf1ee441280918722162c10d80910181131e3ee80850fc512860068768883707941dfc58d0ade0ca4535401f803e1f6a0d6c1ad088e14720c8c1cf0662064200fc4df0a12007c0c4827302020efc09a828d023220ec0d182850d6e23440de43bf88320ad4108c1a312c501ce0218b1700e507864838840803f142410881e1067e0cac00f883a867f00143be431f800a1dea0f0c5090832078418f82b5856a210218fc32b11a6073c2958866856b0f9448341e1863e142415a841910821df4412891b03c10ad620c88d30a76142c412845f02322332108c2110e4e009c297882484231064284841b04220ad448d8727107e0d4c2c78518856b0cac3438a968423142420c855312361df418f882503c3115c20c8a4d0c62078410881c104020efc24f84a1098e0cfc15a82aa8aa71064420841b91a6106c393409781a6025a2a3c1c9074914fe4688862863f1b9418f84df93ae20e218fc31f0a12008c26f853190760ff441244df8046106452488d3069f290c420431f93ae137c011831b0a42170c18f834f10c50c7e18f85c311bd137e01184de8a5f139441d452d91a219c228ac1070386273c0d082f089bf046426f450d9056219453788628957009c2554509906a00240428727004e20f426087268a07008c01386d089fb069417844e58236137e25b84d187c215140d081070386273a1aec02706b9132e0138232898b10d4083438b8716106412d44218842046457744c1823212ae21a898c85df0bbc0e18a99139d129614286ba890f102c24344a38342070c1e64487858e121a128c9e104a22c4a24ec2c904f10946193837104a1123e0e582f6891b251c0f2445588aa2a0a245c4ab0381121e096894f077911d6234893c88e700a4071444185860a0c0fd443188b210c220ac31108e6274a082c8c1118e139c20a8107020a070c0a988fb12ae1102238c5770a760c0a234c8c702fd119e0ab81ea84ff) (ReplayFast.packedGroup 6 0x20419184a30e6a17b40e7811503c508960fa80810646038a0fac03b02aa07ce2528081007607d422e83ed132a1c940f982930a1907d60408a670076129404080e30e4a07ce24184a28103020422e84f7007505c621c840e81030b44040803b02ab11842824081810211cc20683b481030b4401d808108b21412040c39b007614142528029007602040fa887a810300a41b681a107be194c2a289b712d900ee252803b003e1c3c040803b094a007c2504081894a00ec0aa84cf0f720354014831d11fa07cc040801f0fc5055601484a5010200ec00f845d02aa0d1c310800d0f7205c43b5876f069a102c1658157046616cc34241718c421ee4014801f01aa0c7447e81f302e21fb20f9c02905962b5a0b8c6210f72007c2a987e282ab1294040803b003e00a422e815502e21dc43fd83cd069105c600f87d9005207240b84155894a020401d801f005205540e7817184661f8a0aac7ef09be1fea040c03b094a020400f870e810300ec00684a5003e05543b48081003e194c2a287e712a61f82040c61708ba0d1c20a808082ab146c01dc7270fb6055401d81f3094a0984137883a8077089438784a5044a00ec19182f302a900ee0aa82dd001a0894252817105321c6c38e86f90e2e00ec0e7850b12a10a6611284a502e20a643af87630eb2103408d8a7306050a6611284a502e2003438087510e92073c206829885a30b4c2394225844a0b44239840b081a22ea168c4a503e608940aa82d305d2118416881c3039e066c0d0800d060614ec2e142e98fc60ba43f442d38816103443a42d182fe078c460811b021221a2112c22505a20b4c172c40d10f50b4e252815503e60b4423089950606240443642d1894a13fc21e8261881a210a0f9c15508c211cc203890482e3057c0aac15502e21ce40be81f282e305c41698323094a09840aa8431001a0bac130817102aa0b4c21884a505ca0b42191c29307850bae17586f884c3098439282d303e609860b8815505a61c3c252826105cb046c172853b14a50986252800d08a6119413083230e0e07241434323894a071c14342d382fa05520b8c155094a0b4c229800d0c0205c4014811b066e119c3c342d382aa114c232847304c3101c28a417188e6102c20687fc82ab1294130815502e21cf43a18711081a046c181853b0e7d07ce445847282e30e6c0aac15504c212940f98171094a003416882e505a61c6437c840b05d7071c26042e5895a0c0c206875c85a7046c29d850b01e22a6c21342d1801a1294381875b038e1034260417182e2101c239417188b200340b883e283e705540068261094a13cc0b8852d0e2505c6329817103e6060a0b8c6530a8a00a40b88a9b051307d43c6417189fa2ae20aac261094a0554006817111160c0c28584730e821cf4388894d0dfd05c60b882d1052619bc239415584c212940aa82890e821cf43a18711023600ec285896d0a550a261308155094a0034014828903ea1fc2144c289023611cc206879511c62232144c02903ea22220aac261001a0552112c47303e710343f44155894a05540b8c2d3051210343ad876106461c720aac029085e0554071840d0f661dcc3d6865d0f61055601481c706da0d8c32982250a8a171c071833701d610340f9817102aa0b943fc88010ffe129c2498491065e138a172ca9b034a22da130c26108b20a4c1f284f305d5098600684a504c20b94268829304c20b9433784a508e61c1c382828f0df10b9613084a505ca222c23987410e2210f60e7828685cb0984252829305a20b941e1c40d15f10b9614484a485a3071c014823306da1f8c0d288b901c5098613082d10ef50b4e38387050df21c240e481a5081a090a168c261094a1e8c0e482d1081a1dcc14787b085a30c0c0bf81e30a16170408a82d1117d0986252826105ca1d043a1840d007605fc28585c105a50b9613084a50052038c206888d0ca615142e382d3839e24dc169896c84c31294149826115120a260e383c284c3129401486530a8a071c19b88bf022a054c351899b087a270c14484af05ca098427844d18f221bfc3ca879305d30b2c0ab82e88983129418181e30a1604644a88716894b003c40244a3804a00a4368442380521c9a207c46105d50ff657080e287ab072c047406b80d62a121e1c2430e66069438743b5801a1e321d1c38701c50e86206886e873711cc1c3c40d1065020622c8081062108862068810829b111420783e90442108c0a684dc8157021405542578796095a1bec0210785020622b8080863f104c3fa40dd80562bb205bc0b701b90bbe208851c80c70e8c2ac405f80c6017a00fc0ed003d079e0fb81e684af0df458983a7049907a607483b480d70f2c064837d0499007e00f806b04ae00f408c8985000a071c3c2401f807a007c002806b04ae00042b9401f803e01ac1c381a303d200f41fe802b0f7225ac19380050f16188446e877e803f00f400f85ab03d32ad4035410581360062035c82500d607a408282ef0a262a4a082c105003e095c00088530742217a0f4c577104e000401e85d907421602035c31f00d6041400084cf007a1ee41ea8594820b000426787b904ae157442a406b803e15d43c1401f803e0e6c03584a3052e00f408d8005094a068c529878703d2041429a44a380d60e6c00f8257007a0a5c2e4439b8736007c01e8049000a)))) (q (q (q (ReplayFast.packedGroup 6 0x273402140878e4e0ebc1da80870f720d342be88d105320de44214299853221721d7c3b5010e1ee42168555004e20fc0d2893107c2070c08a88370226002c0a984490ef9052e0058786810f1ee40438027076a052c4eb883f0cea0e720a5c42d0a72052c41e8417087e2b4441d414b804e0b3413c883b16060a6442140878f720ed441c800b010e20fc1a685710efa0cac0a58913075e210a043c42d0aaa009c0d2839d010e081c013877d10860f0c195860310820ba41b8865110790f56153884087a30b34303405580aa022a1bcc2c906f10f36164820a84ff0494010827e84271044109427f80d209fa1e1c32d07a90ed6007883485970b2c02e43af960620ea06cc2c70b4d02e606c80b8875719f43c3436786ce20ba1d1c87b081221ca1d0c879081221c21cdc06d15190e4e2d88836870f237442a437f833a21a2109c4db04250dde476884086d70e1c4144367881220ca1abc2d30f4d0d2e04d89b106350d26194884084d30cac134434786560c0412c88e912650d0633e8182819b033458941cf839e0e4a19cc02d0fb90cbe01483d914ae0ef20b5c38d02d50176010805c8647009c17442f786620e5a077c33101dd0bce58989fd13650ba6166812c85b3104c4cf42cf88260f9447b40e586620392159c34b0399082e22c83bd14ae04b202ec06900ba0cd20f9c20b03e5066e0cd819e854f0b344b9426f88260f8a129c11f04a50936011831a83e70ddc05741e9830616341958259117a0c320ebc2cd04b1063e15382c3031d01d6209807502ca0aa20cec2850b4505be252801f02de22b4206811907b505be25281c9003e0984143411783960e4a084c8d1107d03fe07580e2805b002401640eb804a1b92072c1cf03ad02ae061807881470e8c414408393861a9c36d4057834607ca01fc3a110a900f63da8858807710bc20587a6805b003401e802d007609cc02b8090807b00b402b870b001e015c0168765021200fc055802d0076021404187c704de00f43db4057807e00ec1c682b3136500f601e87c4805b0034055803b010a015c39880ab00ae00ec0428787005a00fc0138461014600ec04280ab00ae003c01380e90a8a202c439895310d1015e3938027005a00fc230805701470fa4072405780ae009c08481e90f19015e00788050996073c255811f10d900fe006803b00ae021439880570e4a015c075803f01461bf401d819d0e6e05bc38f40eb81d6015c01f870a81d703ac02b872481d7015c075803b010a1cc2075c057014603ac105840901fe1c1c17a86fa81ff082c05382cf02de1c8a075c05702121cda051c0570202028a02bc0eb00ae003407f40eb801e015c084800d007602143ba878701d61e3207fc03f0ec9015e02b80ab868e116401d8109146e0c441bd8383015625dc1bf405780fe00fc02b87c50212003c02b8831004e00ec04280e90a8a203c1748ac51175015e01d80850212003c03f803f00ae1edc3e381170f81015e007807f007e042401d8085004e03a42a280571006284c49b405783960bac1798810807f00ec016838d00ae0f741598a21062a0b64229824d007e27fc07f823703750ace159803a8463008436b419d868e27b20abc0210dbd027e230809e8213141c01640e588760f8a051c00f0e3d00b601687da807b102401e408388c2025403b8231071a0d24072403d839e01fc080846102ae138408484950a820c9c2e889b313c20dc425f8207033a028c0b4869d01061aaa016c02d08c200ec01e841312090bce3e384cb10e90ace19c82b284df2ba42f184ec844b0e3412d403d801e00f401d80850c22210c402883d1076268c20483d0807700ec41b402d807600b4112808510510896112802d007602142984225805a021401d87df155200b401d8085001e2022016c02d105e00b4392802d0fb200b4007803d106609bc40940eb88120d5a016c00f005a00f413980eb098e1c3c3f487d1044a1282175c02704160eba075c0eb10790ba6013820b06c50b460d1808682df10240b7836a81d7003c01e80eb0e6e1024006871f02fe230437e81c714e909be204826e81d70b44204800f001a03ac137877681d70b4401680eb071a28dc0078841022e2012075c00f001a03ac3bb84210ecd03ae30887b9100a009c07542d1801e00b401e83b505a20e3451b887b102207241b389290de50b4640887c7038e132a167c409091d0a660d180270416112a016c00f007600b414c87f70fd61b7438a87d50042055c075800d0ed90a66007803d00760a6401d872b059e00ec007803d05a2215c01d8409001a09bc3bc42d1801a1ea2167c03b005a003c01e82cf0e421d5c3aa81c708120a1a167c03b10ae00ec16784090606038c2858021158a1b82167c823116a14bc37b402d80761f7c007803d007600b414cc815110a220c39d840902ae00ec1eb8814822f073c1d5402d805a045a137c15707ad045e01d8530805b00bc007803d007609bc39087570eaa071c204824305ee038c0f1820b041200b408b8b1884df00f4007803b10ba202442b8225838e0eaa111c40906a60c0a01ec03b13ae003c3ef803d1011066e167819a83eb26cc11189e083e7069c3eb417193ba1a844a540818392063201dc0811272020403f81f3007605c4015870b071e25ac1a0851882e30a4c04081f50a1900ee149803b03e607d40b88225094a) (ReplayFast.packedGroup 6 0x5cc230807f099e03cc01f8147024a1e0201fc173011e00fc025805300fe01cc23080f302e6123442d817f0306231c48781370802026c02a403f8096014c03f807308c203cc267817302860cc40be8a35007a03d401f407f8246022c0b9804b00e601fc3dc8095064e0cc44d9837110b6050c14f409587b220da03fc08b00a605cc025807308c2183c03f8327066227844d987c510f60c5c1b88353016210b42df820714b2068423e887708da12f40c1407f82e6012c039805301161184307807f0f8a05f43df80f50f8501fe013807e811701cc00581730efa022c047c3311081022e1ec80d880a7002c029878700a605cc039804b0116133c047866f012a0c9c4d983710f0200a425b408f871a26cc0058787064e04442b78340811701cc0b9805301161ee4047800b0cde244204ac4690221023e0a580270016121c3c0408b80a6002c3c38053009601cc005838b0eca088c3c6407f88c2023c0e18b1b14b602b40d0821d07c2092c089405380a6022c03f807302e620dc014883d009629540ef84cf03a208040c081a504a101fe039802d011605b4025805314aa06840ef807f02e602543dc8151004e035419380a105d2215c164869304ee005c1f0408b809601cc029807f0116275c1c681c4811729540ef89d703a2080452d8181043a098c1258a83091604ea029c84102e601cc198805305260b242c1856d0a4e022c19882d30919022e016816d066201fc02584cf121205c43dc84f501aa2ab435a86b10386122458d8a5b0d662b6420f847709922c4a029c13f025205cc198885710ba0b3444380ef0ada167c29380530136022a09fc12902e6012c03984cf0f72009c198813e825305cc025807308c2275c09481dd87ba09ba094c33102520bdc41e41298f9e0c8c45540e783be296c0cc818114aa1184079860f043a039c0b18b21093e04a454141d78572083a0e2c9b316260d6c12b8a5503be074423b8324834b11dc0e0417380e6056e016883482b3275c42240ab8b32031c11c88f11412282a043c00f108d01ce41c872700e60ed404380ab009603e40cc800b106e0b243be832b0af2210a055c073076a002c07c80ab0592181c3be40ab913a0f443cc4087876a01cc0058593010e0f6444f408781f216b44638923106d01ce41c8727009601cc1da8087082e02aa09ecb2504d502ae0ef80d10342002c242877d0656237404d80ab0ce6148c4a0408780960ed4005808702a620f40eb877c810f002c02f813d107a0f443be4073876a012c043841702b20f9c420841706520efc2e383b1061215a403941599082105c1df85bd05ba20ec1d8846b107d03c60a980e2810f0ed404380f102a720f42048842810f012c10f808682830d1c3be40878096017c1da8349010d04f601387b8810f04f40438140827b260449482c306e204f20a3cae70f01050e172885a82830ba41bf413f87b20ba442b404b80961f6a09ec377107103e60148836815702ac41f40878a0608c2025c04b104901ae195861280971c9c03583b5009603e4043412585920cba090c47514ae12da07cc8d102fa00a4164845307b20c9c18a837105a60ef2043c06b0096021c1da80f908a60484166812502fa215a090c17d0242114c0928856825f0a1444d412581e620f2090c45308120e5c18082ed03060c9c29085330ade0c4446b83170346294c00b807a81f3036442140f387ba183a06cc9d7106d029e1f5845107222aac307862701f1012e1da806b0096029c014826101c5029e232853f0052038c0148335118e248c14a83d9064e16c4420812f0ef9012e053804b106d01ce19489730882174a025c06b076a01cc07980d91072105c090891b1076060c2b785130095048620b841b108103661da80d900d503ce41c807305b203c60c1856f01e20f5443940f1854e20f206cc0e300e701cc41c802101b228fc01086e510820ca447540d9880e0fac48b80d9130224a4161837111da0e8a06cc6f308121bb2039c8390006101c4698073015720ec48d8840814f2344035404b824a0a1400e804b11ad01ce200853915a101ae039812100d6021c1da87330e560694053813f05da0b5c121851f0a6609040e180f301e204f40b9822703e2050406c847101c61cc439784a3164a002c1d686fd013602aa06cc1a504860bb429980f103e20b5c079822702e609040bf88c703ba153408082c70e6e158c12e84710b96152c23a88d702b20d6421b80d9095212e41e74141896a11ea09fc1a5081a1cdc4b583270a362374397412180e61cb40398a7f00e60ed403582970e5501ce1da806b010e029c080883700520b243298555107e069423985af12620d441f08479081a09040b98227041a156c2a4854b0286056c02e406b810e0ed4039806b0e6629fc0a38735082605aa035c83f071a048409f884108b20acc0e6806b062504fe0a3812380161df2090c1a502a60b0c1668a1d107901ce3938839076a09fc41f8073005e06941498843057624a41b881bd07620c8447389bd0d9207142dc82270412135c1588123024215fa039c413034a210c3728153004201cc034835105860b3416283e1073a20ec09e813f02820aa441e812304120f9422288cb08860ea4345427f810e20fc5658aab058606940a9c6e5004201741d283e102a6070c089c1150225021e043882480e70a1413f404380e6)) (q (ReplayFast.packedGroup 6 0x1b9441f883500b205a4393861101ce01a402e801b0d120b0c1b888cb054901660cb89b48033054c02c800500310166209814080331b9441e872701ce08cc00c82e880930fb403086190bda053c20980090091005e01c80f7009a00e4042883f106a0fb43068841089a094c01d80e710760b8c00b404d802220e2024c10d15d5011620989888073210c21c801110720ec42588836802f020c36d83cb01b60ee40ca814c802300b400888348027210441d8b290ef900460088439107d0046230801308ca00e4008846102aa005a01cc225071a101c4d98b23064e27040c74017907a20dc065812080271ee401688350022004c372803b107609340ce8521064e00e2009c0130022005c01d883d090e036201cc0c513c226cc18b837100fa0a8c057401787d216d2009c011005a040400981a1106a1ee423086e5007609341cc80c50a42151403c807d062e2c4c4f08371064e02bc2d181b9002e2572009c0fd07d2296458d824901c9004621c80670022118410d8975071e25ac20883d30d5e0e02008c067087211840808011000a075c02680cd00260e341f685ed08de053c08a895b0d3e0d5c30881ea802726cc5918093019202ea008c067005a040400880610bda045401c801315e61dfc150884e8027118421c8067020200b4008803900b20e14059806101e6004a01cc46f035e17b40fc814f005a01841f680490dd6022c056804504d60e140ba82bd00da2524173806480270404016801100720fa400981af01f900e60bf85110efa2b0441d401380ce118406680770026085452d81c30071019e033802d00c1019e04c85d50bda053c0fc8067016a09ac0c28a8c80cf00b408080110bda07e408a814f013217540448a8d042e019c52d81c3020e151428981050ef902d623081d9042e067a04cc099087207d405a8345067a11bc0a782bf035e031c02340998132040405b802d0baa074c50d80d4813302dc0e9802d0202026452d8a5903b6035a04cc09903a604040678263027217b204cc43907d203f40d780c7019a286c0fa833b06860262072c21d04ca033a06bc1af01ab022400840cf843a06bc07a404988c2076c02440cd87d203f40d580ce8133053c04c40c7945a033205ac059005a07540fa405996261abc02c403980a20fa40f1811501f600e4081832713c20d942024045808e0114063806d04d502b6230819f015a02d42c440b3805a0a42045c005087211845898b230d5e27041d380590216011a032c0b300c902260a2839b04d5013601682150022076452d4049842a067a01dcab70dc9000e1f688250076000c042800901ce10d4094403b8006022c41f80cb034e15aa001c8250116000c01d84190092039c0748555107e17340e481e0809320d441f81a713ae0ec40898838807700ec07380e90aaa20dc41f88350dca1c9c0d385cd07b20db400c877c807720fc06581a706da0cfa001c8250116000c01d883f106a210c37280e70042008c0d387b9000a1df40e38a1101120f1441c80e5062e0e3402688408077000c045808f0d36012400280d501d6071c2e680890aae00ec1814089838e173404d8551121e23044338089117e041c1d98245023a057406b40eb8b3a1e0206ac789109a1bbc06a8858819703ac41b400381e2022c07485550666147c001858f107e210c2e681a70392112c4208207019613cc1d8883900fa25c418540ff840a0ffc101899a8117044409e86e30276044407f8597027a03a42a2813f0832002449f808a827f044407f8597027a20bc3718829027e1c9450982ca827f00b441580050ef6073c2d08830827b044407f86e5027a039c0758023106e2c2c3dc413d8b2e03a42a28009025103fe08880ff104904ee01080090e4904a641e8727158a13fa07fc0ff02521514074800901cd04a6042883d00121c9c3278a4110762bd442040ff906e03cc07f40bd89aa0f1c05e411f838e09a2088c82511a20442089c00504e21df2088c6e5022220d441d80a1022620e4229811f004a04a208fc11f066e0cfa089c26d067d04460888453146a20d40a9818305b604a2088c835108620e40f987b902260094073883708262bd4420841b02a60b8c08841138006038c203815301e62bdc089412984de20da089c8d31081016e229805b0629044620982ad0712020a081c30302fe142c46388bf0bee09f207ac267045e2aba079c261106d035601282db06da03cc1b1406181aa2604030861881e715144cb40ef8d46175c4cd40e7856a1b9206ec14501f5035607b89810c320bec49440b188ae0c12050c83b0e4e0df43724099857e011a045c08b0e49025e1af877e805700ac3ef40958d3603743de408f89460d3c395408b8202284c0db407f8a8a15544a1405b889e164202cc02d05e50076003803e8037166c2c78abe80330c9c0e183330a1e0c7447e8069003209d400e801b0206026404b80588033070c01083330a1e01a402e805b0206034c261801880e70b7c22283e5082e266c351836905f205941cf831e80ab0b24014820a80a70d941ff404b83ca0cc41ae403f8fb61c9c0258073007e077c52d818114aa014c02a821500fe0c9c4f08565040204f4515407f82e6012c039846100a600fc52a81a101ce0f6451a838680ab012c0398053007e077c52d8a55034206640c0821d0f72058c0138454807f012c03980530016) (ReplayFast.packedGroup 6 0x6842378007011d00ee18d88e9004f0d5c1f684070a0a0b7447b8461007a050c0da87ae802b004c00680148027004c00e801908be08aa00cc0190047003c00b4019906e006400b8023003a20d42d0804907da00ec000877d104a210403483350662072c41c819d0082146c30b88a4804700643dc80170032054c003801d0a0a0004412877d0cea210c393810f05d6013441c4019802e006441b801d0092001c07340198032009c01180f2809f00043c04027803a005a011c01900460e4c4478407002e018409780010f32005c20188b104f2168c1618327066222cc22b84e7142e23ec10984470361008e1f680190c2e0e4a00cc017104a006441a8001080e00743be81530a0a01a441c816b08a60cd4463801d0a0a101c2318065124a0b0c13c8137114d006600089d71556007416185a10032008c3cd859f1145008e0008593025900664eb801d0b4200044488797022e225a00bc00d1009004e404800d80061f6c0068001002e007c1d5808102321e0c3c680130f120fac57b82dd0f160eec3bd4017801a20e404d811914322aa400f80670136046450c8247002e020404282dd109a21dc13682cf10d5005e554882480270c6402a400d803e03cc203804f104a0894016801f000200340098af10efe057c01140138232007c00080130efa054c00c8840801b013c4128119003e000c08082cf026a014c006840704b60e0c1128001013e00b4428886f0f1a009c142809b002e014434c4053881220f4203804f104a0894230801f000628fc0cd81c3154e06a441f404f8232007c0008407130a294c34a81c70a6e23543c6878b028e0b440b587648087234440f4001800201fa01cc61707da007200ac01d00d900060028001002a0aec0448085001601ca000c015056e00e4044800100ea101c48a8043055a037c19e830f00c6014a021c3b70115005601c80890002101c155801507ca111448a8070802b000403a80890072013c19e8407055202340058805000604d4042828d0fb60464155837b05aa010c037801508c202940e18aa7132a06a427d4015837e19d400a408d8072101c155837b01120aa416a8075010a03fc005804300e720140508834807301cc01f8805000200e404440278f8e009c39b408b880e0f9436d89c507720e5450784f0811300040a9408389b606ea000c00b0001020600f80f280eb01d403fc0f300e6007403ec05b100901de00e880480eb01cc03a801d0002054a03ac07500e6101c00e87db100a01dc0b581a30cae210203bc073003a201401c80018002201203ac07d00e601dc03a815280fb01cc03b8075080e0014412803f044a201401cc039108501d6000805f00e901de03987db00e601dc079801f0b52201203ccae1101101de1b587d9003e01d600e880280e7000c005880480db0884404406b81da007201ac3ef0b9e00d406e4069880e01aa000c003000100ce22e803307a60c4a019c45d0626252c357847e806300c401986c4804710bc424884f0122046c1b08023004e230c3944067880e0e8450a83668073021441a883900061f6c033883f076200e44208055022a046c41d83e50c1e01cc4cd84970db501560d485b9134212ec2b0403980061f6c02a80391075019e042883500061f6c2038a3f05ba2104108882480cb02141f6860f02561a8c4cd8a0306d2175c145849705aa1b6a02ec12b00b901865868457161a04ac228805d9336280c077405b803e016202ac31900a9016600187da80ab06a44dd8a2e80830cc446385c1086604da01cc32915f623e44c9858705060b0c2e081fa80330cc44b681770322150c14182c30a11005e03a837b063d003617888ef0989000e01c80190006003400b84830a6100660068040802328fc420400d8022005c13980190052000c00688250906038200cc017001a006400185ed11a2045402a83370511015600880a2802f005c41b4041802220a200bc01911a2005c0208af30306194c3944017802e0104579800500320fbc04b404180820154421840d00b2059c393405995b6038a02ac8430082005c41c8373023e0cfa020c0170006010400c826100aa0014211823b0e4e0f344204055803204c41f7877d038e063403f81450a5202344338841064e016c27584808083005c0208005084620ec24e8726808300641f7883b0efa2b04289807e8033006401cc0490005006641b800308de00442f681fd037608e40a783ed0032101c21280170b6203cc222818d0102070c05888408033000c01c801108de17b40fe81bb046e08b441c883f07e619e400c403987da00e42d8861701e500e6001846f034200e400b802d00821ccc426802905920f641de8547064e0dc40e68876808300e40208016809b1164420404186aa07240168841106a015439340398006005c241833e802f004441240038006004600b88d10021008e37380230f75004600b8609002e1044026803908de06bc0a785ed0202256c0c28a8d0bda0404237895b030a00441d880170bda045423781a1029e0102026c45f161900e601c804d012a0e4c071404d809a00e400883b1002e104422f858b0b32086c02c8193047e02f41b88393079101662d080168083162c02081c30186041c29e807c8073005c00dc45f0a09006641f83750f71005e21c8017009200e200bc0390022005c02683210762054c00c84130202))) (q (q (ReplayFast.packedGroup 5 0xc8402b82810d7100d622884d9006a0bbc26684e913bd00ce004801d0a0210441f6846f085627fc041403195fa0032004c5990b1607dc02f845f04361044019807b07d60fb41f281c1003a159c11b8235141601d41fc8371006200ec21482af057e002405c805b00f22024026880c801316642c581f70382097c019801d064207b4055849b093202741b78009051900ee20e8046806316642c581f700f60fb42b3841107d607045058235046e097c019801d06420f9410d86e50076107403f80b903da139c0c387db003e00c203fc05b137e00c6021803080771044019807b07da007403a83e50b32162c0fb83eb0382099c0998567046a0c8402f842913d60b0417e84b3003a1f6c00f80430076206a03dc4110b32162c0fb805f09f201d42b3807b00fe08d446881c080ff10ac21282ff13d501ee2c584110436117c2cc81f709f2159c2668255003a01ec0f681e70b32162c0fb8149000a06b415c81c080f7104447b404d809a2064340857a80eb10442cc858b03ee117c10d8a2309aa134c26d81c107da03042d0845f132a0f1a019c45f043608a41c7803309a501ce0168826808301041fd89d7101100fe004803e80e3081c05f80c10186034c1e0818b06950006000812480df00041a3406d800207a2034c001050d019e000816080cb0004170406380020f6a030c00107ad0156000825880a700040bd405180020b5a027c00106010136000829c8097000417a404180020c0a01fc71f0042003201dc03b0d861b041f886be807700ec36783f50d9900ee1fb86ca802f06bc0d9845b0076157c00b819e807b0004025403b82f2077c22d80d1047a067a01cc00102fd00de00082ec804f00041fe40238002060a00dc439007d00660e58524802f02a412780371505004e0008516801b038c000c013001a102c1498017000200b4579803910950056282801c8003000400b8013010d000600a8017002600040f74015802a0034149810901e5005600b8013001a0a4c00a800f15e5005600b8013001a102c4858017003a16840098015065a09ea00ac017003a003400c80150b0e0c3414d83348033101c00b801d00c2006c2d0882d10da072c2db40158b82006c2d080130046213c2d288268027005c00e801500260034000801b0a0e20e43be8295104900562d8800c80270984006c00d00ee0fb40098019120600043be8153080e006400983ed002e23dc00a8049010a001c16e80e7060e0c6c474802707620c22013c32b065a225a00ac1530032004c1f6860f08c220e2009c019002600541ab804f0076009c2c2851f008200f40aa87ae807b0c6421c803c8083026c006806d00f6) (ReplayFast.packedGroup 4 0x19d4028804b002220fa015c45308b220fc14788408003077441b8001003f0014393400d81da01da004c41108ba262400f800913ae00343dc401f803a007c00480410f710036015800c8053009401787db005200843088060805f000c014c0211009009600280128043002c009c0430042007401280070e4e012407c8012804b00940738007008500960098021805a0084373802900920092014c043001a00b4422800700521ca2012c04706710086010800d005a00940ac4021804200bc0168031108900860168043008a00845824045805a1df40748555008a0e34026884f00e225a2026c293005a2bfc0b54045805a03a42aa80470fba1df40c481ff12d2213c22c8044808f01ac021c77d100a071c0348058807f01643e8403b8006202201bc5f5006d00d600188068013002403e40338e3e055c00640098066007405385a1001e040400589d715560b0c2088009009e23a401a879b09de2bec3d140358072231c0378137114500ce00e803301960032004c009007621f2019c3ed0012053c2f6846f006627fc0938219006a06ec00382b8806b17b4093814f13ee104401a403b807620d4372800f007d00ee41a800f1596202401d816f001223443ed83ed029e11bc4ff8a63037500ee41a800f001200b402184110b42290c4cf8135037a)) (q (ReplayFast.packedGroup 3 0x46005877d001e20d40038727059a0152006c0ed003a201408c8063006e2094033883e801300740ef801714f90016003801a800300240008461000a0054402400580020034002815b08c220f4420801110760f94005877d07c60cc42098475106d00460ad803d00a61df4166801e801b2014004c00108c2000c03287da800b077c52a8017003900060168001001200d4000800900e6004c01688070fba00341f280230d2a213c5078aff0ca60014394400d805a212408d806280030004004c021104900064128001001200fc009803b000a000c01340098fb6000c024802500650006412800d0012004c014802b0002) (ReplayFast.packedGroup 2 0x220e40038835000a0a1400687db0006201401c88c7151e048a003c00d0fb6000c252400590760034002805910090016008801d07d220f40038727000a21040078927001620d4421877d065619340368836800b0014412801d02560fa4005877d065a026c4b08018800b0074004800500b9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16330 : (runProg 6 (evenMask 217) (s16330,get4 s16330 0) p16330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u10 := (R (R (R (R (R Z7228 u21 21) u34 34) u74 74) u85 85) u98 98)
  have good : Claims4 f s16330 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z7566,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 Z1452 96),(R Z2676 u115 115),Z4081⟩,⟨⟨Z518,(R (R Z7695 u34 34) u98 98),Z518,Z518⟩,(R (R Z1812 u97 97) u115 115),Z2994,Z4744⟩,⟨Z936,(R u112 Z2071 112),Z3323,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u96 Z1241 96),Z2330,Z3683,(R (R Z7335 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7595 u34 34) u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1518 u85 85),(R u118 Z2776 118),Z4221⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z7750 u34 34) u98 98),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1899,(R Z3049 u115 115),Z4985⟩,⟨(R u4 Z1001 4),(R (R Z2186 u74 74) u98 98),Z3417,Z7099⟩,⟨Z1307,(R u112 Z2378 112),Z3769,(R (R Z7359 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1573 32),(R Z2839 u115 115),Z4399⟩,⟨(R (R Z670 u69 69) u73 73),(R Z1972 u98 98),Z3135,Z5399⟩,⟨Z1112,Z2226,Z3501,Z7126⟩,⟨(R Z1359 u74 74),(R u112 Z2434 112),Z3852,(R (R Z7430 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R Z7669 u21 21) u85 85),(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1644 96),(R u113 Z2939 113),Z4543⟩,⟨(R Z773 u80 80),Z2018,Z3222,Z6963⟩,⟨Z1181,(R u112 Z2275 112),Z3617,Z7171⟩,⟨Z1402,(R u113 Z2515 113),Z3983,(R (R Z7506 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z7570 u21 21) u85 85),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1479,(R u49 Z2692 49),Z4097⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7722,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1852,Z3006,Z4819⟩,⟨(R (R Z962 u3 3) u51 51),(R (R Z2107 u9 9) u57 57),Z3327,Z7067⟩,⟨Z1254,Z2336,Z3701,(R (R Z7340 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7635 u21 21) u85 85),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1530 32),(R u118 Z2784 118),Z4231⟩,⟨⟨Z621,(R (R Z7763 u34 34) u98 98),Z621,Z621⟩,(R (R Z1920 u69 69) u97 97),(R Z3077 u64 64),Z5202⟩,⟨Z1017,Z2203,Z3428,(R (R Z7109 u21 21) u85 85)⟩,⟨(R u10 Z1327 10),(R u112 Z2388 112),Z3793,Z7376⟩⟩,⟨⟨⟨Z300,(R (R Z7654 u21 21) u85 85),Z300,Z300⟩,(R u96 Z1599 96),Z2873,Z4419⟩,⟨Z706,Z1990,Z3151,Z5618⟩,⟨(R u118 Z1137 118),Z2230,Z3531,(R (R Z7131 u34 34) u98 98)⟩,⟨Z1375,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3861,(R (R Z7444 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u4 Z354 4),(R (R Z7674 u21 21) u85 85),(R u4 Z354 4),(R u4 Z354 4)⟩,(R u96 Z1652 96),(R (R Z2968 u50 50) u57 57),Z4627⟩,⟨(R u49 (R u1 Z846 1) 49),Z2026,Z3252,(R (R Z6974 u21 21) u85 85)⟩,⟨(R Z1197 u85 85),(R u112 Z2285 112),Z3644,(R (R Z7308 u21 21) u85 85)⟩,⟨Z1409,(R u113 Z2552 113),Z4007,(R (R Z7511 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),(R (R Z7577 u21 21) u85 85),(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,Z1499,(R u118 (R u113 Z2712 113) 118),Z4113⟩,⟨⟨(R u67 Z555 67),(R (R Z7734 u34 34) u98 98),(R u67 Z555 67),(R u67 Z555 67)⟩,(R Z1869 u68 68),(R (R Z3021 u51 51) u57 57),Z4924⟩,⟨(R u67 Z979 67),(R (R Z2133 u73 73) u97 97),Z3352,Z7084⟩,⟨(R (R Z1280 u9 9) u57 57),Z2341,Z3719,Z7349⟩⟩,⟨⟨⟨Z261,(R (R Z7641 u21 21) u85 85),Z261,Z261⟩,(R u96 Z1548 96),Z2797,Z4301⟩,⟨⟨(R Z644 u9 9),Z7797,(R Z644 u9 9),(R Z644 u9 9)⟩,(R (R Z1949 u34 34) u54 54),(R Z3103 u128 128),Z5286⟩,⟨Z1030,Z2209,Z3465,(R (R Z7114 u21 21) u85 85)⟩,⟨Z1340,(R u48 Z2407 48),Z3823,Z7396⟩⟩,⟨⟨⟨Z310,(R (R Z7659 u21 21) u85 85),Z310,Z310⟩,(R u96 Z1603 96),(R u113 Z2924 113),Z4489⟩,⟨(R (R Z723 u74 74) u80 80),Z2003,Z3155,(R (R Z6889 u21 21) u85 85)⟩,⟨(R u118 Z1141 118),Z2239,Z3555,(R (R Z7136 u34 34) u98 98)⟩,⟨Z1388,(R u112 Z2477 112),Z3869,(R (R Z7489 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z403 u80 80),(R (R Z7682 u21 21) u85 85),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),Z2978,Z4657⟩,⟨(R (R Z907 u2 2) u50 50),(R u48 Z2035 48),(R Z3260 u128 128),(R (R Z6980 u21 21) u85 85)⟩,⟨(R u32 Z1206 32),Z2295,Z3651,Z7318⟩,⟨(R u32 Z1418 32),Z2645,Z4025,Z7521⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),(R (R Z7590 u34 34) u98 98),(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,Z1508,(R u113 Z2724 113),Z4197⟩,⟨⟨Z565,(R (R Z7740 u34 34) u98 98),Z565,Z565⟩,Z1887,Z3032,Z4942⟩,⟨(R u4 Z992 4),(R u10 Z2146 10),Z3384,Z7091⟩,⟨(R Z1302 u81 81),(R u48 Z2362 48),Z3760,(R (R Z7354 u34 34) u98 98)⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),Z287,Z287⟩,(R u96 Z1558 96),Z2822,Z4387⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7850,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1959,Z3109,Z5345⟩,⟨(R Z1040 u68 68),Z2217,Z3495,(R (R Z7118 u34 34) u98 98)⟩,⟨(R Z1354 u74 74),(R u112 Z2430 112),Z3842,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z7664 u21 21) u85 85),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1607 96),(R u113 Z2933 113),Z4511⟩,⟨Z761,Z2014,(R u118 Z3189 118),(R (R Z6936 u34 34) u98 98)⟩,⟨(R Z1169 u21 21),(R u48 Z2247 48),Z3589,Z7161⟩,⟨Z1398,(R u49 Z2501 49),Z3885,(R (R Z7501 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R (R Z7686 u21 21) u85 85),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,(R (R Z1788 u3 3) u51 51),Z2989,Z4689⟩,⟨(R Z931 u81 81),(R u112 Z2061 112),Z3319,Z7054⟩,⟨(R u96 Z1229 96),Z2315,Z3665,Z7324⟩,⟨(R u96 Z1444 96),(R (R Z2651 u50 50) u51 51),Z4057,Z7556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R Z7567 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,(R u96 Z1456 96),(R Z2677 u115 115),Z4089⟩,⟨⟨Z519,Z7708,Z519,Z519⟩,Z1818,Z2997,Z4761⟩,⟨Z941,(R u112 Z2073 112),Z3324,Z7062⟩,⟨(R u96 Z1242 96),Z2332,Z3686,(R (R Z7336 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z7611,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1519,(R u118 Z2781 118),Z4223⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z7752 u34 34) u98 98),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,Z1911,(R Z3051 u115 115),Z5095⟩,⟨(R u4 Z1003 4),(R (R Z2187 u74 74) u98 98),Z3420,Z7105⟩,⟨(R u10 Z1315 10),(R u112 Z2385 112),Z3771,(R (R Z7360 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1579 32),(R Z2865 u64 64),Z4407⟩,⟨Z671,Z1977,Z3143,Z5400⟩,⟨(R (R Z1119 u21 21) u54 54),Z2227,Z3503,Z7127⟩,⟨Z1360,(R u112 Z2435 112),Z3854,(R (R Z7431 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R Z7670 u21 21) u85 85),(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1645 96),Z2942,Z4551⟩,⟨(R Z774 u80 80),Z2019,(R Z3235 u64 64),(R (R Z6971 u21 21) u85 85)⟩,⟨Z1192,(R u112 Z2279 112),Z3619,Z7172⟩,⟨Z1404,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3985,(R (R Z7508 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z7574 u21 21) u85 85),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1485,(R u49 Z2693 49),Z4101⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7729,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R Z1866 u68 68) u98 98),Z3009,Z4834⟩,⟨Z967,(R (R Z2108 u9 9) u57 57),Z3328,(R (R Z7070 u21 21) u85 85)⟩,⟨Z1255,Z2338,Z3703,(R (R Z7341 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7636 u21 21) u85 85),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1533 32),(R u118 Z2785 118),Z4239⟩,⟨⟨Z634,(R (R Z7765 u34 34) u98 98),Z634,Z634⟩,(R (R Z1922 u69 69) u97 97),Z3080,Z5234⟩,⟨Z1019,Z2204,Z3430,(R (R Z7110 u21 21) u85 85)⟩,⟨Z1335,(R u112 Z2389 112),Z3799,Z7384⟩⟩,⟨⟨⟨Z304,(R (R Z7656 u21 21) u85 85),Z304,Z304⟩,(R u96 Z1600 96),Z2885,Z4471⟩,⟨(R (R Z719 u74 74) u80 80),Z1993,Z3152,Z5770⟩,⟨Z1138,Z2231,Z3540,(R (R Z7133 u34 34) u98 98)⟩,⟨Z1376,(R u112 Z2472 112),Z3864,(R (R Z7446 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z377 u16 16),(R (R Z7675 u21 21) u85 85),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2970 u50 50) u57 57),Z4639⟩,⟨(R u49 (R u1 Z850 1) 49),Z2027,Z3255,(R (R Z6976 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),(R u112 Z2286 112),Z3645,Z7309⟩,⟨Z1410,(R u118 (R u113 Z2553 113) 118),Z4009,Z7514⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),(R (R Z7578 u34 34) u98 98),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1502,(R u118 (R u113 Z2713 113) 118),Z4117⟩,⟨⟨(R u67 Z556 67),(R (R Z7735 u34 34) u98 98),(R u67 Z556 67),(R u67 Z556 67)⟩,Z1871,(R (R Z3023 u51 51) u57 57),Z4929⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2134 u73 73) u97 97),Z3357,(R (R Z7085 u34 34) u98 98)⟩,⟨Z1281,Z2342,Z3721,Z7351⟩⟩,⟨⟨⟨Z262,(R (R Z7642 u21 21) u85 85),Z262,Z262⟩,(R u96 Z1549 96),Z2801,Z4339⟩,⟨⟨Z648,Z7801,Z648,Z648⟩,(R u118 Z1953 118),(R Z3104 u128 128),Z5289⟩,⟨Z1037,Z2211,Z3488,(R (R Z7115 u21 21) u85 85)⟩,⟨Z1342,(R u48 Z2408 48),Z3825,Z7397⟩⟩,⟨⟨⟨Z314,(R (R Z7660 u21 21) u85 85),Z314,Z314⟩,(R u96 Z1604 96),(R u113 Z2927 113),Z4501⟩,⟨Z724,Z2004,Z3156,(R (R Z6891 u34 34) u98 98)⟩,⟨Z1148,Z2240,Z3559,Z7145⟩,⟨Z1390,(R u112 Z2478 112),Z3880,(R (R Z7491 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z7683 u21 21) u85 85),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,Z1765,Z2986,Z4661⟩,⟨(R (R Z908 u2 2) u50 50),(R u48 Z2041 48),(R Z3261 u128 128),(R (R Z6981 u21 21) u85 85)⟩,⟨(R u32 Z1212 32),Z2312,Z3654,Z7319⟩,⟨(R u32 Z1424 32),Z2646,Z4037,(R (R Z7522 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),(R (R Z7591 u34 34) u98 98),(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,Z1511,(R u118 Z2764 118),Z4199⟩,⟨⟨(R u10 (R u4 Z567 4) 10),(R (R Z7742 u34 34) u98 98),(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,Z1891,Z3044,Z4946⟩,⟨Z993,Z2165,Z3385,Z7093⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2375 112),Z3763,(R (R Z7355 u34 34) u98 98)⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),Z288,Z288⟩,(R u96 Z1559 96),(R Z2834 u115 115),Z4389⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7851,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u118 Z1960 118),Z3113,Z5357⟩,⟨(R Z1041 u68 68),Z2218,Z3496,Z7120⟩,⟨(R Z1356 u74 74),(R u112 Z2431 112),Z3847,(R (R Z7425 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7665 u21 21) u85 85),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1608 96),(R u113 Z2934 113),Z4523⟩,⟨Z765,Z2015,(R u118 Z3193 118),(R (R Z6947 u21 21) u85 85)⟩,⟨(R Z1170 u21 21),(R u112 Z2269 112),Z3594,Z7162⟩,⟨Z1399,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3973,(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z7687 u21 21) u85 85),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R (R Z1789 u3 3) u51 51),Z2991,Z4691⟩,⟨(R (R Z932 u66 66) u81 81),(R u112 Z2065 112),Z3320,Z7055⟩,⟨(R u96 Z1232 96),Z2326,Z3666,(R (R Z7332 u21 21) u85 85)⟩,⟨(R u96 Z1446 96),(R (R Z2652 u50 50) u51 51),Z4067,Z7562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u96 Z1458 96),(R Z2678 u115 115),Z4091⟩,⟨⟨Z522,Z7711,Z522,Z522⟩,(R u4 Z1828 4),Z2999,Z4788⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2076 112),Z3325,Z7065⟩,⟨(R u96 Z1244 96),Z2334,Z3697,(R (R Z7337 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1520 32),(R u118 Z2782 118),Z4225⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u80 80),(R (R Z7755 u34 34) u98 98),(R (R (R Z617 u68 68) u74 74) u80 80),(R (R (R Z617 u68 68) u74 74) u80 80)⟩,(R Z1918 u97 97),Z3052,Z5158⟩,⟨(R u4 Z1005 4),(R (R Z2188 u74 74) u98 98),Z3424,(R (R Z7107 u21 21) u85 85)⟩,⟨Z1316,(R u112 Z2386 112),Z3773,Z7364⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7652 u21 21) u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1580 32),(R u118 Z2867 118),Z4411⟩,⟨(R u10 Z676 10),Z1984,Z3146,Z5474⟩,⟨Z1133,Z2228,Z3505,(R (R Z7128 u34 34) u98 98)⟩,⟨Z1368,(R u112 Z2436 112),Z3855,(R (R Z7432 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7671 u21 21) u85 85),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1648 96),Z2946,Z4559⟩,⟨(R Z775 u80 80),Z2020,(R Z3236 u64 64),(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R Z1195 u85 85),(R u112 Z2280 112),Z3620,(R (R Z7295 u21 21) u85 85)⟩,⟨Z1406,(R u118 (R u113 Z2549 113) 118),Z3993,(R (R Z7509 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z7575 u21 21) u85 85),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1490 u21 21),(R u49 Z2698 49),Z4105⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7732,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R Z1867 u68 68) u98 98),Z3018,Z4869⟩,⟨(R u67 Z968 67),(R (R Z2109 u9 9) u57 57),Z3335,(R (R Z7072 u34 34) u98 98)⟩,⟨(R (R Z1278 u9 9) u57 57),Z2339,Z3704,(R (R Z7342 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z218 u21 21),(R (R Z7637 u21 21) u85 85),(R Z218 u21 21),(R Z218 u21 21)⟩,(R u96 Z1546 96),(R u118 Z2786 118),Z4243⟩,⟨⟨(R Z640 u9 9),(R (R Z7768 u34 34) u98 98),(R Z640 u9 9),(R Z640 u9 9)⟩,(R (R Z1923 u69 69) u97 97),(R Z3100 u128 128),Z5235⟩,⟨Z1022,Z2205,Z3445,(R (R Z7111 u21 21) u85 85)⟩,⟨Z1337,(R u112 Z2390 112),Z3800,Z7387⟩⟩,⟨⟨⟨Z308,(R (R Z7657 u21 21) u85 85),Z308,Z308⟩,(R u96 Z1601 96),(R Z2891 u128 128),Z4481⟩,⟨(R (R Z720 u74 74) u80 80),Z1996,Z3153,Z5771⟩,⟨(R u118 Z1139 118),Z2237,Z3542,(R (R Z7134 u34 34) u98 98)⟩,⟨Z1377,(R u112 Z2473 112),Z3866,(R (R Z7450 u34 34) u98 98)⟩⟩,⟨⟨⟨Z382,(R (R Z7676 u21 21) u85 85),Z382,Z382⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2971 u50 50) u57 57),Z4649⟩,⟨Z883,Z2028,(R Z3258 u128 128),(R (R Z6978 u21 21) u85 85)⟩,⟨(R Z1200 u85 85),(R u112 Z2287 112),Z3647,Z7312⟩,⟨Z1411,(R u118 (R u113 Z2555 113) 118),Z4017,Z7518⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z7580,(R u4 Z159 4),(R u4 Z159 4)⟩,Z1504,(R u113 Z2718 113),Z4159⟩,⟨⟨Z557,(R (R Z7737 u34 34) u98 98),Z557,Z557⟩,Z1885,(R (R Z3025 u51 51) u57 57),Z4940⟩,⟨Z989,(R (R Z2135 u73 73) u97 97),Z3359,Z7087⟩,⟨Z1284,Z2344,Z3724,Z7352⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),Z263,Z263⟩,(R u96 Z1556 96),Z2807,Z4379⟩,⟨⟨Z654,Z7814,Z654,Z654⟩,Z1954,Z3105,Z5291⟩,⟨(R Z1038 u68 68),Z2212,Z3489,(R (R Z7116 u21 21) u85 85)⟩,⟨Z1348,(R u112 Z2428 112),Z3829,(R (R Z7399 u21 21) u85 85)⟩⟩,⟨⟨⟨Z315,(R (R Z7661 u21 21) u85 85),Z315,Z315⟩,(R u96 Z1605 96),(R u113 Z2928 113),Z4503⟩,⟨Z735,Z2006,Z3157,(R (R Z6920 u21 21) u85 85)⟩,⟨Z1165,Z2241,Z3560,Z7148⟩,⟨Z1395,(R u112 Z2481 112),Z3881,Z7493⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z7684 u21 21) u85 85),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,Z1770,Z2987,Z4681⟩,⟨Z924,(R u48 Z2050 48),(R Z3262 u128 128),(R (R Z6994 u34 34) u98 98)⟩,⟨(R u32 Z1215 32),Z2313,Z3656,(R (R Z7320 u21 21) u85 85)⟩,⟨(R u32 Z1432 32),Z2647,Z4049,(R (R Z7525 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),(R (R Z7593 u34 34) u98 98),(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,(R Z1516 u85 85),(R u118 Z2772 118),Z4211⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R (R Z7744 u34 34) u98 98),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,Z1896,(R Z3046 u115 115),Z4978⟩,⟨(R u4 Z995 4),(R Z2183 u98 98),Z3395,Z7094⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2376 112),Z3765,(R (R Z7356 u34 34) u98 98)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),Z289,Z289⟩,(R u96 Z1560 96),(R Z2835 u115 115),Z4391⟩,⟨(R Z668 u69 69),(R u118 Z1966 118),Z3114,Z5363⟩,⟨Z1095,Z2219,Z3498,Z7122⟩,⟨(R Z1357 u74 74),(R u112 Z2432 112),Z3848,(R (R Z7426 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z7666 u21 21) u85 85),(R Z323 u3 3),(R Z323 u3 3)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u113 Z2936 113),Z4525⟩,⟨(R Z771 u80 80),Z2016,(R Z3207 u128 128),Z6951⟩,⟨(R Z1172 u21 21),(R u112 Z2273 112),Z3613,Z7169⟩,⟨Z1400,(R u113 Z2507 113),Z3979,(R (R Z7503 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7688 u34 34) u98 98),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R (R Z1791 u3 3) u51 51),Z2992,Z4725⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2067 112),Z3321,(R (R Z7056 u21 21) u85 85)⟩,⟨(R u96 Z1236 96),Z2328,Z3670,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1450 96),Z2669,Z4069,Z7563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z7569 u21 21) u85 85),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1466,Z2681,Z4093⟩,⟨⟨Z531,Z7720,Z531,Z531⟩,(R Z1839 u34 34),Z3005,Z4806⟩,⟨(R (R Z960 u3 3) u51 51),Z2083,Z3326,Z7066⟩,⟨(R u96 Z1247 96),Z2335,Z3699,(R (R Z7339 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7634 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1521 32),(R u118 Z2783 118),Z4229⟩,⟨⟨Z618,(R (R Z7757 u34 34) u98 98),Z618,Z618⟩,(R (R Z1919 u69 69) u97 97),Z3054,Z5196⟩,⟨Z1016,Z2189,Z3427,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u10 Z1317 10),(R u112 Z2387 112),Z3774,Z7373⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7653 u21 21) u85 85),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1581 32),(R u118 Z2870 118),Z4415⟩,⟨Z705,Z1989,Z3147,Z5592⟩,⟨(R u118 Z1134 118),Z2229,Z3506,(R (R Z7130 u34 34) u98 98)⟩,⟨Z1374,(R u112 Z2437 112),Z3856,(R (R Z7433 u21 21) u85 85)⟩⟩,⟨⟨⟨Z353,(R (R Z7672 u21 21) u85 85),Z353,Z353⟩,(R u96 Z1649 96),Z2958,Z4577⟩,⟨(R u49 (R u1 Z840 1) 49),Z2024,Z3248,(R (R Z6973 u21 21) u85 85)⟩,⟨(R Z1196 u85 85),(R u112 Z2281 112),Z3642,(R (R Z7297 u34 34) u98 98)⟩,⟨Z1408,(R u113 Z2550 113),Z3995,(R (R Z7510 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z7576 u21 21) u85 85),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1498,(R u118 (R u113 Z2708 113) 118),Z4109⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7733 u34 34) u98 98),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1868 u68 68) u98 98),(R (R Z3020 u51 51) u57 57),Z4921⟩,⟨(R u67 Z970 67),(R (R Z2131 u73 73) u97 97),Z3351,(R (R Z7083 u21 21) u85 85)⟩,⟨(R (R Z1279 u9 9) u57 57),Z2340,Z3706,(R (R Z7343 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R Z7639 u21 21) u85 85),Z247,Z247⟩,(R u96 Z1547 96),Z2787,Z4285⟩,⟨⟨(R Z643 u9 9),Z7783,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1924,(R Z3101 u128 128),Z5241⟩,⟨Z1028,Z2208,Z3446,(R (R Z7112 u21 21) u85 85)⟩,⟨Z1338,(R u48 Z2406 48),Z3821,Z7394⟩⟩,⟨⟨⟨Z309,(R (R Z7658 u21 21) u85 85),Z309,Z309⟩,(R u96 Z1602 96),(R u113 Z2921 113),Z4485⟩,⟨(R Z721 u80 80),Z1998,Z3154,Z5847⟩,⟨(R u118 Z1140 118),Z2238,Z3553,(R (R Z7135 u34 34) u98 98)⟩,⟨Z1380,(R u112 Z2474 112),Z3868,(R (R Z7452 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z7677 u21 21) u85 85),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,(R u49 (R u1 Z1678 1) 49),Z2976,Z4653⟩,⟨(R (R Z906 u2 2) u50 50),Z2029,(R Z3259 u128 128),(R (R Z6979 u21 21) u85 85)⟩,⟨(R u32 Z1203 32),Z2292,Z3649,Z7316⟩,⟨Z1412,(R u113 Z2557 113),Z4019,Z7520⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),(R (R Z7588 u34 34) u98 98),(R u4 Z161 4),(R u4 Z161 4)⟩,Z1505,(R u113 Z2719 113),Z4161⟩,⟨⟨(R Z561 u73 73),(R (R Z7739 u34 34) u98 98),(R Z561 u73 73),(R Z561 u73 73)⟩,Z1886,Z3026,Z4941⟩,⟨Z990,Z2136,Z3361,Z7089⟩,⟨(R (R Z1301 u73 73) u81 81),Z2345,Z3756,(R (R Z7353 u34 34) u98 98)⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),Z267,Z267⟩,(R u96 Z1557 96),(R Z2813 u51 51),Z4383⟩,⟨⟨Z660,Z7841,Z660,Z660⟩,(R u118 Z1958 118),Z3108,Z5342⟩,⟨(R Z1039 u68 68),Z2215,Z3493,(R (R Z7117 u21 21) u85 85)⟩,⟨Z1351,(R u112 Z2429 112),Z3830,(R (R Z7411 u21 21) u85 85)⟩⟩,⟨⟨⟨Z320,(R (R Z7663 u21 21) u85 85),Z320,Z320⟩,(R u96 Z1606 96),(R u113 Z2930 113),Z4509⟩,⟨(R Z748 u16 16),Z2007,Z3164,(R (R Z6934 u21 21) u85 85)⟩,⟨Z1167,Z2242,Z3561,Z7151⟩,⟨Z1397,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3883,Z7498⟩⟩,⟨⟨⟨(R u10 Z478 10),(R (R Z7685 u21 21) u85 85),(R u10 Z478 10),(R u10 Z478 10)⟩,(R Z1787 u3 3),Z2988,Z4683⟩,⟨(R (R Z930 u66 66) u81 81),(R u112 Z2058 112),Z3317,Z7015⟩,⟨(R u32 Z1221 32),Z2314,Z3663,(R (R Z7322 u34 34) u98 98)⟩,⟨(R u96 Z1440 96),Z2648,Z4053,Z7542⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),(R (R Z7594 u34 34) u98 98),(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,(R Z1517 u85 85),(R u118 Z2774 118),Z4215⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u80 80),(R (R Z7746 u34 34) u98 98),(R (R (R Z613 u68 68) u74 74) u80 80),(R (R (R Z613 u68 68) u74 74) u80 80)⟩,Z1897,(R Z3047 u115 115),Z4979⟩,⟨(R u4 Z999 4),(R (R Z2184 u74 74) u98 98),Z3412,(R (R Z7095 u21 21) u85 85)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u112 Z2377 112),Z3767,(R (R Z7358 u34 34) u98 98)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),Z293,Z293⟩,(R u96 Z1561 96),(R Z2836 u115 115),Z4397⟩,⟨(R (R Z669 u69 69) u73 73),(R u118 Z1970 118),(R Z3131 u57 57),Z5375⟩,⟨Z1107,Z2225,Z3500,Z7125⟩,⟨(R Z1358 u74 74),(R u112 Z2433 112),Z3849,(R (R Z7428 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7667 u21 21) u85 85),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1643 96),(R u113 Z2937 113),Z4531⟩,⟨(R Z772 u80 80),Z2017,Z3211,(R (R Z6959 u21 21) u85 85)⟩,⟨Z1180,(R u112 Z2274 112),Z3614,Z7170⟩,⟨Z1401,(R u113 Z2508 113),Z3981,(R (R Z7504 u21 21) u85 85)⟩⟩,⟨⟨⟨Z512,(R (R Z7693 u34 34) u98 98),Z512,Z512⟩,(R u67 Z1809 67),Z2993,Z4727⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2070 112),Z3322,Z7057⟩,⟨(R u96 Z1238 96),Z2329,Z3675,(R (R Z7334 u21 21) u85 85)⟩,⟨(R u96 Z1451 96),(R Z2675 u115 115),Z4075,Z7565⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16330 ok16330)
