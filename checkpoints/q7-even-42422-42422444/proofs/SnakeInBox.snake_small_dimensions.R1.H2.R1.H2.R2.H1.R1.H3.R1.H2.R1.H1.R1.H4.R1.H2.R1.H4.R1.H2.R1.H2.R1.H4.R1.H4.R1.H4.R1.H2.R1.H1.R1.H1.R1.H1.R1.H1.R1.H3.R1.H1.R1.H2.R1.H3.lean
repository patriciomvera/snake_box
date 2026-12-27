import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35475 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3195173) (lf 9224263834251578359834) (lf 548875)) (node (lf 7181033483) (lf 1144050653250650179) (lf 7181033483) (lf 7181033483)) (node (lf 119310502125765) (lf 9371909855430677545006) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958087) (lf 14094180434) (lf 1958087) (lf 1958087))) (node (node (lf 927837191354318991) (lf 3440975) (lf 8560235103986494619698) (lf 927837191354318991)) (node (lf 102266796671155) (lf 9371765728147973521432) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 16040714415) (lf 91268592222216) (lf 16040714415) (lf 16040714415))) (node (node (lf 828750302635278472) (lf 3449251) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 7895963155152276619294) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 801729253887852558) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979499) (lf 9076743918260092289038) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8191210140627843104918) (lf 981871586225709086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516145) (lf 9371783751342576058408) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 1044925284308811812) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1044950569250865172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109961364504713) (lf 3162411) (lf 8781397866791225835556) (lf 109961364504713)) (node (lf 846773498580074636) (lf 6641602564839673528336) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458639373) (lf 9371783759039157452854) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145161) (lf 141301337915474) (lf 16175145161) (lf 16175145161))) (node (node (lf 6493974569610265067656) (lf 3391835) (lf 9076843027138708570180) (lf 6493974569610265067656)) (node (lf 134702859460773) (lf 7895918118056491204636) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 9372081016405773746266) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 137448081276936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404224882845128286218) (lf 3408255) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1126004373065261234) (lf 7896017198347805163550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401685) (lf 91270269943828) (lf 5973401685) (lf 5973401685)) (node (lf 139654890217658) (lf 747682203089190932) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 160532187676709) (lf 1135001672419401772) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 8043591158634331406380) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 1157552658723962918) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217805837) (lf 3326259) (lf 9076743930354720194596) (lf 42334217805837)) (node (lf 1071961176731410598) (lf 8855401004873196158992) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61029271330887) (lf 9372026953419035902006) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792478797) (lf 141304022384748) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243022086335823893) (lf 3309923) (lf 9224480031222948347974) (lf 1243022086335823893)) (node (lf 65425170161703) (lf 8043564128240474112028) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771155) (lf 1157532865501102088) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 97865930522636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069837) (lf 711652308504789016) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 9150422816960100646942) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 1157516373765963798) (lf 14564368537) (lf 14564368537)) (node (lf 139105067049149) (lf 90167201529876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 22542605918217) (lf 1144014369366499382) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 8043708252224643252268) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 1157552659529269298) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 7748524306153106620438) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43432789811215) (lf 3342661) (lf 9224317884044176670758) (lf 43432789811215)) (node (lf 11879702697) (lf 8855148807692109463576) (lf 11879702697) (lf 11879702697)) (node (lf 1071978770998018190) (lf 8855419042361449857082) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826572574767) (lf 6051171642093026263048) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985504407) (lf 3457393) (lf 134156391448686) (lf 100615985504407)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 738678858970333196) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393833) (lf 9224065669270903930894) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915343) (lf 837755297094647836) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 9371927861033094037534) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 1157560354231730198) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824383) (lf 1125997771565187092) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128105521160357) (lf 1080977167783411779) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661570236615) (lf 9150422825756193669166) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 1107993269130674244) (lf 1810641) (lf 1810641)) (node (lf 3244315) (lf 90170288537626) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 40133852274697) (lf 3326245) (lf 130852219371546) (lf 40133852274697)) (node (lf 1342130966160048138) (lf 7526956208386795044880) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 128107132035269) (lf 9372062977818008420398) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630375) (lf 15570313320) (lf 1630375) (lf 1630375))) (node (node (lf 26939175854093) (lf 3195219) (lf 9076870038840868192306) (lf 26939175854093)) (node (lf 29140480991253) (lf 8855401009271242670104) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 9150548944137946316878) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991999184944) (lf 7748434226463977652232) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 972878685320454280) (lf 3187075) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67624193450035) (lf 6862963501421172195358) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116164759) (lf 945844441963970574) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732002875) (lf 747680004065902612) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270367) (lf 783718698635870248) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 9372026945722454507560) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 1107975679092113444) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 1071984262045827092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 3309867) (lf 107763145932836) (lf 1006739467)) (node (lf 1433647) (lf 7895981161854204739600) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9371846809433940754486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 141302814310504) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 130855172161606) (lf 7674638256168252833928)) (node (lf 1098979476296319140) (lf 9297870667660967264284) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51132995624981) (lf 9372081032898448162936) (lf 51132995624981) (lf 51132995624981)) (node (lf 1675405039931916340) (lf 78074720927756) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10671595675) (lf 3539327) (lf 10671595675) (lf 10671595675)) (node (lf 1126004372998078618) (lf 7600878300367170224158) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 1318932) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 10334978068) (lf 2072701) (lf 2072701))) (node (node (lf 12081004709) (lf 963865983540813870) (lf 12081004709) (lf 12081004709)) (node (lf 2105521) (lf 7896026213243641315372) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 1098969579348983846) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 8781388851895389683734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9887797121271134789642) (lf 3522875) (lf 108862791794726) (lf 9887797121271134789642)) (node (lf 1071961176664227982) (lf 6715317487938654404632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322848423588720590862) (lf 9298059835337991585850) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 1126030759531855982) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3228009) (lf 134154512400466) (lf 1237015)) (node (lf 135802102669491) (lf 6863008536317934354460) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 1157540562082611208) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537923153974) (lf 127552744914956) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85837127663781805736280084) (lf 819738699561877528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 8043681222930297585694) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 10805755926) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 882796790993436692) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 26940786647049) (lf 1116994970222878778) (lf 26940786647049) (lf 26940786647049)) (node (lf 14228750533) (lf 9150666019036560490540) (lf 14228750533) (lf 14228750533)) (node (lf 761945) (lf 1157560356110778418) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 130851950936086) (lf 3293461) (lf 3293461)))) (node (node (node (lf 43433863536651) (lf 3260743) (lf 8560172053591711318066) (lf 43433863536651)) (node (lf 11879686289) (lf 6641602569237720039448) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 747672307484491784) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429708439) (lf 3178869) (lf 137455329034356) (lf 14429708439)) (node (lf 8120639529) (lf 9371864809538799108124) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907527) (lf 10805673996) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445950812216) (lf 97866064740366) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52231030431767) (lf 981870486714081308) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325111) (lf 7379481348182792060968) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 1157522971104264218) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 9445881521099197104318) (lf 1071964470836232212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8560081976655523119240) (lf 1135023662652096579) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 8855337970971087274030) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 13288611910) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9076536759274302636058) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1188989885655154697) (lf 3260711) (lf 8560235090792355086362) (lf 1188989885655154697)) (node (lf 3020201997) (lf 7600761199080276983824) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 8043618184630142189620) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 15973228654) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907356971112272592904) (lf 3342675) (lf 9076689904751377694788) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 6198817663272125448220) (lf 64324987297813) (lf 64324987297813)) (node (lf 1522263958689046594) (lf 9150548947436481200212) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153054011731804368) (lf 7748524298456525225992) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 50029859676187) (lf 3375485) (lf 50029859676187) (lf 50029859676187)) (node (lf 8254873651) (lf 6715398556030482104350) (lf 8254873651) (lf 8254873651)) (node (lf 135804116066455) (lf 1157555955648282638) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243499579) (lf 945838390622994452) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 1080956277062393896) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 7600842279266732589100) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 11140382753) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 1126030756914511892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 122891) (lf 3457325) (lf 9224263839749136498724) (lf 122891)) (node (lf 7449468967) (lf 9371720687753653223440) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 9371900852629469298742) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117024664621220008) (lf 1108013062487457896) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1466523) (lf 3473761) (lf 8560235114981610897478) (lf 1466523)) (node (lf 31339772796967) (lf 6641602571436743295004) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 17247862817) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641074869) (lf 9395404812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14698127515) (lf 756683906732064784) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 9371765731446508404766) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 141302814277652) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 1107970178647539732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631296618535) (lf 1144009971319988270) (lf 161631296618535) (lf 161631296618535)) (node (lf 581699) (lf 8855274919476792344620) (lf 581699) (lf 581699)) (node (lf 17114587355) (lf 1157562554328760358) (lf 17114587355) (lf 17114587355)) (node (lf 3293453) (lf 9076545764274534137878) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112711552966797) (lf 3440961) (lf 127554489745446) (lf 112711552966797)) (node (lf 7583703087) (lf 8043483061248158040088) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 8043708259921224646714) (lf 122609439662223) (lf 122609439662223)) (node (lf 13429788193594314407980) (lf 1126034058066739316) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 47832447049751) (lf 3244397) (lf 130857453863016) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7379535384781250838556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109380) (lf 1157555955245629448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672183) (lf 135249326424076) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990895282853224602) (lf 963853888912908312) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091053) (lf 8043708244528061857822) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195859) (lf 1044923634303172630) (lf 67626341195859) (lf 67626341195859)) (node (lf 69826975227999) (lf 1098969576328445972) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 89464347826477860678565896) (lf 1117002666804314179) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027664488512367419458) (lf 6863008546213539004462) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056857) (lf 13154656324) (lf 1056857) (lf 1056857)) (node (lf 3277079) (lf 8560235088593331830806) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9961593105864873598986) (lf 3457353) (lf 9224263847445717893170) (lf 9961593105864873598986)) (node (lf 16174686353) (lf 7895990173451506008088) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 9372080998813587701818) (lf 5436448785) (lf 5436448785)) (node (lf 13503584176538449985582) (lf 1044909887320129544) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1253401) (lf 3342709) (lf 9224416987425234813010) (lf 1253401)) (node (lf 12416639129) (lf 8855419025868775440412) (lf 12416639129) (lf 12416639129)) (node (lf 103366625961301253300994070) (lf 1107974028415385612) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 9076689875064563744782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664369572614550765582) (lf 1144000075715338268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 9150368779262130241576) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 10335821850) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 1126008766681628692) (lf 1056893) (lf 1056893))) (node (node (lf 3959808045) (lf 1135024762163740739) (lf 3959808045) (lf 3959808045)) (node (lf 57729259986953) (lf 7896134300734210031662) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 108862456561734) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522845) (lf 9076545766473557393434) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 110511187435657) (lf 3424553) (lf 1107970178648211482) (lf 110511187435657)) (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 7822257256844736544822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098088) (lf 16510099574) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 79724190736521) (lf 3359063) (lf 130855037943876) (lf 79724190736521)) (node (lf 134702591025331) (lf 6715326497336932417564) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 9371927891819419615318) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011328954544) (lf 9127690248) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 32437673615371) (lf 3506557) (lf 32437673615371) (lf 32437673615371)) (node (lf 138001528610995) (lf 8043564129339985739806) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076770979996205891734) (lf 82472029306900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13946306040904549089338) (lf 1098960780235292692) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1351717) (lf 918828887084392492) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 7527082324569524437036) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 1157540564095877158) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 8559982887014198624278) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217674763) (lf 3195187) (lf 130852890460196) (lf 42334217674763)) (node (lf 91277957943850287122137102) (lf 8043618164838932889616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989720716) (lf 9298122883533751631926) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8255299691) (lf 141303216980076) (lf 8255299691) (lf 8255299691))) (node (node (lf 29139004497941) (lf 3162467) (lf 1098987168515063878) (lf 29139004497941)) (node (lf 30239992635415) (lf 8043555121041219354652) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 74775447896072) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885252788) (lf 8781343810401557757964) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 15944730714125) (lf 1080943082922860560) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 7822257243650597011486) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 135250735710228) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 891802890870751252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745435815) (lf 900819985864613942) (lf 11745435815) (lf 11745435815)) (node (lf 1459208065542299714) (lf 8855337969871575646252) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967038111) (lf 11946696754) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 7748515298953851863062) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112161730035853) (lf 3547567) (lf 135251071254566) (lf 112161730035853)) (node (lf 3288670225) (lf 6862900447727854010392) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 8043735281518988918842) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1957999) (lf 6567671468958578475016) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 3285391) (lf 15972810860) (lf 1252047979033116695)) (node (lf 9076653868811560468630) (lf 8043618171436002656284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 725157614727577612) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310192311) (lf 882783596853755918) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044242358287) (lf 1134990677303123992) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 9371909846634584522782) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 1071945232067444758) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186097745982) (lf 11945787412) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447402149) (lf 1135019264605519939) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393167559) (lf 9371765740242601426990) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 1157552660737228868) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 1107967979624955926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 113811198828687) (lf 3440973) (lf 130853829984306) (lf 113811198828687)) (node (lf 168229171789875) (lf 7600878297068635340824) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448525) (lf 9372081006510169096264) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 84671522357256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054144109948558278664) (lf 3309943) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16711622837) (lf 9372026939125384740892) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 725162012908371982) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 130851414065166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122606218043535) (lf 837756396606275614) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 8855256902879259574312) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 1157562553523453978) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 15972810772) (lf 2105597) (lf 2105597))) (node (node (lf 7181131821) (lf 1117024657037197379) (lf 7181131821) (lf 7181131821)) (node (lf 99135164195684672269221896) (lf 9298086850338686091310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2023657) (lf 1157560357452955718) (lf 2023657) (lf 2023657)) (node (lf 3473695) (lf 107762474844186) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 17314627594) (lf 3227941) (lf 115459056353306) (lf 17314627594)) (node (lf 7181131787) (lf 1144052852273938499) (lf 7181131787) (lf 7181131787)) (node (lf 128106595147973) (lf 9371927869829187059758) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958055) (lf 14093918290) (lf 1958055) (lf 1958055))) (node (node (lf 113261375897743) (lf 3457359) (lf 8781596032871411892274) (lf 113261375897743)) (node (lf 1482805) (lf 8043618169236979400728) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 9372062994310682837068) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 9002758780282980319240) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972865490711134344) (lf 3473785) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064487963) (lf 8043537107742221467678) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631447) (lf 891801246435426318) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979483) (lf 1071934784022609934) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 1080950779504255006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056831) (lf 9371846801737359360040) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 1157552658589745188) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 115455969345556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 109962438246537) (lf 3195179) (lf 9076545771971115532324) (lf 109962438246537)) (node (lf 103365905588388) (lf 6862963493724590800912) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928551661581) (lf 7896107283534492270646) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145129) (lf 1157555960211685458) (lf 16175145129) (lf 16175145129))) (node (node (lf 7674566190327676371080) (lf 3440987) (lf 115462009143366) (lf 7674566190327676371080)) (node (lf 846777897163571364) (lf 8043492070646436053020) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972369477) (lf 9298276037806919712880) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 8560235080896750436360) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404368998033204142090) (lf 3441023) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9224227824150620029082) (lf 8043591150937750011934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 141298384551956) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663316666) (lf 801725399422943252) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99517413531813) (lf 819750794189783086) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 8855247897879028072492) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 141298385125414) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 90170020102166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9887652997286160605194) (lf 3391797) (lf 7231925408891845099558) (lf 9887652997286160605194)) (node (lf 1071953480082833550) (lf 9372080975723843518480) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232104501263) (lf 9372062982216054931510) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792478765) (lf 1157559260625666158) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1243039678521868309) (lf 3342691) (lf 127557442535506) (lf 1243039678521868309)) (node (lf 65424633159703) (lf 6862999529118679597084) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 1157533965012746248) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 107761535320076) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237020685) (lf 756688304778575896) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107373) (lf 9297996769550045495326) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1157522970835828758) (lf 16711885001) (lf 16711885001)) (node (lf 139104664395965) (lf 1071946878649925652) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241189) (lf 954865381221621818) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561924391109) (lf 8855392013067104190508) (lf 116561924391109) (lf 116561924391109)) (node (lf 778329) (lf 141299190431794) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 115458787917846) (lf 3178773) (lf 3178773)))) (node (node (node (lf 43433863553039) (lf 3162439) (lf 9076870032243798425638) (lf 43433863553039)) (node (lf 11879702673) (lf 9371657641756916432920) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 7231763262812585050120) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171548823) (lf 3482023) (lf 135255903092846) (lf 118208171548823)) (node (lf 3825639449) (lf 8043681221830785957916) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 1157515273583230988) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 90169483231246) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52231030431771) (lf 927827290380328988) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9372026940224896368670) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1125988427595989014) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099734106334) (lf 13153894420) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447385737) (lf 1117005965339246659) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 1157560357318737988) (lf 2105565) (lf 2105565)) (node (lf 3277083) (lf 7748371185964799000602) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 40134926016521) (lf 3162407) (lf 134150754304026) (lf 40134926016521)) (node (lf 1342130966965354506) (lf 7895891089861657165840) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 114912455598217) (lf 9372080992216517935150) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365787725990) (lf 17248878696) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 26939175837705) (lf 3227987) (lf 108864805060676) (lf 26939175837705)) (node (lf 64324987412517) (lf 9371909843336049639448) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 9371909873022863589454) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991998988336) (lf 801715507710803976) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 7527046288075924013086) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068487) (lf 1044923633766301710) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 801723200399654932) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 819747495654899752) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 9372062974519473537064) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 1157522971909570598) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 1108013059601661972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3326251) (lf 108862657576996) (lf 1812045835)) (node (lf 3288719399) (lf 8043555114444149587984) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 9371864823832450269238) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 1071984265468428392) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269911) (lf 3375457) (lf 134153707094086) (lf 1269911)) (node (lf 1098981675319574692) (lf 9371657643955939688476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135158341) (lf 88520216551438) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955171892) (lf 8559928838321111941132) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 102815008792731) (lf 684626312694005776) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 8043600158137004769310) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 2105364) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 945840589646282772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368103) (lf 1080959575597277230) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 9371765739143089799212) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 1157559255793827878) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 9076536757075279380502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 95118293082253) (lf 3350935) (lf 891803992932794406) (lf 95118293082253)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407095822) (lf 8043699252721969889338) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129722466349) (lf 1157562559160598638) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 3260777) (lf 135254024044626) (lf 30238650343447)) (node (lf 135802505322675) (lf 7896026204447548293148) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 1044923633363648520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684412239320891446) (lf 9396125708) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127663781805736280076) (lf 837753098071392280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 8043699237328807100446) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978131) (lf 10067386390) (lf 67626206978131) (lf 67626206978131)) (node (lf 2089087) (lf 11140382740) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 1135009369000796218) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 9372026947921477763116) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 1157562555134066738) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 134150485868566) (lf 3326229) (lf 3326229)))) (node (node (node (lf 43433863667727) (lf 3293511) (lf 108863597101106) (lf 43433863667727)) (node (lf 16174686381) (lf 7527046284777389129752) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 9372026955618059157562) (lf 5436465169) (lf 5436465169)) (node (lf 13503584177088541573198) (lf 801715503818244104) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14429905047) (lf 3228021) (lf 137455463252086) (lf 14429905047)) (node (lf 8120639513) (lf 8043708243428550230044) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 1157552656979132428) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 107761669537806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664234464075638292494) (lf 1080949679992627228) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325103) (lf 7600842277067709333544) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 882790198017556506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881518900173848766) (lf 13288128532) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118005452542083208) (lf 981902372551442499) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 9150485876150976970798) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 17248600134) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 6567788572444494970906) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1188989886728896521) (lf 3309863) (lf 945840591391571994) (lf 1188989886728896521)) (node (lf 7315234853) (lf 7895909104260166680592) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 9371864822732938641460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 17248927854) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072140) (lf 3391829) (lf 115461874925636) (lf 82209907429036952849072140)) (node (lf 93091568025198314593337380) (lf 6346391615862070296604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1522266157712302146) (lf 9372026969911710318676) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153054011731804336) (lf 891787500258377736) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 32437539397643) (lf 3391869) (lf 32437539397643) (lf 32437539397643)) (node (lf 67623924949019) (lf 6862972508620426952734) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571270) (lf 1098966829294845966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 67627146502203) (lf 1044917583901540372) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319069) (lf 1116985074618228776) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 6715425585324827770924) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 11141390374) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 6051225692985136201750) (lf 3326211) (lf 3326211)))) (node (node (node (lf 221195) (lf 3359023) (lf 115459727441956) (lf 221195)) (node (lf 7449468943) (lf 7895990169053459496976) (lf 7449468943) (lf 7449468943)) (node (lf 114362968211596) (lf 8043744286519220420662) (lf 114362968211596) (lf 114362968211596)) (node (lf 7449976939) (lf 1157560359734657128) (lf 7449976939) (lf 7449976939))) (node (node (lf 1728667) (lf 3490145) (lf 8781596043866528170054) (lf 1728667)) (node (lf 65424767508519) (lf 6862963500321660567580) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 1157502079175065608) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664330421) (lf 82472767504396) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14698373275) (lf 810727102260609040) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 7379535385880762466334) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 17247862804) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 1125984577425457172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 161631833489447) (lf 1080962874132160564) (lf 161631833489447) (lf 161631833489447)) (node (lf 680003) (lf 9297996777246626889772) (lf 680003) (lf 680003)) (node (lf 14967070879) (lf 882803392157089842) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 97866601611286) (lf 3244303) (lf 3244303)))) (node (node (node (lf 94568470151309) (lf 3473729) (lf 11140956198) (lf 94568470151309)) (node (lf 3288703017) (lf 6198817661073102192664) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 8855364999165921312826) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749316948012) (lf 1157562559563251828) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1252030385236410391) (lf 3342701) (lf 134155988795496) (lf 1252030385236410391)) (node (lf 9076653869361651925142) (lf 7600896313666168111132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854716100) (lf 1157559253780561928) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775308983) (lf 137448349712396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615939724) (lf 981868287690825752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 8043735266125826129950) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905947) (lf 1157552657650221078) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634747998) (lf 1107976775717404692) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 97318121824421) (lf 1135017065582231619) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468216364308684866) (lf 7600878309163263246382) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 106390194915959185433296928) (lf 13154394180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293463) (lf 945838392368316438) (lf 3293463) (lf 3293463)))) (node (node (node (lf 96217938927759) (lf 3490121) (lf 115460666966066) (lf 96217938927759)) (node (lf 1466419) (lf 6715425574329711493144) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 9371864833728054919240) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 6124994647185017716744) (lf 17114734831) (lf 17114734831))) (node (node (lf 13745439023113) (lf 3211639) (lf 1108000964973789266) (lf 13745439023113)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151126) (lf 1157562552583929868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 115458251046926) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421577519247) (lf 783713201077731358) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292319) (lf 9371729708147047514152) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 17248239642) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 14093533204) (lf 1056889) (lf 1056889))) (node (node (lf 3154485259) (lf 1144031961552699459) (lf 3154485259) (lf 3154485259)) (node (lf 57729259970569) (lf 8043708253324154880046) (lf 57729259970569) (lf 57729259970569)) (node (lf 876611) (lf 141300532609094) (lf 876611) (lf 876611)) (node (lf 3359007) (lf 97866870046746) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 110512261177481) (lf 3457321) (lf 9076870025646728658970) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 6862900443329807499280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 7896044233139708969014) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 17248993398) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015053) (lf 3424599) (lf 134153572876356) (lf 97316511015053)) (node (lf 103915996995749) (lf 6862900449926877265948) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698586323) (lf 9372026971011221946454) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 130851011411976) (lf 2007157) (lf 2007157))) (node (node (lf 50029859659787) (lf 3539325) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001528610971) (lf 8855220868584682405918) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061472918) (lf 141297310679060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204713140443) (lf 1107967979624251412) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 29140078370853) (lf 963864884029186092) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 7600869300864496861228) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 1044926379994693665) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 693636813235109910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 3227955) (lf 134151425392676) (lf 24740957921293)) (node (lf 105015105872015) (lf 7600977371862391160848) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 9371909859828724056118) (lf 1695823) (lf 1695823)) (node (lf 909419) (lf 141303619682412) (lf 909419) (lf 909419))) (node (node (lf 46731190542357) (lf 3195235) (lf 1126008766681940038) (lf 46731190542357)) (node (lf 65424633258023) (lf 9297933718055750565916) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 141296371138568) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908508340) (lf 90169349013516) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 33537051025429) (lf 1116971880478695440) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 7896044219945569435678) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 141303753916436) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 11006148628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282306727) (lf 963870381587324982) (lf 12282306727) (lf 12282306727)) (node (lf 1459212463588810818) (lf 9150485875051465343020) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587343) (lf 11946434610) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 882787997585014806) (lf 3440913) (lf 3440913)))) (node (node (node (lf 918828892453732493) (lf 3178821) (lf 137450094542886) (lf 918828892453732493)) (node (lf 7583703081) (lf 7600770210677578252312) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416623758) (lf 8043744288718243676218) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574827) (lf 76974940848136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671562903) (lf 3342703) (lf 16375513196) (lf 10671562903)) (node (lf 3825655861) (lf 8855274910680699322396) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 1157503178955145228) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 9529622542) (lf 16577650871) (lf 16577650871))) (node (node (lf 34636696870935) (lf 1143997876692082712) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 8855419026968287068190) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 1157555956185153558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711701987074490430) (lf 945853783786012692) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402121) (lf 1144026463994478659) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 7600896323561772761134) (lf 13893181639) (lf 13893181639)) (node (lf 2105567) (lf 141300398391364) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 9076870023447705403414) (lf 3473689) (lf 3473689)))) (node (node (node (lf 95668115996815) (lf 3457357) (lf 134152364916786) (lf 95668115996815)) (node (lf 168229171806259) (lf 7896026202248525037592) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448521) (lf 9371873843126332932172) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 6125057697579801018376) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210772) (lf 3375481) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 725164211931660302) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 134149948997646) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122608365592719) (lf 927828389891956766) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 9150404808059149271080) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 747687708901818404) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 16375513108) (lf 2105593) (lf 2105593))) (node (node (lf 7181017099) (lf 1135039055815114819) (lf 7181017099) (lf 7181017099)) (node (lf 99135754527527676485877768) (lf 9371873826633658515502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908935) (lf 1126008769299300422) (lf 1908935) (lf 1908935)) (node (lf 3490079) (lf 8560172040397571784730) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1122313) (lf 3260709) (lf 127553684439066) (lf 1122313)) (node (lf 1342104577880981514) (lf 5756068777307456864272) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 110514274869385) (lf 9150666020136072118318) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023623) (lf 17248698450) (lf 2023623) (lf 2023623))) (node (node (lf 1187857) (lf 3539279) (lf 1044932977333436466) (lf 1187857)) (node (lf 31339638579221) (lf 9371864807339775852568) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 9372081008709192351820) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788145326) (lf 7305712368694143107080) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 972878685320454294) (lf 3506553) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124059) (lf 6420241643651337650206) (lf 4094124059) (lf 4094124059)) (node (lf 135804116164807) (lf 10805690382) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 693636807732150292) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843072142) (lf 1116979577060089886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 9371864816135868874792) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 141298250907684) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 1071972167417741332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109962438312073) (lf 3244331) (lf 7305712384087305895972) (lf 109962438312073)) (node (lf 103365905588364) (lf 7379472327789397770256) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249052440094493409292) (lf 8855337975369133785142) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16712016073) (lf 1108000967859552338) (lf 16712016073) (lf 16712016073))) (node (node (lf 7674638256168252850316) (lf 3490139) (lf 127556637229126) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 8855148809891132719132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 9372063014101892137072) (lf 48933972369429) (lf 48933972369429)) (node (lf 1675407239156768852) (lf 9002956938666584981512) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404369013426366930954) (lf 3473791) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1126004373065261210) (lf 6863008537417445982238) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 141300398063636) (lf 8120901719) (lf 8120901719)) (node (lf 138555311210682) (lf 882790193923571732) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 11544101029) (lf 918829986596020270) (lf 11544101029) (lf 11544101029)) (node (lf 2105529) (lf 9150395803058917769260) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 1071947981584711718) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 7748371183765775745046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9887797112474236461066) (lf 3424565) (lf 97867675353126) (lf 9887797112474236461066)) (node (lf 1071961176731410574) (lf 5829873772398985314328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197523471) (lf 9372080996614564446262) (lf 61028197523471) (lf 61028197523471)) (node (lf 59930564993069) (lf 1108016361022341230) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1243039680132481045) (lf 3178857) (lf 14093746258) (lf 1243039680132481045)) (node (lf 93696104730989123407855638) (lf 8043591149838238384156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 10805641224) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 108861046964236) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51131384569877) (lf 783709902542848024) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 9371783745845017919518) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 1157533965952270358) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975708) (lf 1107975676205760532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 26940786663433) (lf 981886979388497978) (lf 26940786663433) (lf 26940786663433)) (node (lf 13691846853) (lf 8855419034664868462636) (lf 13691846853) (lf 13691846853)) (node (lf 778321) (lf 1157555958064201778) (lf 778321) (lf 778321)) (node (lf 3227925) (lf 127553416003606) (lf 3227925) (lf 3227925)))) (node (node (node (lf 25840603750411) (lf 3211591) (lf 107764085456946) (lf 25840603750411)) (node (lf 16174686383) (lf 6715371531134182948888) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 9298140900131284402234) (lf 5436465229) (lf 5436465229)) (node (lf 69826438324271) (lf 693629111150739464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782161559) (lf 3506545) (lf 137454926381166) (lf 118209782161559)) (node (lf 8120639541) (lf 7600977378459460927516) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 747686058225090572) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 91268994875406) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 34636696838159) (lf 954848888547205148) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 1157562553255018518) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099734106302) (lf 945863679390810132) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6789194545579406164104) (lf 1135020364117164099) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 9371783754641110941742) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 13288128545) (lf 1810593) (lf 1810593)) (node (lf 3293467) (lf 8560027925209495666714) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 40134926082057) (lf 3211559) (lf 135250265948186) (lf 40134926082057)) (node (lf 1342130966965370890) (lf 5829873768000938803216) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 128107668906181) (lf 7896026217641687826484) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1319020) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3277139) (lf 891820485607211076) (lf 44531361882121)) (node (lf 64324987412501) (lf 9372026936926361485336) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 9372026966613175435342) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 107761266884616) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 17044376608779) (lf 3244411) (lf 17044376608779) (lf 17044376608779)) (node (lf 67624193450011) (lf 7600833264370896437278) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976533143) (lf 1157552657113350158) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243630683) (lf 882787994900283412) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 270361) (lf 900812289283219496) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9372080988917983051816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 891803996489564198) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 1126027458379579412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 3375405) (lf 7748524313849688014884) (lf 106507)) (node (lf 4228243495) (lf 8855211853688846254096) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 7896134305132256542774) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 1157555961688080488) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1466519) (lf 3408225) (lf 135253218738246) (lf 1466519)) (node (lf 1098981675520925860) (lf 6862945485923151052828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 10805583892) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 693631310173995020) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194837147) (lf 702640711203520528) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 8855256897381701435422) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 115457378631700) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 1044919782924828692) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 30239724216359) (lf 1116988373153112110) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 7379535393577343860780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 1157560355305472038) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 91269531746326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112710479126669) (lf 3375425) (lf 9224263840848648126502) (lf 112710479126669)) (node (lf 3288719401) (lf 7526974227183351070744) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 9298077849736501100602) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 1108019659557224564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 3342697) (lf 137453047332946) (lf 47830836387863)) (node (lf 135801968418967) (lf 8043600157037493141532) (lf 135801968418967) (lf 135801968418967)) (node (lf 990910679573217476) (lf 1157552656710696968) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537855774774) (lf 130851279847436) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736230924) (lf 927825091357073432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9371864810638310735902) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 17248206870) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243729007) (lf 1044926379994693652) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727649128457) (lf 963880277192015939) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834058006599) (lf 9372080991117006307372) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056861) (lf 1157533969039278148) (lf 1056861) (lf 1056861)) (node (lf 3162391) (lf 135249997512726) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9961448981879765196810) (lf 3342663) (lf 7748524321546269409330) (lf 9961448981879765196810)) (node (lf 11879653521) (lf 7822194189957278826520) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 9298276008120105762874) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541573166) (lf 891787497707831304) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 118209782210711) (lf 3277173) (lf 8781695129655400267858) (lf 118209782210711)) (node (lf 12416639157) (lf 8043735265026314502172) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 141296640294924) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 882783599538503694) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550798358) (lf 1116978477548462108) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 7895990182247599030312) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051418) (lf 10335035418) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105473) (lf 945864778902454292) (lf 2105473) (lf 2105473))) (node (node (lf 8560118009301034123400) (lf 1080981565829988419) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120453641) (lf 9371864819434403758126) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105553) (lf 1157540566243360838) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 91269800181786) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1188989886728962057) (lf 3326247) (lf 9076843004048964386842) (lf 1188989886728962057)) (node (lf 7315365933) (lf 8043483056850111528976) (lf 7315365933) (lf 7315365933)) (node (lf 7969930299079227113608) (lf 9372026952319524274228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 16375881844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072136) (lf 3424597) (lf 127556503011396) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 6420178592157042720796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157846519874) (lf 9372081013107238862932) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1153054011731607728) (lf 115457848393736) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 50029725442059) (lf 3416479) (lf 50029725442059) (lf 50029725442059)) (node (lf 8254873627) (lf 7600842271570151194654) (lf 8254873627) (lf 8254873627)) (node (lf 8191327264458147414166) (lf 1157559254183215118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946306041455445884986) (lf 82470620020756) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1319065) (lf 1144006672785104936) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 6862999537914772619308) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 11141128230) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3506479) (lf 127554355527716) (lf 1155085)) (node (lf 61026049777679) (lf 8855220860888101011472) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960239378572) (lf 8855401025763917086774) (lf 120960239378572) (lf 120960239378572)) (node (lf 8255283307) (lf 1126027460996972648) (lf 8255283307) (lf 8255283307))) (node (node (lf 1728691) (lf 3514795) (lf 9076743949046417866822) (lf 1728691)) (node (lf 34638307680295) (lf 7527046286976412385308) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995510293) (lf 725157614459142152) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555110105300) (lf 8781325796003048243212) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 981886983952629915) (lf 927820693310562320) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 7527109338470707314718) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 141303216979988) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 747687700647411732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 161631833538599) (lf 1116991671687995444) (lf 161631833538599) (lf 161631833538599)) (node (lf 1613893) (lf 7896107278036934131756) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 891810593559330866) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112160656195725) (lf 3506497) (lf 130853024677926) (lf 112160656195725)) (node (lf 3288702993) (lf 6420178589958019465240) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 9298086856935755857978) (lf 131406606491791) (lf 131406606491791)) (node (lf 110016824881924623630434348) (lf 1126035157578367094) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1252047977422454807) (lf 3211631) (lf 135255500439656) (lf 1252047977422454807)) (node (lf 9076626847213796245654) (lf 7822257242551085383708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1125988426656464904) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 1125976880844734476) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282853224588) (lf 1080947480969371672) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195803) (lf 88520753250326) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634747966) (lf 882803388063301652) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101716168335525) (lf 1080976068271767619) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762355195970) (lf 7896026214343152943150) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827037) (lf 17248583748) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 9002956946363166375958) (lf 3326231) (lf 3326231)))) (node (node (node (lf 113810124972175) (lf 3539273) (lf 127555295051826) (lf 113810124972175)) (node (lf 32439284441139) (lf 7896017195049270280216) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 9372026963314640552008) (lf 5436416017) (lf 5436416017)) (node (lf 16175194319) (lf 82472499068936) (lf 16175194319) (lf 16175194319))) (node (node (lf 31337759301653) (lf 3252619) (lf 9076870056433054236754) (lf 31337759301653)) (node (lf 12416622761) (lf 9298140883638609985564) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215052822) (lf 88520215658510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 127552879132686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122606218076311) (lf 810734798842003486) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 1157552657918656538) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 15570108436) (lf 1056881) (lf 1056881))) (node (node (lf 7181033517) (lf 1080983764853276739) (lf 7181033517) (lf 7181033517)) (node (lf 57729796874249) (lf 8855364992568851546158) (lf 57729796874249) (lf 57729796874249)) (node (lf 23757406274) (lf 1157555959406379078) (lf 23757406274) (lf 23757406274)) (node (lf 3408159) (lf 8560090975604278968346) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 110512261243017) (lf 3506473) (lf 9224480007033692536858) (lf 110512261243017)) (node (lf 97318390243469) (lf 7526983229984559317008) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 8043618185729653817398) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621361843598065704) (lf 17249026170) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114908697059465) (lf 3539287) (lf 135253084520516) (lf 114908697059465)) (node (lf 134702322573477) (lf 7526983236581629083676) (lf 134702322573477) (lf 134702322573477)) (node (lf 14698602707) (lf 9372081014206750490710) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867093) (lf 134149546344456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001260109979) (lf 6715425577628246376478) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076798001593970114710) (lf 84664610144276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067032763) (lf 1125982378402168852) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 160531650773029) (lf 1080958476085649452) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548449) (lf 7822230229749414133804) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 1044926383820439590) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 8781343815899115896854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 3277107) (lf 135250937036836) (lf 42333143965709)) (node (lf 131403384938639) (lf 7896125277042280857616) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 9371927874227233570870) (lf 61028331806791) (lf 61028331806791)) (node (lf 1007723) (lf 141303753916524) (lf 1007723) (lf 1007723))) (node (node (lf 46732801155093) (lf 3228003) (lf 9003083073541012045894) (lf 46732801155093)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 738678858701897736) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982617780) (lf 91268860657676) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 51129237069845) (lf 1134986279256612880) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 8043618172535514284062) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1157509776696098838) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 945846087204503572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100067236446375) (lf 1080963973643788342) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463857246274) (lf 7600977387255553949740) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14966972575) (lf 17248436274) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 9002893895968383074326) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1171471) (lf 3260741) (lf 8560235097389424853030) (lf 1171471)) (node (lf 7583703057) (lf 7895918115857467949080) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200782) (lf 9298122885732774887482) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129856929871) (lf 7748263089678137262088) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282175639) (lf 3408241) (lf 16509747308) (lf 12282175639)) (node (lf 3825655833) (lf 9150422815860589019164) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470535) (lf 141296639574028) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144050661371592886) (lf 82472901722126) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915351) (lf 711654507528044572) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 9150566932148176764958) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770185242) (lf 1098966829831716886) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204578889967) (lf 1044932977064558612) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 97318121808009) (lf 954876376337989699) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430052551) (lf 8043618181331607306286) (lf 14430052551) (lf 14430052551)) (node (lf 1826977) (lf 1098986069875916868) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 9076897045045469675542) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113260302041231) (lf 3539277) (lf 135251876560946) (lf 113260302041231)) (node (lf 102816619602099) (lf 8855256894083166552088) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 9371900864724097204300) (lf 16174948559) (lf 16174948559)) (node (lf 17114718415) (lf 90169080578056) (lf 17114718415) (lf 17114718415))) (node (node (lf 84628054252200188107210760) (lf 3408249) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 6715371534432717832222) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 1157515273717448718) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 135249460641806) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7010483411371519295630) (lf 954849988058832926) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516157) (lf 9371765736944066543656) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1157516374705487908) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 16509747220) (lf 2105585) (lf 2105585))) (node (node (lf 3959808011) (lf 1144046255204073539) (lf 3959808011) (lf 3959808011)) (node (lf 99135754527527676485861384) (lf 8855401021365870575662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908903) (lf 1157562556476244038) (lf 1908903) (lf 1908903)) (node (lf 3522847) (lf 882790196608270362) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 22541666230281) (lf 3309861) (lf 10335649818) (lf 22541666230281)) (node (lf 1342130966965370924) (lf 6346364587667236257808) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128106595147913) (lf 9372026949020989390894) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023591) (lf 15570575464) (lf 2023591) (lf 2023591))) (node (node (lf 9346855575561) (lf 3162451) (lf 1071954575231909938) (lf 9346855575561)) (node (lf 33538661834773) (lf 7896134288639582126104) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948553) (lf 8855401038958056620110) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 97865662087176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624059232283) (lf 6641602572536254922782) (lf 67624059232283) (lf 67624059232283)) (node (lf 118211661586583) (lf 17248141326) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732002907) (lf 738672804676943892) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1318945) (lf 1134993975838007326) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 7896134297435675148328) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 1157559255659610148) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 1108000964973576212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652559497) (lf 3260715) (lf 97867541135396) (lf 900812294652559497)) (node (lf 846773498580074636) (lf 7600833256674315042832) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249124504285802504204) (lf 9150485880549023481910) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16712016041) (lf 1157560358258262098) (lf 16712016041) (lf 16712016041))) (node (node (lf 7674638256168252850312) (lf 3539291) (lf 13288439878) (lf 7674638256168252850312)) (node (lf 1098981675520925874) (lf 9150296715071022415900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995625029) (lf 9372081028500401651824) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407239156768820) (lf 9076743914961557405704) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404369013426501148682) (lf 3506559) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1126003273486450842) (lf 7379517371482252951582) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401625) (lf 141300532297748) (lf 5973401625) (lf 5973401625)) (node (lf 139654822838458) (lf 891797393312530452) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 12080971941) (lf 927837185984978990) (lf 12080971941) (lf 12080971941)) (node (lf 1450145) (lf 9371756731943835041836) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 1157555957258895398) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 738672809508896790) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9887797121270329483274) (lf 3359031) (lf 107763280150566) (lf 9887797121270329483274)) (node (lf 8781505959783715618958) (lf 6346382606463792283672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407095878) (lf 8043681238323460374586) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 68727060930637) (lf 1157560360137310318) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039680132513813) (lf 3211625) (lf 130855977467986) (lf 1243039680132513813)) (node (lf 93696104730989123407757334) (lf 9371756723147742019612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 9127862280) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 115458116829196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85835946946058649289785356) (lf 810731500307120152) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 7896107270340352737310) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 10066599958) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 1125990074983677972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727112241161) (lf 1080966172667043898) (lf 57727112241161) (lf 57727112241161)) (node (lf 14228717765) (lf 9298140892434703007788) (lf 14228717765) (lf 14228717765)) (node (lf 1056863) (lf 1157559256599134258) (lf 1056863) (lf 1056863)) (node (lf 3277077) (lf 10067214358) (lf 3277077) (lf 3277077)))) (node (node (node (lf 43432789794827) (lf 3227975) (lf 7748515314347014651954) (lf 43432789794827)) (node (lf 11879686313) (lf 7895963151853741735960) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 9371927876426256826426) (lf 5436465225) (lf 5436465225)) (node (lf 61030076637231) (lf 738665108095533064) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12282224791) (lf 3539313) (lf 135256305746036) (lf 12282224791)) (node (lf 3825541145) (lf 8043699236229295472668) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 882782501436162060) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943288) (lf 7231925395697705566222) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882882575) (lf 963856087936163868) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 6641602578033813061672) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051474) (lf 1157516374034399258) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099733975230) (lf 107759387836436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8560118009301034123428) (lf 1117009263874179139) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166964805) (lf 7896107279136445759534) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 13288874054) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 738675008532152346) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1188972293469110281) (lf 3227943) (lf 137449289236506) (lf 1188972293469110281)) (node (lf 1417261) (lf 6862891436130552741904) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 9371765743541136310324) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 2105452) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44533509398537) (lf 3293523) (lf 8781541999571487998020) (lf 44533509398537)) (node (lf 64325255864341) (lf 9372080980121890029592) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033618231379) (lf 9372081009808703979598) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 108860778528776) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673631771) (lf 3277179) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840795) (lf 8043555122140730982430) (lf 3959840795) (lf 3959840795)) (node (lf 135804653068439) (lf 1071945231530573838) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827243630651) (lf 10066509844) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 270353) (lf 927833887450095656) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 6641611587432091074604) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1157533967026012198) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 1108016358136594452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812062219) (lf 3391789) (lf 8560181053094384680996) (lf 1812062219)) (node (lf 3154436111) (lf 9150359758868735950864) (lf 3154436111) (lf 3154436111)) (node (lf 120960239378628) (lf 9371873831031705026614) (lf 120960239378628) (lf 120960239378628)) (node (lf 136904835670185) (lf 1157559260223012968) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1728663) (lf 3440993) (lf 137452242026566) (lf 1728663)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 141302814277665) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 882782497342128140) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12550643867) (lf 711647910458277904) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 9150404802561591132190) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 141301337702420) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019261) (lf 1071941381091704852) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1324087980348211239) (lf 1135002771931029550) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 565315) (lf 8043618180232095678508) (lf 565315) (lf 565315)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3244301) (lf 8781397859094644441110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112711552868493) (lf 3408193) (lf 115459861659686) (lf 112711552868493)) (node (lf 3288719377) (lf 7895909108658213191704) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 9371864826031473524794) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314408012) (lf 1157560360539963508) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 47832447000599) (lf 3178861) (lf 15570141288) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 9371765730346996776988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 141296371859464) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672215) (lf 134149814779916) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 990879889489084556) (lf 954846689523949592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12684992669) (lf 7896134291938117009438) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 1157540563022135318) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663423) (lf 1071947978161569812) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 89464347826477860678582280) (lf 1080973869248479299) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12027664488512367419458) (lf 7600869301964008489006) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729169) (lf 13153894433) (lf 729169) (lf 729169)) (node (lf 3211543) (lf 137449020801046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9961593105863934074890) (lf 3424585) (lf 891810590002561074) (lf 9961593105863934074890)) (node (lf 16174686377) (lf 7600842268271616311320) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 9372062984415078187066) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666798638) (lf 9126969352) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 963870386419859607) (lf 3309941) (lf 9076843034835289964626) (lf 963870386419859607)) (node (lf 12416639145) (lf 8043744272225569259548) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151174) (lf 1157559254048997388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 108861181181966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614550798350) (lf 1134992876326379548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325179) (lf 8855220874082240544808) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 10805788698) (lf 1810525) (lf 1810525)) (node (lf 1056895) (lf 108858899480596) (lf 1056895) (lf 1056895))) (node (node (lf 8560118009301034107016) (lf 1117010363385823299) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166964745) (lf 7822347324439237607470) (lf 48933166964745) (lf 48933166964745)) (node (lf 1712289) (lf 1157552660871446598) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 8560036932408750424090) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 92919001391241) (lf 3408169) (lf 1071941381092376602) (lf 92919001391241)) (node (lf 7315234829) (lf 9371648630159615164432) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769480) (lf 9372080995515052818484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 17248977012) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849055752) (lf 3539285) (lf 13154222148) (lf 82209907429036952849055752)) (node (lf 101716973740197) (lf 6641539521041959993372) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 9298140915524447191126) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464106941382832) (lf 127552476479496) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 7895990176750040891422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 1107974028549603342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946297033705294348346) (lf 1071939182068416532) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319057) (lf 810742495423397932) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 7379508371979579588652) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 17248337958) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 84672461881366) (lf 3416479) (lf 3416479)))) (node (node (node (lf 15944059559947) (lf 3162419) (lf 11006738468) (lf 15944059559947)) (node (lf 61027123585039) (lf 9371765723749927010320) (lf 61027123585039) (lf 61027123585039)) (node (lf 120960037978252) (lf 9150548930943806783542) (lf 120960037978252) (lf 120960037978252)) (node (lf 893035) (lf 1157562558757945448) (lf 893035) (lf 893035))) (node (node (lf 115460667555990) (lf 3539297) (lf 1071965570348187718) (lf 115460667555990)) (node (lf 34638307680279) (lf 7600833263271384809500) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327672045589) (lf 1157503178686709768) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105268) (lf 9076473701182937939980) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1286173) (lf 954842291477438480) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7600896314765679738910) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 141303619682324) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 801730896981164052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100617059377319) (lf 837769590745808950) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 8043681230626878980140) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 11945787425) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 107762206408726) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112161729937549) (lf 3522881) (lf 134151559610406) (lf 112161729937549)) (node (lf 7583703085) (lf 6641539518842936737816) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065200838) (lf 9371873833230728282170) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13429788191944845393964) (lf 1157562559697469558) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1252047979033067543) (lf 3244399) (lf 137454523727976) (lf 1252047979033067543)) (node (lf 9076653869361651826838) (lf 7896044218846057807900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 1157562552315494408) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783927) (lf 693632409685622798) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 1116976278525206552) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8855401012569777553438) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 141297311383574) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 891810587452260372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 92919941079177) (lf 1117004865827602499) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757849154) (lf 9150404811357684154414) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827033) (lf 1044942874347372612) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 9076843001849941131286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 113811198713999) (lf 3391821) (lf 11946262578) (lf 113811198713999)) (node (lf 168228903354419) (lf 6863008534118911098904) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965201) (lf 9372062992111659581512) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 6125012661583527231496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 48929945346069) (lf 3277175) (lf 9076870068527682142312) (lf 48929945346069)) (node (lf 12416622745) (lf 9371927859933582409756) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 141296773791758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360920) (lf 9530343438) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122606218076303) (lf 819741998096760862) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 7896026211044618059816) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1157560354500165658) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 884756) (lf 2105599) (lf 2105599))) (node (node (lf 3959791627) (lf 1135026961187029059) (lf 3959791627) (lf 3959791627)) (node (lf 57730333745161) (lf 9150512897748741242926) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958121) (lf 1107994370789785670) (lf 1958121) (lf 1958121)) (node (lf 3440927) (lf 7305793443383040573466) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 92369178460297) (lf 3522857) (lf 91270471270436) (lf 92369178460297)) (node (lf 103915460010125) (lf 8043492064049366286352) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 9297996782744185028662) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712081641) (lf 1157552661676752978) (lf 16712081641) (lf 16712081641))) (node (node (lf 114908697043081) (lf 3359067) (lf 137452107808836) (lf 114908697043081)) (node (lf 134702591025317) (lf 7600770212876601507868) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 9372026973210245202010) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867061) (lf 135249057988616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738707979) (lf 3383707) (lf 50031738707979) (lf 50031738707979)) (node (lf 855787295844221082) (lf 6862999530218191224862) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777753) (lf 84671052595220) (lf 1777753) (lf 1777753)) (node (lf 139654890217690) (lf 738675003700232212) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 160532187643941) (lf 1116987273641484332) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105533) (lf 7896017206044386557996) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 1044926381672955942) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 9076491721079005593622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 3309875) (lf 8560235096289913225252) (lf 42334217707533)) (node (lf 855780697969049742) (lf 9371864802941729341456) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 9150666024534118629430) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930667) (lf 137449758998636) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3260771) (lf 9224444002425929318470) (lf 46732801187861)) (node (lf 34638307581975) (lf 6862972507520915324956) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 747686057956655112) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7305712370893166362636) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 702645109250031640) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 8855274911780210950174) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1157515274254319638) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 1044925280483049492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1384489) (lf 1116992771199623222) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9371864818334892130348) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 1044932980890206258) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 108861718052886) (lf 3490065) (lf 3490065)))) (node (node (node (lf 25840603766799) (lf 3293509) (lf 9076743931454231822374) (lf 25840603766799)) (node (lf 11879702701) (lf 8043492068447412797464) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 9371909862027747311674) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 8559919828922833928200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429659287) (lf 3441009) (lf 16778215532) (lf 14429659287)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 725164211797442572) (lf 65427317907539) (lf 65427317907539)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 783712101566103580) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 9298140884738121613342) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 1157559254720086038) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889919) (lf 1098976173398310932) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 101716168319113) (lf 981897974504865859) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430101703) (lf 8855274920576303972398) (lf 14430101703) (lf 14430101703)) (node (lf 1810649) (lf 1157559257807093828) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 6125057707475405668378) (lf 3522841) (lf 3522841)))) (node (node (node (lf 113261375783055) (lf 3359055) (lf 137450899849266) (lf 113261375783055)) (node (lf 12282405043) (lf 9150404799263056248856) (lf 12282405043) (lf 12282405043)) (node (lf 14027448465) (lf 9371927886321861476428) (lf 14027448465) (lf 14027448465)) (node (lf 17114718383) (lf 6567788562548890320904) (lf 17114718383) (lf 17114718383))) (node (node (lf 84628054252200188107194376) (lf 3424633) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 747686058359308302) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 137448483930126) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 963857187447791646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516153) (lf 8043618178033072422952) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 11007172644) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 16778215444) (lf 3162371) (lf 3162371))) (node (node (lf 7181131823) (lf 1135043453861691459) (lf 7181131823) (lf 7181131823)) (node (lf 114912455614661) (lf 9150548926545760272430) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023663) (lf 14093533217) (lf 2023663) (lf 2023663)) (node (lf 3178789) (lf 108861986488346) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66471781d10d7a068c5be5237806a013c51b818f246d1a263bb877b18861df46208779188a1db46678e29080e104491f868911be1e6447f9243248230c434e852b0dd949063bb877b1886333c9218e29080e10446ed8df307c6270425092410a4a0f541dd9245a25a218a921c2e905d62df400e8a80a483333c714840708221ddc3be8c41247e1a2446f879911fe1dec621876d0bd2178c3768c2f8d36134a344c7770efa31043b685ed0bc6176c347868908de11a423b8659185630bc51b84390132117a91fc25b04ba2df400d8a36a47b17a41d583a5021148ee3bb877d18821de462283bf1856191c66784111c5148e612e923788ee025a91ac3bf099948ce12e84770d1d48c6567805102a920963bb877b18861de462285e90bc61a6c34e8824a45f0cfc2c186ed0e7623f4916c915122548ae9138a37000e48a60848a80a44f17b41d583a9009e02a2912c80710bf22a442f521fa43e303a911c659048948863bc8777188a1dec6218c310d3a385a90fc1a3055948763cf87dea437068c1514d3b9a761b84698485b8bea216c90cc9091171485e67682111b0948562f183ab073e0552909c39f072e20ac1914e399c7208c46d1488d892a1e2e001888d11b21e2a009c0132423202c3d1c9090f45483e8b581b4a41b1de43bb871f0aca20aa432c81510ca0f52905c291034148263bb85bb0be1481e2bb859924012aee13381a303c92ace5598333065e2aea559cab3067a2b7a902c7730a4a16642e95203871a1bac8ed8850a3e712048f952019a4605328ffc5db08b147f61cb85db030547ee0c98150a3ef174c8fb8756a3f3174c8da91f7a3aa22aa1a5c34b032604c40a8491d923a247c48851f584be08928f9c3bf082947b629e84cea3c716bc8f691e28d331df42438698a3e30efc2c58430a3df1df434c51ed8b0a161c1e451eb909e0e32884c5f5221208228f4c6870cdd478e23d91e30be1475e8eb838ca3cf068c0f751e5857a29ea8f1c40108b1478615c8f52a3bf149469151dd8f3e22da8b1c1b7059d1f3e8b187cea3b71e6447f4d238ba61fa448a88ac828f348c0a348b3922a224a3cec79d1166174a8ecc5d708b1475e42691d5923e24728e9c90b0f9d47462a186fa8fc323d43f051cf891a02da8e6c62f0df9338613383490346338c67083aca397099c1a491c9834608828e3c195020e17a41d651c5829a0a543f5884592022112152c1a306920a92080c195020105f60c8817c9a471fbc1c6879d10a934866908d230759470e2c88748a38306440ca8a52a37f23644134107832a041a8dec637206d46ee0c8836d02f9461e8c3880ca373203c8dbc8f50f65136e27084db0ba51d6e3b785a70eb546d63b7875aa3671dc42c1838d029a213c8d8c9150fd146be3ba868d071a23844718852a35b1dc43ba8650a357245446e51a99116243647a890ca34f174c44f891f1155226648f889890ff247c43f51a58ca2468e41088cf9212233a3c0c781119e193a8d0d16b036122ee45d85f4a31b20443e8c8d90fa11c4e3be87790eee302c603864717d91c3e2f185db016a02c42b5470d8aae4632384c5ed07560ea402780a48e0f1de43bb87070e121c3c3898ca08e0f1de43bb870d18ce1c1c638470d8e1a1c046325191a3220f4a435c8a910d5447601991992239467e018822f0419467604c807ca337451c40551698f0e1f82415c5db22d21de43bb871f0bc602d42b447958f2a20aa8ccc78f1051465e3ca8814a32b20541eb88658f2a21b23c2c785076221941eb518b8766462a8afd15f0369464e0d8919190d622a4409478d907a1e348c7c78b000545a61cb87790eee0e7c8b44c3f8efa1dec3098615187d46361d984e323170f5c24a918990ca461e4858888a30b0ef48c1c85b0f021dfe3bf8002a30318cc2fa4825899e30c23c4c825033a1e24401517f876612ac8b848098f2a20228bec63b222143fe1d990fe89270ecc249517b8342451c4105179a25a221a8bbc02b009145d61d2839f054d447e001911f03411f0e48487c2a2e700ac09c81248cbb19742fa488f9152223a45fc8bf0be945c62fa8493117f22fc8b7c8d9111945b6187913ea2d717d4406890b117545a618f8720a2cf223c454883ea2cb08d40da5163921620e28b0c2bb227f17d489f827aa2bf20343c2883904f5457605e8d36a2b71df43bd85ed0bd217ec20a8630a2b304e40635157a20620e28aac2771072454e3c2880d0365454615c8d60a29f131435a514d857609ea8a5c8bf0be9452641b914792121ffa8a2d143227e17d28a1c28b04f11eb648487aca2830a342fa8279227f22fc89ec8d910791e1e47a8786a277442c10551398d8e302289bc77b0ef20a7435b51358c22382a899c8230f0a20340d851318f0e000a897c099082d44b6484885aa2570c3c13d5129813201fa893c3bf085d44960da9117a22e20323c8c5f511821e3e3c8878f0005448e0cf91218006447e3ff89090efd012609c8048a23b00cc106511b87ae446643291178f0a1e0e3c18002a22b22ec889c90b10c944462fa91090419443e47a8824917b22f42fa510d8ef61de45e78bf70d3e2fe287fd0ff221717d4884c82511ea22f2883c1b5220b208c881c90b1019440601982310c76083287fc0330462083287ec3b11bd543ee3bd87790eee1b7413e86b6a1f311cc12d86130d19) (ReplayFast.packedGroup 6 0x38a48adc649044a2efa721c85b077922e645c85f49b0f1c8471b4cc18a4a1bb2621c0071755310605984ce987b390c3bb83a9072e09046d5823117d930ae3bd877719061de464283a5073e1a6c34f82ad182530a63f489150fad303e3cd88e0975704245424b7d874a0e7c1564acf87520e7c1114ac7826e083c324803b00b633b251bc77d0ef638bc6c381e30c6123766618cc107d23332214c6ed07fa240c1c2c8e310e10d2e05e80bb158d05a60398c0a80a31df43bd87790eee1db42f485e3188a31046218385185211cc297860f08520d2c0288bab04ae192434788df0f3221bc46e816907f9237646e80350eee30f45408385185217b41d583a9000a00240548a3691bb1ddc3be8c41070a30a4239877b1886183c3bc8c4500a22eac324876d04ae1a3c46e8797105e0d2c71d869f181e0cf41d2839f0436224e0cc82ac80a31ddc1a5877d18821dec62183851852183c3bc8c45074a0e7c449869f181e014461586471c520ab43be877b034618c20b4c3b509a501463bb877b188630f454082eb031a0e14614852f0efa3104239915b16fa00d4028804f159e28dc12e92370f721eec3de87970f321e6c3f487d910a622c40b480fc96fb456c3bb877b18861de462288930d3e303c61e8a8105d61df462083851852183c29784730bda178c1d4839f0872089c1da819903460ff45be887504b607448e4c79f103d224e3bb877b188630f454082eb06961df462083851852183c29784730ef231143b685ed0bc638ec3768647120630ac3cd887122b60ff444983b50871456e3bb8c3d15020e1461480050012489c51b4c3d8696385c1a587770ef6310c3bc8c45074a0e7c34f8c0f18632094153473583c606921a5c7770efa31043bd8c43070a30a430784730ef231143b685e30d361adc39a8bab04ae192419e868f11ba1e5c489873b0b0615d4567834b18791cd639a877b0ef21df41c286b70c620ea41cf8c2f8346088a449c0350eee1df4620877b18860e14614860f0a5e11cc3b682eb0dda23fc3cc8893031a1eec567804b146e097404b4893806a1ddc3be8c410ef6310c1c28c290c1e14bc3bc8c450eda48bc4498647146e013c61548258bd20eac1d280ad02091cd63bb877d18821dec621838518521a263078e0a88531ddc3bd8c430ef23114618869d23fa385a1c2c7770ef6310c3be8c410ef2311439a8c2b0c8e0e14618869d0d6a38ea1c2c5ed0d1200142f4915b082e183461783b50eee1df46208735185611bc3bc8c450c8e15fc3bd8c430eda0e941cf8825006a10a443b887b0f2e1e6c46e89170d1e0e1412b825b0e762eac5be869b0d3e487a8adcc2f0eee1df46208779188a1cd461586470d1200143bd8c4307520e942018e290c221af45be48258eee1cd46158689000a17b41d583a90152209451b4c2f8d1200142f487770efa31043bc8c450e6a30ac32385e307560e946998109099a2a0407980af1aad1cd634480050bda17a439a8c2f077e456c20c4c2f8eee1df4620873516fa1a240028779188a17a41d583a5185e19249158baa985f1de43bb8c450ef6310c618869d23fa38ea39ac735185e38ec8e491fd8ef61de435a51c98bda178c8934c2f8eee1dec6218779188a17a42f1869b0d3a30c4610c3bf09a51cd634480050eee1df46208779188a17b42f485e30c92491c5d59227146e1cd421c8419006a01443068acf184230c48e48c2f1125472634480050eee1dec62185e907560e94299922891271de43bb8c45067e160c3be8c4108ee09740c7877b18861db41d5889298431de43bb8c45067e160c3be8c4108ee09740c7877b18861db41d5869d0a56224e37688fd11fe1e5c3cc87e90f7622bc0a580930ba6042c0b0805d23fa2cc239ac7770efa31043bc8c450c922eac9238689000a1dec621876d0bd2178c1d583a5073e0ed41df8c310d3a14ac2bd87350c1a1bb447e8797112612f40848a81017648c239ac689000a17b42f483a9074a105c35ec60903d91a263bb877b18861df46208779188a17b42f483a9074a1a24306861116fa1cd4667841903de19243238bab1856068c1df8c0f0d7a1a7c66947358eee1df4620877b18861a243088b7d0ef2311491f801d00362a0451b818d08ee1cd4615857f0c8e209401a80970f721e5c43b8426904b1ddc3be8c410ef231143238ced007a472239ac7770efa31043bd8c430d1218445be801b146e00745409243247e17b42f1873508720efc4128c21175600ec8e4d215159d30863bb877d18821dec621861116fa1de41d4839f044e48840d186bc904b1de43bb8c450ef6310c618869d0efa31041d4839f19da33bc32486bd23922eaa39ac7770efa310423b877b188614cc0c68779188a1db42f183ab073e00d404b87b90f761ef43cb87990f361fa448987d910a622c407e8169159e01440a88bab016602c40978649067a20946e18c2106221cd20b4c0c90ef21ddc622876d0bb60eac1cb8583067e174c0a5838d02d2042c0c08b308d131ddc3be8c410ef231142f685e30d12191c6159247248248ec21752478eee1dec62185e907560e941759243245149063bb877b188630c43bc8c450d3a490435a8cd2a4831ddc3bd8c43186214ac3bc8c450d3a1db437689030f36206c47f87990f761df462086890c8e30ac3248bab0bda178c1d4839f247e48dc21c82270822)) (q (ReplayFast.packedGroup 6 0x4b460a4dc38efa1ddc2f691ff0d09348e0c680ff012e037e3ec89010f750376667877d0eee1dec65280db1a46037c06e80ad01562d8c57c8c9b00a21b743628d77021e484c6354d858466369a6abc91f108d348e2f183ab073e333c66bc0ab02a1333e1d583a50bd20412658c18b0222167c646cd230295320e4828c81916a1f725a6c613169931fe1af838c970b0cfc0a64a3f8efa1ddc23784651919237651f88dd1b9a0fc46ec47139b8e36ac1d283971abe0b3c3894b838efa1ddc5c1860f17092e0e3be8777170631d263ec3a9074a479a116c611045931ee62788aa98e71f6448088ae8f371e6c3de4c4f923e1fca621c0ff1852053261ec6cd185720e4479c90b11e5304e0eb81a697db459c13b4bbf857a014251fc8dd07e628fa542cdf31c42138c71e482d8efa1de43bb882d150a329a5d5cdc31c7a0e941cb921e970b18545c44b838c222e0a5a6c00b19992ba63628c9a958f1dec3bc877719521b1464e4a858c962f32416c77d0eee20b251fc3eb1bdd276e3be877b0c621ddc6528a8d171231d430a800d199920c66e491511b5920b6323864d1795205e3628d60825b1a7c8ae412b82561ddc3be8c810ef232140968649159e2efa096c12d1b8604ac6c28777102e304c1448d32902f0e941cf82a2825b04ac6c2812d0eee276c3bd8779102e30ac71d86b70d6a0a0c250882d037e20c46ed884388220f12418c3bd105f48940cf482d825a205c0958c2b1c761dec3bc86b50efa17a42f18631082202d42664817815a333c3bb83a9074a0e7c1cb8d57238e2a140798d328e270ae402843cf8f3e1f02184c3a902561ddc3bc8c850efa32041cf8227177e192490b422d800e3332096c12b159e04ac3bb877b19061de4642877d19020ea41d28bbf0c9238a4307861118e62e140f7801b147e2b1c5748057242904ae3bb812b170a276c3bd8c830ef232143be8c8107520e941cb812d226e08b42fe863107c617ec2fb85f904820b445f680511c7206b431f8da71b5a363c33186c505270f3c11bd1150be908b63bd877719061df4640812b226a2e12096c77b0eee320c3be8c8102562e143088e0b0eee1dec6418779190a04b434e8c7d07520e5c2fe85fb0bee09045f68e390e661ddc1cb85fd075209045f6877d0ef604ac3188c8319022e14308825b05d217a42f183ab074a134c2088109150a063411b86631b4e08b423491ae846f1ddc2f685db08ae31ea096c77b0eee320c3be8c8102562e143088e2f0bfa17dc61e412b846e00d40cc87770ef6320c3bc8c850efa32043b6812b18e614bc239860f025a2efc0d18c130d3e0ce417286ed11fa1e5c42182930436393c717421b8ef61de435b412d84ae192419e821b0d1e46ac417412b846e00d40cc87770ef232143be8c81025a001400d8a3f031e097423b80970f721e5c417812b1826068c5df8649067a086a095c777025a0074542801b147e1dec6418779190a1a7c095412d8eee1dec6418779190a17a42f183a5073e04b434d869f0d3a304c63e84cf02d702d4153412d846e00d40cc877b0eee320c3bc8c850bd20eac1d2812d147e05ac57480590b060cfc0d18c1305ca0c2405c8baa8613062c8e2416b8bda0ea41d580a700ba08dc01a81990eee1de4642877d19021db42f485e3074a0e7c0258bbf04ae192419e8cb1199e086c41688310f421e6c3f98917021234cc0a8873b150a03cc08585c11aae05ac0b98b4c825b08dc042812d0346015a096c7770bd20eac1d28c13175604ae3bd877719060b943bc8c8506721df4640825d031e06643b685e307560e941cf83970a661c4c05c8ae902a2205c3cb884312260a4c139812b071a21443cc88ff0dd21afc0978c4f015609d4169805082571ddc3bc8c850eda310c5a6812b025a313c63f83090aea1cda621c77706b204bc62748178ef61ddc64182e50ef2321419c877d190209740c7876d109e0e340978c4f02520d645a647138ef61ddc641853305ca1de464283390efa320423b825d031e08dc01a81990eda176c1d58397052a210c3cb87b90fae213c04980fb071a01740648165030a2d3211bc3a9073e08943bb877b19061df464082370c1e31cc3088b85102e28fc3bc8c850bc60eac1cf8bbf0c9233b401d8712902f17b41d583a9003602a211bc7770bc60eac1cf823722b61c4e0aa8ae8846f1c4c8fe87770ef6320c3bc8c850efa17b42f485e307560ea41d28b850c6208dc34e8c7d099e134c20880a9021228fc5428007199e48343958cd6846f47f43be877b0bee1ddc6418b8505d218c42fe8199046d1c4e8fe85fd0eee06643bd8c830efa178c1d5839f0d360554574915b170a18c42fb82e9046f1ddc3bc8c85073e178c1d5815515d20cfc2c1818b0bd20e949108a3f046e001462142378efa1ddc640847704b61de4642876d07520e5c0e8881710321e5c3cc89130f76214446f873b012a0e34346805d046e091c38952218efa1ddc640825b0ef6320c3b685ed07560ea4054800500320744542881b0a661e6c48186eca2b71ddc8ad8c1323fa1de4642877d190217b41d583a90346078c5df80a9158e28fa8adc77b0eee320c3bc8c8505061a7c8ad86b71c75487e90f8da2a2b71ddc3bc8c850efa32041d4839f22b5393e13983a5072e17f42fc8dab1c9e487e16882bb00a147f61cf83a90eee1df46408779190a) (ReplayFast.packedGroup 6 0x2e0628a8c9c8dcf1014002879903161a6c3bc87770ef632a406e876d003200745218b8d04ba11dc3088e1f1bde2d8c37388ff0d6a24041df87bb190a00f404b4b638ef21ddc2f485db0d7e138c2898c9c885311cc307852f08512d863bd877905061ada5a6c2d315ed2d16059815095f334c46ec84ad1c3d2bde50b8c4495d32d3463c4ae18ef21ddc3bd8ca90bd2176c1d283970a2e0b4c64e80510d8a03446b04a8d8b062e14546873a8faf1f5c0954ac781ba1de43bb864900762bea55ec4050789285e3bc8777158e285c64e4aab831a0bac29980fb19061bb2546c9190fdf22d43f74a3f8bf61062518c4050049285e0678d6093b7206c57b8ae1023a2aaa40dc81b168a0444633491381ba1de43bb8afb15ee2b8438586471c8124461df843891bb244418a830f1b951ff61d4839f044a23723cfc79f0ff924466bc83111ad123762f685e3086a04ac4168e0e825b04ac416812c909f1014011484781ba1dec3bb8c6f0c222e0240dc117021e2d8240bc1171af104b63bb83a9073e33b4112812d142e0104518412d807a00fc55e40dd8efa1ddc2f183ab073e0374096815515f11fa620280208faf20b467643098e2606f2096c0dd0bda178c096843506111e5e0c587968f4314ac0c582eb01761e5e07f8c2902910d7616f835d07191c4e1d28397059e181c16942c7873e0ea4110812b105a485a125c04119d904b606e83a9073e04b41258cec825b03743be877707520e7c020812c8497089441641cd8bda178c1d4839f044a10d4416812a825b08945e540e985ca062c29980b901f503763bc87770efa329c3bd8ca5006a0374546818d0a660bac1258c15025a0b1c09687770efa03a45b180dd151a06342f183ab073e0544085812f039a31ac488813106b21e8464f87f30b3e05b20e6c7790eee1df4653877b194a092c60a869f06721db40978c6b0262327c2ba870b0e6d04b63bc87770efa329c3bd8ca50496305434f80e916c6037454682eb0a6600d43b683a5072e03240658051039a0b4c35f86e911fa1e5c3f487d715f21c4c05986b702591f5e0c6858301722e12389c5e307560e7c0a841cd8efa1ddc06e8a8d01d22d8c0668c9b019207342f485db0c0e02d428b424b8eee1df40e680dd151a092c3038713226e02b405a827f1c721f5c028471384961ddc3be80e916c603745468713015a09fc6f98d5e8e27092c3bb877d0ef2329c3bd8ca50bd2178c34e8c93016a133a19ecd3b1a6d092e0e685fd039a092c2f687130bd20cf430484168e13238c40d433d902e092c38980dd074a0e7c202801f22ea0264151879904961ddc3be80e916c607343bd8ca501ba2a3429980350ef2329c3b685ed0bc6176c1d28397034a012c3848af90256160c19f86070c060cf4169845f015628fc2b48cb1193d205e1258713039a17b42f4860908251f660c68c428e27037401289da84971ddc3be81cd074a0e7c15182a70bfa075c0d1869b17961c4c125833c8faf1ddc3bd877d194a17a42ed8d610a2e2ba23ccc77b0ef2453a19ec7770efa03a45b180dd151a014406581cd0ef632943bc85e90bb6182430386b5098a144c64d80ef102d092e3bc87770efa329c19e80e916c607343bd8ca501ba2a341758533031a1db41d2839f072e06dc603836304960e34428879911fe1ba40f886bf18d60b4c055831e8e271ddc3be81cd0bda17a420c8c750c1223722b5c38d01fa21441a5c9010fb103a607483238bb60eac1cb80ad01620602074c3a5072e03a419180e705a50c8e30381cc81d3073430380e8825b1de43bb877d194e1dec65285e90bc60e941cf82a7099e04b2074c0e900a10b1e57c858301722e1461480fa843721441c640e98eee1dec3be8ca50bd2176c1d5839704361b1464d80e90a2e02cc0c0421b8eee1df406e8a8d0bd2176c10d80ab0166358428b8e3c8437176c1d5839704360602094c5e307560e7c0948150843703240e681ab0eee1dec3be8ca501ba2a3417585330ef2329c3b685e307560e7c1cb834b02a21a6c57c86e90b060cfc47d88fd0f421e5c4238913058e1cdc1aa86ff064631aa0e6c77d0eee1dec652821b015a02ac0e68b6301ce03a40288c9b0dba1b146bb8dc91056484c72b831318d507363bc87770efa329c1cf821b0156178c1d5815115f20cfc06e8a8d06961a6c05680c90ef632941758533031a1db41d483a5072e15ac3cb87d7109e23f407e86ed0dd2001430686bf03da0b445c48051039a31fa2b5c7790eee1df4653839f043602ac2f183ab02a22be419f858301ba2a341a5869b015e063401a876d0bb61fa4489814b0e6e044437f856b193d0d2e3bc87770efa329c3bd8ca50bd2178c1d583a5073e02b405780ab054e133c0a88c1519260d2c34f8d3684371ddc3be80dd151a176c1d583a5073e0e5c6a6821b0e26445471082a6a22b1df43bd87790eee17a42ed83a5072e44dc16786b500a2033c64d84990a2a393e30285168e271df43bd87790eee305435b87790eee1df4653877b194a1a7c2f183ab073e1c4a10dc7770efa03745468d4d0ef2329c3bd8ca50bc60eac1cf8e39182a1a7c10d87139a6e1c4c05c80b102a22be210dc0dd1a9a1ddc3be8a8d1c72086a71ec0cf193538e63be87770bb60eac1d2839f072e0a8c710c27f016201440c080cb16c537ce06580509b8f17ec20a412d9926))) (q (q (ReplayFast.packedGroup 6 0x1ff42148d37076a02f420c48258eee1de46678a8f0bb60e5c1d5818516ca31e400280e9146e34fc3738cfc8ffb1de43bb85db072e0eac0c28b650522346c67b86e782ce06243bc87770ef632a429780dd0c1e11cc074876d0bd2178c2ed82eb019a327428d86bf0dd623fc48189051202238c45a88af10e21f742e983fd01fe12dc1da841989a632521aec45f048e1de43bb8c8f01ba302c33187790eee323c3be8c0b0d0a018c68842c7916a1efa049c25d08ee024a0b4c18502ce2d92074c4190c1a1a6c3bc87770ef632a43b683ab0bd2178c2ed83a5073e0e5c07480050bfa05a420382c702aa2bec0c5835d151e0bac29986ed120a22d43ee80fd019217e428d82d715ed0d763bc8777073e178c1d582c702aa2bec0c5841901d205a420880050c1a1dec65485ed003200745218b8d0d6a0ba41ae803d23e232121aec0dd08ee09742f685e307520e7c04b87bf116a20740e88199044e10e43eb42c7883203a40b484110ef21ddc3bd83ab0bd2178c1d282c7151e04141ae86b4858f00d407480050832183434d87790eee1dec65480dd0eda063417585330dda23fc48087bb058e48e452142c78ef21ddc3bd8ca90a660bac0748005031a1a6c20c860d0eda1bb448288b50fba03f40648169080e0eac2f485db072e02640c28b650bf20334110c51b193905a620c80e90bfa183434d87790eee1dec65480dd0efa1db42f685db07520e941cf839718f218c4239852f03c617ec2fb86b7054605a44128a8f00420bac04c86ed08be091c47f8c8f18162404331825111be1a320b4c39f083203a43be877b0c62078c3bc87770756178c1d4815515f605a45478017148608843bc8777179a00ec676821319c505a620c80e90efa1dec31881e30ef21adc3bb8c79000a1a6c65480dd0eda17b42f182eb08520ed48e58431058e2f32074c4190bda17a40b480e91b8d136e3bb8779151e0eac2f485e3073e02ac0a88afb017632541aec0af099903a63bc87770ef632a41d583a50bd20424547853305d61a6c20c860d0eda1bb448288b50fba06341ae80c901fa05a447e891510ee17b42f183a9073e0ed426d83bf190a1b9c0aa80a915f6290c0748007007a305c5c691cb0fad1b9e06e846f0ef21ddc1d585e3073e00d4055815115f6160421244db8ef21ddc3b6869b083218341d583a50bd20424547877b19520d740648aab0bc60e7c64a80bb19ae2bea1aec4190bf605a43bc877707560e942f48109151e10642f685db072e10543cc85150bf2285c62285fd05ad095e3bc8777074a0e5c5a641698ef21ddc3bd8ca90d360eac1d285e902122a3c17584190c1a1db429986ed120a22d43ee88ff120221443be85db07520e5c63c86310bf217ec2fe86b703ca2aec89b8bcd05a22eac622882d190a05a428d8a1682d31de43bb8c4501ba095c3bd8ca9151e14cc175818d0eda0eac2f685e90bb60ea406480fd0012290c05480a7009a2bec057833b0a260d740b480ee88331de43bb877b195203741d585e90bc60e941cf84db02a21b9c0848a8f083231e43078d31199a03cc0558d5288331de43bb877b19520eac1d285e90dce0424547853305d60e7c2f184db02aa00d40a8869b01ba1db42f68419076a1e640948131015602c45b28ca115c21afc37486b511fa0efc48a8c8510ee11bc2b984248dcf0e7c2f183ab09b60544085869b0ef21ddc3bd8ca901ba1db42f485db074a001409780b3025204c405580b118e22d94650810515c20d640c4859f151e1afc17585330dd21ad447d84cd123e0ed43f9842902da31e4066840517011a261168b8c89b71ddc3bc877b195203741d585ed0bd20e9426d8689021210645478c790c1e34c43738ccd01e602bc6a9468989b61ddc3bc8b61182e2bec3bd8ca901ba17a42f180050d120bac2998b630c1e184463c8b8d00361ff4521803504ba11dc69180bb192a13341d2839f016a486c0294b638ef21ddc3bd8ca90d1214cc175800509b62bec0c5869b0eda0eac2ed83971a621b9c37680bb120a325445a87dd01fa0324059849b030235d4650811116c92be6211843919091a2600284db0ef21ddc57d818b0d361dec65480dd0eda0eac2f685e9074a2a3c08286890826006400e87fd14862e3401a825d08ee184417480970dce1efc28388b5193a241466046898eee1de434446e78ef21ddc2f485e3099a2be464a44db8eee1de426d868998f203743bc87770ef61a2465444db8f321ddc3bc8b61182e2bec0c5869b0ef632a406e876d075617a42f185db074a136c0848a8f0ffa0bac29986e7190a0164237858118fa2e343088d31199a387c37680f311fe354c48088af0156174c6ba85530ad23282373c7790eee0efc64a80bb1a55136e3bc87770ef632a426d84eb85d20bac5c6801d151d136e20280050f321a6c3bc87770ef632a406e876d0bd2176c3738a8f0a66136c3088b8d0036290c12e8477170a1ba435f8513193a13ac64283bf192a02ec6978b631a4d13ae0c58581007a025c3e087bd10b2238c45b87db0ba613ac07e4b8581ba11dc12e87790eee1dec6548533031623fc4828901116a1eec3ee809701fe00f405d8c85077e325226dc7790eee1dec65486e7151e14cc20280050f32062c34d80dd0eda17a42ed8d311c3e1bb405d88ff120a325448088b5077e22bc3ee8c8501fa11bc2c080c909b6) (ReplayFast.packedGroup 6 0xd41ae8c7907560e942f48109151e021402580e90ef632a406e85e3028a2bec05d8c9509a6100c0b2868886bb1ddc3bc83ab074a17a40848a8f01d21dec65480dd001210a466987fd1975059e3bb877907560e942f48109151e066402580e901ba178c1cf815509d62bec05d80b9192a305c2698167007600f45e68c8503460efc5c685fb15d1059e1da87790eee1dec65480dd074a0e5c6598429000e31e45c683bf19c21f5a025c7790eee0eac2f685e90bc60ea41d2839f0096029c5218167021205545478afb09d602ec64a844323e6105c64285fd007a0d743eb91f51b85110e0b387770ef217b41d483ab0096029c521877b1952037463c860f08863434666808719d5110e3bb87790bda0ea41d5804b014e290c2fe844289d7337465d808719ed059e3bc87770756176c1cb816716ca076e0c280ab0305059e3bc877702ce2bec01a85ed07520eac02580a714861dec65480dd0bd2176c1d28109151e076c1da842918f213ac0038b8d02ca33dc03086e689d7012c3bb87790bda0ea41d580a7148632dc661805f00c220946058c8f0d023342214c53308ee09740c7860f0012025c1fe87c10833216443a41db8eee1de41d583a50bd2042454780e90bda178c20a84d318f2325400480bb1975059e3bc877702ce31e42f683a90756012c0538a4301d21de43bb83ab0bd2178c2ed83a5073e04240a88a8f015602cc0988009099e14546508cc9192a123c64e4167809617a42f681450eee1de41d483ab014e290c2f185db074a0e7c1cb8109197633dc6938151151e001c41280ab171a34d40c28d1b1b862d9406580b122c631120a2c0e90ef21ddc1d585e90bc60e941cf810902a22a3c05980b123da0a9c64a80bd182d012e3bc87770ef632a406e83ab0bda17a42f185db073e0e5c002804b0c1a183c3088c79171a18c4209801d00362a3c521818d05d614cc23b81db012e348c3df87c10f7a22d442c88e310aa22dc3ed80fd019206145b280cd193a14540a28b4502cb03a43bc8777074a0e7c57d80bb0172325460b83bf055a068c02d41458ef21ddc2ed8397075603240c28b650eda178c1cf8cdb02aa05940b38afb071a05142e941db8eee1de406e877b1952012c3078c790c222e3400d8a43003a2a3c2f685e90c1a104c31880050756178c1cf803503b6075c1ae86590832055457d803b01722f340d18c16883300d406e84770ef21ddc3bd8ca9151e14cc175818d01d21db407f87dd116a2394345921515f62b1c01e8bcd190a068c1df8c17192a1a8469b41db806a03743bb87790ef632a4025860f18f218445c6801d151e18341d483a503ce076c110c0e90ef21ddc3bd8ca90c0e0cf20edc0e90ef21ddc1d585e3074a0e7c0aa82ad15f602e460b404b8ef21ddc3bd8ca9085213ac2148631044210442e587770ef2012c521818f000a076c45a87bf012a025c40e88e710b2207c47088e312061dec654876d08322e3400e81e3151e14cc25986ec903b00d406e87790eee1db42f685e30d1a1a3c4128af91b99106601a87790eee17b42f183a9073e07440cc8439044e321401f8bcc83b71ddc3bc804b148610a411084110b9618c4002877b195203743b6881d11ca1a3432c835d0356076c5c682e9039d012e2148221082218c400280e90ef21ddc3bd8ca9075617b41d480a50036006401a8b8d151e0ba40c685330832214464a8871179a012c57d80bb0b9e03fc19b87dd182e22d45be881d03320742438c7770ef2321407480dd0c9638ec6ed87fd1a65214607485e90bc6134a20cc7790eee1dec6548533006a03a42f485e3009e01345e68afb067610642e7c0bb0afa1f622e5c00501d21de43bb877b195203741d585ed0bd2178c1d485cf0b9611dc2378a43190a029400d8019009e013401a8b8d151e2f3457d82e906761f6405d8418844310a431880dd0ef21ddc3b685ed0bb634346f7882504421a3423486e6844310a40748e2f0c6200143bc87770ef632a41d2839f11c2239c4718859103e0884547801d171a0ba40e88199105b34c41568291182d08863ed8903195e37bc3bc87770ef632a43b685e90bb60bac29986eb01fa1afc27680c9044118c606e87790eee096c12e8b8d0036290a214c00501d21de43bb877b195203743b68c7908e614bc2148a8f0c6238bc6868def1a621ff41fe8873116a2394412868d21f209745c68017148520963bc87770bda176c32c844508be323a3fec0e90ef21ddc2f485e3076a12e420c46318eee1de42148a8f0ef61df431881db002e290c221c5f706bb17b42ed83a9072e0d72214c42901921de43bb877b195231e429780dd08e600143be876d031a0bac07e87dd0fbe22d442c890510ea1bb41fe83b5088618c40f184b381d21de43bb877b195217a42f183a5073e0ab42698c170d423252221c7790eee1dec654876d05d631e42978005085203240c680fd01ba11cc3ef885910ea0fec45b85ed0bb6343425985d308861b9e22c8c8e896703743bc877718f211cc002877b195214bc064818d05d603f43ef885910ea0ff41da876d0fba22d448286ed01d217a42f184b3083110a63bc877718f2001407483ab0bb60e5c0c28b65199e2a3c2148e2f1a1a1b9c6a944298eee1de46678a8f18f200143be877b0c62078c41287790eee1dec65482eb01d203743b685e90bc60e941cf82ad182e)) (q (ReplayFast.packedGroup 6 0x1a1421d86a10c0217fc2fb839f072e0c943bd87790bda178c0a9812b085e38746b98e0b1c3637ac70783150e1a38143cc8e170e561b84636412b8bc6176c2b687790bda17a412584130fbe38740958e0b1bd6383c6ea83e9175a1934624412b8ef204ac62687031895092e2f685e9078a44bc02b4153873e083c30090fd0bc6176c2b68397064a1f7c70e87071ae600cc89d412d84521df43bb86850d42178c1cf83ab02a6176c2b68397064a1df43bc85ed0752089421a812d0fe607c43fe824b0e0631a4626864b1c1d092e3be8ad918c2312c325824a8ffb33cc10b8e408fe7178c2ed856d0ef21f7c5d78bb30e0638723efcd73062a3872096c5ed0bc610d41cf83ab02a6176c2b68397064a1ddc096812b122601d440d8d728fbb1ddc0258c030e162f923ebc65f146a018458d47c180ba1a823dfc5ed0bb6180c30484568f7b17b42ed86a108b91ede5ee870317c51ece5d78705178d1e1e334866301b91b9e3a68e1a8d7b01840318b188d4317b42ed86890c021162346c15900e2000c3c387b28d131df43bb83a9072e1a14301823e8c63062c05d82e701fd106607f83fb08321f7a2e5c269014913ae2d8876a89b72f5c89c8bfe896b441410344b386a61d1a221c47908b110a624085870be1101e3ba868c86bb06540718184867b122405243238ef20be435786f884ff09a41124257867e1ce2116c5d50bb210d2110c5370b6a11ec2f841cd8ba631ec0b8416983160cc408b8148828b149c06680fa8263063c01e8581029904be0019169024104a617585330ba631cc07d40e98a760412025c169009601743bc877701ba0eac2f1839f01d2001404c8a43039a063c12e8477012a2bec3db8151025e04a4098891f021631c45b28ca10fe60d642cf816e81d31de43bb80e9039a2bea074c0e9074a0e7c3bb87790bd205142f184d3192a1dec654822d0d42305c15383ab044108b63bb877907560e942f48109151e03a40a285e309a632541cf8cd31a6e02ec0798afb19ae357a0b4c5e30bda05142188168839b051407487790eee17a42f183a5073e134c64a81cd017e02ec60b8c31151d07363bc877701d217a40a285e309a632543bd8ca9074a0e7c69b84431a4905a63bc877707520e7c6428225179a1f5c020921515f504b62f685e307520e7c11284350259055643281b2828b05140aa80e90ef21ddc3bd8ca9075617a41d2839f02d234dc2088109151e073464a86a1182e0a9c13f80ad0646311468d80cb16c905160aa87790eee0eac2f483a502d210440848a8f039a325405d814515f5073607485e90bc6133c05a8499015e17e412b416982aa03a43bc8777075617a42f183a5078e133c2fc80b5093202bc12b8105151d0556025805d01d21de43bb877b195203741d585ed0bd2178c1d2839f02aa05a464a852b039a183c3088c79171a105c00d801d000a18c45218a8f031e11dc04a82eb0f7a238c3ed80ff017a02ec60b8afb054e08860588150839b34c43bb877902d232543bd8ca901d238bc3508c17074a0e7c25782a7016a387a0b4c1cd1a6203a471787790eee17a42f183a5073e133c05a8168839b0554025805d01d21de43bb877b195203742f685e90bc6183c3088c79171a105c1df801b000a18c46428a4308de063c04a87c110b222dc26784990936327465085732409059e21a83c282ab059c0aa80e90bd2178c05a84cf078d059e0aa80e90bd2178c1e38c4101ba1de43bb877b195231e43078d751b821de43bb839f072e059a0aac4050ef21ddc1d483a502aa1af45c64167863e059a0b4c2a71b820a3460b415582aa03a43bc87770ef632a406e83ab0bda178c1d483a5073e06fc0d381a5247a2a3c1168a430152013c1e4816b23d9059e1878c7082ab1de43bb877b195203741d483a503de2e3430881688097055402581670442101c20180e90ef21ddc1d585e90bc60e941cf82ad021212cc2698c17151e073469b422182ce055402580e90ef21ddc3bd8ca901ba17a42f183a9074a0e7c1568169182e18445c681ef03ce101400e822109a62a3c0e6c0bd1929059e0aa87790eee1dec65480dd18f2183c0b3816981d238bc6c187790eee0e941cf882c82cf17ec025416585d207420aac199009603a43bc87770ef632a406e83ab0bda17a42f183a9074a0e7c0aa8a43014e02940b28c790c1e28dc0b485fb02cd05a61e383c5099e013c0b581a882cb03a43bc87770ef632a406e8405080e006c0b38b8d0c2238ba0aac04b01d21de43bb877b195203741d585e90bc60e7c0b2816902aa2bec0e68405080e134c0b38c951c5e34dc67780bf0c2200ec60b8b8d03462f320e6c7790eee05940b4800501ba11dc02583cb0ef632a43b68c790c1e14bc1fd8873116a0734472923282d3001406e847704ba063c02583cb0ef21ddc3bd8ca9006a025c3e087bd10b2238c45b88750fb605a463c860f0a5e0fea0b4c005009603a43bc87770ef632a406e876d075617a42f185db072e101420384d3192a14ac19e81671a2a38bc6ef8611096a2e342e9801d151e136c175816901f9059e3bc87770ef632a4074833d0ffa376437086051bc5059602580e90ef21ddc3bd8ca90bd2178c1d2839f02ce00d41ae8c7902ca34dc214840309a6349464a844389561a84697816b182d10a607487790eee1dec654833d8c0a0cf20b2c7790eee) (q (ReplayFast.packedGroup 6 0x176c1cb81da826704ac02e87bc809704ac025860302a204ac02586030c0e0ac409982330bfa0b341d4839700ba09142ed85ed08be1df45fa868715090ac61d4804b0c060e5c095805d048a17a42ed86070a2617b422f81510c0e180c2fe877d0ef61ddc6438c8b19121f747238e2d0d86184461681bb170d04ce40d8e4680971de43bb839f072e012c158872102661c7a158c2b10096290c055839f072e012c190812b056217fc0f3805d0752091c2ed85ed08be23740a88bda864b1dec2f142b1809604ac02e877b0eee1db42f685e90bb60ea41d283970a260b4418e860b08be091c30681e709b637e46d68dc91c4e391c1d8844517e22f4c5fd8bf709ae137415882b50e1a1bac37f88ff0eae2404491431d8f8204aa166cdef1c66138c70f404b80960b3436d882c859b04ac02585ff03ce01741cb83a9048e176c2f6845f0bf21dec3bc877707561b7415782cd030a1c3c40b81b5102a2034425890b1186208c18e8721064a21946fa8ded0c760ecc2fa43258efa1dec3bc877717ea2fec5fb8bf917b61c146fe8e370c1e1c1a18ec12b0bfe17e42ed85ed00ba117c1d583970eee1dec36e82cd030a1c3c18090fb04fa0c9418e8851221a21946fa863b233d21962228ae090a3394c31e919e9057176c2f6812b00ba117c3bc877702a22fec5fc8bf3221a1c0c7294325873e0e5c4158324902f21d46c7470f80ba1df43bd8777075617b41d48bf117fa30045ff8b170cbe01847168a3310a2183c053801b17cd054655d8e12809704ac02e87790eee17b42f485db07520e5c289804b1bf236b41d8823f02a2117c7238445117e1c363bc812b045e2fe43bb8bfb0c76395c3828689a216467a0a8c12b1b5a08bc1d4839700ba08fc2fb86891c6610ec0a880ad10ed178e432887116e2183c5b4415187621df43bd8bfd17fe0f5c3089192809717a42ed8513025601742f683a9072e08fc025845f03ce136c15785e31036054431d803122ca2054406884b1216230c4118209150a1c342228ded07664602386c77d0ef22fd43248bf88bc7176c2f6812b00ba117c3be877717e22ff4600865f1c25079e1178d84809702b402541519b1e138c6cc404b8bd2176c28983a5072e0b5c46a8a3502560174344843b0756178c1cf81e701621c3c0a8870d1866012c56588171835079e1d483970256017411f84db146a17dc18081e7226e08bc2f485e3099e1dec1d483a5073e0e5c6d08d991b5628dc69041e787520e5c095805d047e136c344843b0bee1df43bd8779074a079c5678a8f175230d461c8c3716ee19243088e28951f04ac57d8a8f07620f5c8898822951f2a3c1178d7d1b4600c431e821304152aee2228dea8e1b2a3c57d8abb0586353c3868d3c95f7363c1618d44951f36c41618d64903737d42718e228fff0ec41e947df834217d490c87fe849718141cb83a505a217ec30083dd0a0e1efc547824b0fbd01463a68051103636841618d5295f318cc8a5486791ae219a57bc5590eae229445a892695d318d42fa479987621e62383c3b1232206d2025c7790eee1c1c0258c5f0e063172570ce2309ca356a46bc8f511ad2b1e48487ff03392aee6cc870d1acd1c1e3bc87770e0e316a40ec5571039290e3bd87770bd2176c52148658efa1dec4324a8f9b6238dc1258a179b960ae46b24877942e21da3eec77d0eee1f745f84a438e26145436e4a37895e1b846484a35942e37b42738d44942f138c2768d4e91c31394412412b91c204aa489c4db1c65238641888d58eee1de445fc721063a20aa418c7770ef21c7c390839f072e04ce099831e8f7f1efc6a08831057a362a43bce2709ca358240dc77b0eee03745c1881b0c2631da38cc7192352125243acd4109ca3662428c77d0ef62142438c6110c262faa432cc0516de18545f447df8fbe38ca3f9ce470bd2176c28d87f290a32ffc5b6861117f9211e27688248f0f1e1c3be877718a6198462b482d8c0a1dec3bb85e90bb61b7405680b50a2920961d8911a903f1df43bd877717b62f945f08bdf17a21b0c32f8e46903b22fc24a424b8efa1dec1258c3f184a184461347bf90620aec1618d4284971df43bd8b7916f6183c5ba4153a2d606ca095c12b0496341c70e8e1302a617f43038e0b1c361d3406e86871c1d054e1258e130bda176c1d483970482365c11881530c0a115c3df80b11a9a38741cf8397064236f4389831105722f4240dc77b0eee2e0c5c547fd857244fa26dc77b0eee136a3f9cdf51ab637142768311057a306a3efce2d1aa637043a68bbe8fbb322c3308c8689b7136c3ee86c30d822f523eec7770ef6136c02886c518011efe0b980828f6f242c46a4799a32a06d2383cc970e0a3262373c8c30be9092e2ff860302a70e7c1cb8e1d04961b9c0a980b10641054e70d8d97074a0e5c0588dbd05a20aec0a946e7862202c46de424b8bc6176c059856682a71de40288c1d0e06307a025c7110e16012a095c12b025b178c2ed856d073e0e5c1928779025a38746b9831502a6382c12587b70fb9092e70983a9072e09040dc86070dce211a0a9ce1307520e5c2fe85f90482386c3a687dc825b178c2ed856d073e0e5c192860121fa38746b98707062a4472095c39f072e0c9409585e30bb615b470e8d731c260c5411887871b2e1efc3bc877718a2315c3818c54825704b4114877d0eee) (ReplayFast.packedGroup 6 0x35a3eec3b30f211f5e36684950e96152439344198a62106238cc3b30e311f560c59200828f062c0a347d38316481a3e5c6690fad04a60c681288f93062c54647c78aee32c23e0c18b2365173e29685ce8f4315f43d046318a5a18c20a2c18d0289095e3b882568ef71dec8e643bd875e0ef2376c7730dd91bae3b986ea8dcb1dcc372414b8316052a0a4c18b029105360c5814c8eaf1dbc3ab47598ede1d623a9c76f0ea51d563b787548123063c04843bb875e0eea1dcc3af07711ba63b986e887a30ec41e843d587620f5204bc18f012d1a3e3ba868e81ff063407f40f9831a03e207dc18d01f503f60c680fc8e6f1dc439b473b8ee21cea39cc7710e711a2e3ba868a8f7f216442447bd90b21fc23dac8b511491ec645a88728f5f22d43fd40039096000a3d5c84b10811ea642587d48f4b212c3e5479990961eaa3c9c8a90fc91e1e45487d28efb22a43e4477991521ec23bbc8a90f511db647188828ed7238c43d47699202226a3b3c90111291d96480886e8ec724544504749923e227a3a3c8d911d91d1646c87e28e2723643e3470f91ea2342386c8f50f5d1c1e48588c68dfb242c3d246fb921223a237cc909118917d646085f48ba722dc2e946f79162174a36dc8af0ba51a8645685d28d2f22ac2e9438d90aa0e3234ac8530719000e3c980028d271dc42ce87030aea2bda248c3b3092112561d9849482db06240b6416f831205ba04ac18f01290f5e1d883d682e306240b8435d8b720d72221c5af088513ae3bb84ea8d231dec8e844b38ef212ca2e5c1970b950cf60cb833c81d306540744093831e024a0b4c57702d11a3629e91f28ce31de48e142a585ea0a92054c1970151028e0cb80a28143065c05040a7832e029a052c1970149053e0c9814e830b06440c241818322060232ec77d0d2d17b63be86948bc71df434945db8efa1a422b2c77521f104260ca8108820706540814105832a0412289c7790e91136e3bd86fc88c31ddc3b5445f8ef61bea22dc77b0df10f4e3bd86f682ff06440bf41838322060a1d5c7770ed10ea63bb8766874b1ddc3b2439f8eee1d8a1cbc7790e8d0c963bc87448643240440c431d84f609241054309871a174c8ee885685a321341c642cd871a216442b427d8386054a125c27b041a09268df883c82e705cc03e42438132015a0f3c4610bb2116a0dcc2430726092206ec235088a03720a8c3b102a904ce48f8832825b444c400412ba2320f4a072c8a90f69014627683d680970ea41d2839f072e04ac02e804b0cba014430086090c0a091c07282d10f7e02cc41881e7063e23745e84051809602cc1cf83970cba20c419085db0bda04ac02e812d0c06117c02881bb0372181c02588dd103e1e1c72580af0fe504b632e812b00ba17b42ed83a9073e0e5c11f88310642039418e871308be079c0a887790eee2f6c5fd8bf917a61c1450b8db081cb02bc02540dd805e1a32028c65d07520e5c095805d00a2180c122830900950146025812b00ba0ea41d28397047e04cc028883101ba18042fd86050496079c168891281bb04ac18e81e70bb617b402e845f07520e5c11f87790eee0e941cf832102a22fec5fc8bdb1c161c142fc8e5705a2178a028c13307520e5c095805d047e012c3bb80e50c0217ec30281e71b4238b4719920d00a238dc157874d036a26c440a884b11860372072c13300961de43bb831d025a03942b2871e81cb04ac02e83a9072e08fc0f381511c1617e470d85db0bda04ac02e845f0ef62fdc02587790eda0e941cb86bf0bc60eac16682d7064a2fc4064827d01ca1adc415910d179e29bc24b8aab017a2fba192c7790eee2fec5fc8bdb059a1c146d887991bf904b6025920d02560c740f3812c82670ea41cb812b00ba08fc02583a5073e136c32e831d03ce0c9428983db0c0a0b446e4920d064204cc72b451387520e5c095805d047e0c740f385ed0bb6117c0a8851289b70ea41cb812b00ba08fc1d286bf0cba0b44338860103ce0c941ee84da8ce31afc306812b00ba1a84305465d816a012a184c0af061117a637086ca80a317ec300804b09b60f7428383251c5a014471b45e397a60eae3bd877717f61b0c5fb42b191b223da075c8d9121d03765748e28809704ac02e83a9072e012c30086090c0a091c07584d503ce03740df82b109b636b47138e47076618ec8d042b18096181430483a5072e076e16880ad05ad0376025860501ba386a099c311103d037602585fb0c121814095805d072e0ea4300824701d6079c09981db01ba1dec3bb8da11b5a144c1d582b08a271df43bd8b6b17ee18445fa40dd83b604cc095804b0c1218040f380eb09aa01741cb83a9048e1ddc26d82af22ca205442588c3059a0eac06e89b10cb90eae3be877b0d82197c60242cd8ef61ddc5fd86c117ed0ac606e8c090c222dca0edc1330256012c304860103ce03ac26a805d072e0ea412386050bf61de43bb843b07b60c946d08e3309b618ec15781b5102a2034425890b11b6208c338919f0e9a0c046c341338256012c304860103ce03ac26a805d072e0ea412386051c8e369c71184db076600c4157912481d704ac02e804b0c120e5c1d48601048e18143bc87770bd2176c1cf81e703b604cc1ef851701d602b4055831f0e42237440f41338256182430081e700ba0e5c1d482470bf604cc38741db8756))))) (q (q (q (ReplayFast.packedGroup 6 0x34363cc8860980716ec6014d0781e600525ffc54517fd07be31781ee99fb1ea406b4cf78a6e10a2679c37301da33be2dc818499db12e41dd4ceb87b21162671c197032a075c00f4ce191221242543c03100052976272918a942f07040d88a171015282e0cb8191032a2a1c505806114b9321e1d88c8699bb337423e865d08ae079c13885bd00f5337623e867b19b7099432e4cd7890e176a669c5b902fd334606c83d70f531ea44364c6d8c7a31b2667d10322260f5436281b2999b0a741404cc98572301a661c099048601541a7c34f23f5330629c845e997714d424b85168ef70bf43bd40e181c2041265bc2e50d3e1ba2659c5b706ea1b641d446e38c6e1b8a658c351072d2d8e0e3861d187e06ca51bc5470209188631091ee89a304140848843015e1342420c21716c6210437148758a8e136a025c04b10e9231602588c48be3012c51b4429809610a2110c04b04410eb602591e28653012c2f8432780960eb2155c327071e0ca2154c2ab07320aa21e8c4e307a132be63d8b5e9953044456f4be5914a081a5f1cbe317ca1c0c5ee4ca7889605bc3cf8884994b1eac13c4ca1905e0eea64fc61b114a194a64ec63718ed326e0df81a699330ebc3c84c978b560d9c8fb4c4b851a31da5a5c8bb0e0e242a527caa10196293a524ca99019a2922573cae71696043c6254b0995262c3c08b8b08992b125c2b44c9381320082648c14b191f024c3cd87ec991b0bac29986eb080e303c4814c8b838e06c2644c2130339321e27682c302a9321657e8b77019a2992641c2b904ed31fe3ca820a91db44844764c7d875e1b9a63dcc65021e2bd2619c02f186531e68ed86da98ef452c63ad13d04ed31ce0ab822901051c663a6871881cb0ec43c8407181ca01c2638cb3b164a033c52c4c6fa25a0ef2149c6c1052531b6188913e98d719341044819857a2062634c8fb23aa1d5a633c1d70049317e0c5833b0082323262ec16d0f3e174a519ca330cad315e37d88b898ab070c0d84c5383ae0692626d1990dc53126148819e988b070c0ce8c43a33606c2620c1b1187f465c4664b85837e2e1261cc88307ad30ce0ac8070986318ec3714c29846a06c2613c02f0f1d309642d83ba81cf039c0c04c1f846206c23c4c7890415306e91686a0965b08c40da4a7d94fa03345964c178cb617d260ac19d1817454c4004c0991761c1c30e4c07a22e06ca602c79910d91d3e11891088e77303c49246e3805a0822347c25d08ee0cfc2c1818b1232239439c873b0d161a3c371874f0719300e341846085e70bcc22f418f831e1bdc36d879b069602541c380fe98030ddc0c14bff803a0bec0844bfd898e2fee20083c697f31a1c519865297ef1b8430c4bf3a20e44025f8c08300fa2fbe13180a897db03c401248d9861e23625f5c5bb08ad2fa66a98d5107592f9e29d810897c308c48d04bdf89ce12425edc2bb03652f5e16181b297a3083c0d48283083619345e7c3c909421aaa452c20f1149206e40d820a979b0e6c1d082a69797099c1124745857a09ea091d18f0e8a048a5e3c18101052efe39387210b122ba2555c20f155606925d9c2bb035d2eae25586aa97530aec13b46a78dc21a9a5c6c209041e06940df81b08d331a6413783c51717120c8f74b898a8204125c3c26b0bd92e1614181a697070aec5c0c1b316fb06fc4894b7b83c6069a5bcc2b11021244e48981a696eb213413b4b73a34e156a5b8c7330aea0c225b7c09d086923fe27388fe96db138c1ea4b6ba3ae1d625b4c2f503d91a6634c826f04d606920f0c1e116cb0a7c0d345cb890a172a5b1c217008d2d8620d83c8969b1b7c35a4b4588220f1a58dc2bd22552bee890819c89d71c94390837509d52bde393871f068e144a574c34d0a252b86179845a959f092413c42d9893e135442942d585b20e4416a4abb861e4532555c1bf23412a3e15e916c951b13141e34a85838e06ca521c5370a3528de2af85610be128d63928513071e1182519c8cf1171285e8a388ec923f13141e44915a3060ee2489c28304ed243e43583d492171a1c30d4909895e1242480d13d04f10396072882891870af446148ff8586036247bc405078d23d6175830891db07040ce48e984660822471c4790789237611788db858606d246cc2bb049523563d7838c91a31fec47c42c1845e06d2159c2c105660c223b6c76d0ded231e11b83d4918b0f1c1e285350b1617c2461c28b04ed23061f184a1078d22fe0e091a0916f1b2c30a81b290ef0f8c43b83c6916b08bc10448b184260682457c3e907a922b640b8758915702640114671869a19c2454c3f107a922960df81a491431b84354489f8ff617d244dc3c507920f8c250889587aa220e8c4849090f71e3c41f827690ef128424848758e4e1c943b0873f075921ce14f81d5034d21c613b80bd092121be146827690cb02c483448598df620da42bc42d07912156109884890a70f1c1f183d490a309dc250884d85061ae2425c3eb07a921260e5819c90831de4414483d86a2144a416c289105920ce257828d10632fb424847e5895a1f92416c277105745240d0431d861e0c7240fc30f04f2082c141881b841e06a240cc8bb11e61b2a1a1c3430449205e3ce8926902b0c043eb480d8dc212bc35447fb911e12423f9c7830fe3444c1ea47e5892245e41de47e38d4609e23e7c2770f9e) (ReplayFast.packedGroup 6 0xc540c8819501de17941ce86ff072e065c0c381930bde0e9c59e8a3918ca2b645418c5b183a1dc42c1833f01a2149c2d282dd06be35543958d5d0dde47bc630825d08ee0c22047c6ff0bba0e541d486bf075617941ce83970322061c0ca854f0aae155418389c514b21dc40478111149631c459d852709e71b6c3b484f2811f1dc40c8819501de065c0c381931536283c5648ad701960b741af852709e6355444e88990e5e48741688697011e03f2183c19103261cb2149c2450bca0e7437f83970322064c14983070e5b047408b870b15510c1e37f85dd072a0ea435f83ab032e064c52f83070e5a292c0888a0f08ee11ac56d867715a51cb64e2853305d617941ce86ff072e29643b885550a9e065c0c381930bde0e9c315879d0c1a24148f786e90e5a0c245288111141e097456d4a51832e064450d825d167d0c1e2f2839d0dfe0e5c52c89c50bba0e541d5865907521afc528830694bf06440c98b4102222b7252cc191032632a2528c1970326292c0888363141e2afc23b867915b5292e0cb8191143611dc2358b3f0cee2cda4e2c19103260654525811114b10c1e1c0837f070615542a78191030e064c2f783a70a6618ac3ce860d120a23948f786e90e561a2c59f811115b50a4e37f85dd072a09141d5865907521afc2f2839d072e065c0c881870bde0e9c0ca829323de29441838b3d147231945418c6318c21dc419f82eb0a66097423b89c5079e4874166815f02b60c36049813901f50c1e0cb8191030e0c1c1868701021e2d745af8a1f14be2d6a528c197030e064c0ca8ad915ea2bcc50a8a5115e20c1c1868a5f8ee20bac299825d08ee0b344e2c90711ce1ba4395868a85271bfc2ee8395048a0ea435f83ab0bca0e741cb860d062a0a4a3d9c10f0b062d7a380c1910326065452f810f14a118ae3b982eb0a6631e437542938cb2065c0c881870326065459e8a3918ca2b645418c630ee2160c17585330dd6240c4828c0f0a3a318433b8c510b5211ac3ce42458bca0e7437f8397032e06440c381930bde0e9c0ca89db0ede32bc6f58b3d1472319456c8a830b56160c122829304aa097412c824f0f6631845bf8be3170e47bc315862d0cf6318c6238c510a66002423a80610dee063c3cd813901210a4e0c98ad90bca0e7437f839718ca160c19f8191167a16ac1b381951506065c51c876f030e17bc1d38df3071a0b344948907236a1afc6fa8c6123de18341498c630c52311c23a853106110a4e0c98ad90bca0e7437f839718ca160c3808191167a16ac0ca8a83032e28e44e2876f030e1b042998c5b0f3a1bb423a846b0e56311c1498c5107b237c26fac187059a239c0ca8a83032e28e42f583a308ee1474184860d0a66117c6314df383222cf42d58367032a2a0c0cb8a390ede17ac1d1818705ce0b7417582e316fe30746318c111bde318423b8df308be372435f86d318b246d462d8521102d37ce306862f080e311c47285310f3937be2f783a71bdb18ac8f742458bca0e7437f83970322064c4ed8caf1bd62b64632833f167a16ac1b3819714721dbc2f783a70cb217b4630866104ba11dc5f181951506065c51c8191167a061c1d383950482091402e8ded183a06dc5bf800705ce1a5604a879b0d2937b606582dd11aa05c2657c19103261c443828cae9bd706440c98703195332a45a14de3873a0e9c11148d984622362484c4e31211377e1bc867f048e181c23048b5806222d26edc18d0312139406a48c787620fa4463466f846618ec3374dd98a561a743744dd58bee1182076c0ed1b9b16e40c04dcb8a4616842e94dc985f21ac426d426984d202a26e3c02f0005371626384c90651370e109882a9b8300cc0014dbda2f6082a321c6430d5501c6038820c9b630d7429d80e3072204126d6c587086919d633a847d0cb936ae8c78713227a031c6d3c11704f1368e2df83a89b4318ec2fa4d278b0e0f1c2408d269b330a7435d4a3f8bae176451f83e09b2f12fc1e34d8f895a124a6c5c633117135f61d78e4285931644192429985920a641404d79917a235c8f44c3b876645c252ec5490bca17746be848d0ad2360c0cb80ab1a92064403e807b087630ec52e8de698770e9c1ca84531af11e163c28888986b08640ce463989ce18e25fcc637040d2d6614e81a696af18cc5fc4a898322065461a8b5701962a2252dc191032a30ec5ac80cb15151c660c8819514b6033c5a746398c721c626c3c4e5057220ca6c2c197032201f26c1c0311a0920ae41582789afb35dc0598e009af318241204d77806635ba6bac02d19d128ce3958a329ae7313c3f34d698696086a6b3c5ab06ce05ba6b2c33f0e6d35861ab838c9abf1e3413d4d5ba25a451c1dd80bd033d34ce23f8d32992b16142d68c949aa7364c1618d488a3b097423b840681bf0bac29980fd01be025228cc51d0bae14626a7c05f06c605c26a6c2ef04c206dc0f64d4585d61ba26a1c3af2115087610e821f064d1b661ba85b70db211826a0c53907a534fe27284909a7b1e944304d3b9dd241e4222906a9a6f16241cb4d35872e1aea699c26300ee0292698c5430a7e0f1a697c379180534ae13291ee9a4f16b419485370a6a0f1a67bc5ad19ed349639586aa9837306c39b4d2183be069a68dc4870cb934560eb8349834a0d240d3443788f21172219c4370bc210ca688c34500a5)) (q (ReplayFast.packedGroup 6 0x11dc630432383222cf40c9836706be276c33d8c1c858b064c0898ad903222cf41ce85e5066e0cfc608868b18f50a560ca8a8303262b640cb8a3903222cf42f58187071a47ac640922d048a311c3bd816518b215f429680bb0612057407d424599020b1c298830682cb1a6c3568c7b0b061cda08cc1971472096412e8b7f1bde3182089c08f032e06440c381930e0204640878331143e044c2e185d10b9214b429385310a662d4c5aa8b4916ba05940f789db048a0a54166825904ba2c0c1968b5a852b17ac0c882e705c62c0c59186b10ef509162f583a3032224a448d87570d7e116c34d86ad065d07be2f585dd07460e54367857a82cb06440c9835506b62cac33d89da8227064408c810f032e287c1988701011e0e8c0c38193073a044c581800704b20b9c12289db03de2d6c3ba8477052a0d54595867b16ba18441628d23012e02e43dd8b2323b60c8437681650d36224a162c2e704b2001c0c88193073a0e9c01a803b02722c2407f82270fb606643848164852b0b9c12c8007071a0b14163829483df065c0c88a1f030e17bc1d385ed0cee07bc5a88081163211ac35e835719561a52122c70105ce065c0c8810f143e09640038331030e17bc1d3876f06b60b14166838d027224a416380970b8a11dc3ac8b5b0cb217b2089c1910232043c0cb8a1f0e02023c0c38193073a1794122811306fe0b7417582e316562d745918def16b611dc33d89db06461afc3698b550b461d5c493879d0f661a2e3578512864706440c9810f0cf6276c0cb8a1f08ee0cc42f583a3030e0c8c22f8ae10f662d7c391860d0d36395439b89171232303c3ce87510a3919ee2f585dd07460e54368857b9baa117a089c30b022515562ee83950cfe1b5c23041ef8bde0e9c33c85ec822704640878245032e064450f808f030e064c1ce85ef0bca0e9c089824f04ba2c645ad85ed065a196433d867916922d444ed872708ea169c1cb87590f66205a089c119021e09140cb8191143e0cc4380808f0bd6061c166821b071a246c1a582c7060e2d240f78b2302262d743bd869b0d5e1ecc197c73716bd044e08c810f032207bc5918701032e287c0c382450662086c1a5838d058e0c1c5a4832d16b61fbc166889712362604089839d0bca0cbc289869b0d662d4c2be854e83df061c08c810f048a0cc410d834b0e0202e40f780fe8a9f02ec098891509790cbe08c8331021e023c0c88193073a0e9c3d98b5f04ae1cdc34f8649164630bc584432d8bde0e9c31691ee860f002423a830381fe0a5609c8096848b06443ba877316b637bc5ae41ef832204640878197143e1c042f783a700122d240f787750c422d6a0f7c1190322043c3808197143e00245a480b90662061c0c985ef0bca0e343f7813115ce07bc8938b5283df17bc2f2857d029a00d421a41198e020e8c0cb8191030e064c1ce85e5074e2a8c50a8359048a2bd4289869b02321abc3568ac515da0cb417180bd0a5a32b41628aaf1bde2bc412e821b0696211407f8295000a00240cc81ef15c50b1600382591ad203fa08cc5e5073a064c1228af50a261a6c0c88aa302320d640cb8a150e0217bc1d38af305d614cc16291ef15e2097423b83070a9e0cbc196830315722b142aa8aaf000e18443768dbf12060a743cd8227006a025a2aac39d074e30ba2a7c193032e285423b825d0a660bac3b9869b0bba061c1ca82cd05a20e3448388e7189e04cc16386ed1a8a183c30886bf15c6118432c868b0a9e064c0cb8a1503222a8c2f585ef0b5216940b08aeb15de02541ec8005082d153e31b819312d21b9c31b85dd072a1afc23086590326065c50a825d03222a8c8cb87950a9e2b041048c03042e2bac03080928a9f353c02f8bd704710c1e0c98197142a0e9c2f7824515ea1c0457982eb0a660b148f78af104ba1dcc2f2839d0a261a6c0c88aa306b2023c0c389db0b560c141668929120e1d6437686871c190b162f2839d072e1c9c152c5dd072a17e46ea42458322064c55183590e020ccc1228af305d614cc15287290e490a963b88193032e28540c88aa3011e17740c385ef074e0e5471f82a50752276c2d582c50c1a47bc578825d0d0e2daa162c19103262a8c2d58771032e28540c382c515e2097423b82cd0612241c39886ec858b06440c98aa30b561dc40cb8a15030e17bc1d385ed0cb21d6449189271252476c16686ed049e1cc4560879d0cf611ac57542a58ee2064c0cb8a15011e06440c385ef0d7e0a9430686eb11f6241c8ea82cd04aa093c12e8ab915822bc45c386790cb21d544ed42a58d7e023c71f87710326065c50a85eb0322061c2f785e5074e47bc71a8af104ba183c30886470c920b345718aaf15ce2ae448386e91bb232dc34d8aed158a0a941df80b50995091619987710e5206440c98aa306b2065c50a8701011e17ac1d181870bde0e9c122872313b638fc16291ef08be136c71a8af10d7e1a6c343825d0eaa2484494922d059a1cdc171857b158a1ac457642c5811e064c0cb8a1505263354004800715c618bc5574293832e0654149862f003d0a4e0cb81950041091639485dd072a091439283a8848b0ccc3b8819103262a8c1ac8197142a1c0404781870bde0e9c0ca86bf0da21b3c56680ef01960b746b1875d0bda2bc412e830f05a2355c162408f8bba0e5437f824507520a4c36886cf011e) (q (ReplayFast.packedGroup 6 0x61c4ed872306b638fc728838d061218fc35187b50a4e227c2ac411581be044c08e81930322045c2ee83950b3216742a9859b1542276c54f815d0326037c0898117023a06442cd8a9f0b3a19f44ed4113832e06442f783a70226286c08a847708ea2cfc3108b32822b037c4e2813f14be14cc17581630322064c0898a9b0aee065c50d808f030e17bc1d3811913b616743ce85d3124e0f3c90e81150bda19643ac8381060e05945998007065a2bfa08ac0df138a04fc52f8533030e06440c98113153615dc0b1811913b616743ce88e51232249c08a8197143625e4047839d0bca2cfc3c7819902be196439387590ea60e5c1be86e10e6e29620cccc170a39057e0c881970226286c06f89c503262a6c09f8a5f0a66058c2bb81870232276c2ce8b3f0f3a023c1ce85e502be1c9c1cb415f8322064c4ed8a590e461a3c3438e488233037c4e2813f14be14cc17581630322064c0898a9b022a15dc4bc808f0bba061c1ce85ef0bca0e9c1ca815f0f3a241448c81190bda118459f86bf0dd21a6c2898a5904ae18fc3c841198bde0e9c08c8191022619f459b865902c6037c4e2813f14be14cc0c98a9b0aee061c0af85d3243a0f3c34b887f05d6065c50d85eb0bde29442fb830702ca2ccc00284170796111a0b2d21d079e0c0a0afc0df0322044c2cc85530b362cec59b867d0bba0e540aec4610bba17bc22b85051c0104fe0b181910226037c0c9815f02ba04fc2cc859d167607bc4ed41638322044c0c985ef074e1dd43b78b3f13b60a948f7415d8322044c0c98a9b01be27142f583a30a5a149c2988b3916762ccc0f789db02ba29440b1816508be136c6e486d30d5a2c7c5928a59067202e417183610f8105960ae8a5103222cfc0af819714360e9c1ca860d0c5e2bfc00382e7012e1eec163832111ca073c20381ab0cb219841208b1282c706440cb8a1b03262a6c2f785e5006a00f44888b3482bb17bc1d3815c82bf06440cb8a1b0bde0e9c23b8475167e2ccc0aec62923dd04fe06f81910326044c54d8577032e286c4e281870bde0e9c3ce86a10ba624648d888b3079e487409f8b3f23de37bc3148aff166609641738306827f037c0c8819302262a6c08a8577032e286c4e2808f0bd60e8c12e813f0d36136c2fc845a827f06440cb8a1b03262a6c4bc839d0bca35945a185130d5a1abc59c8b1f05c60cdc183854e822717941ce8113072e04fc393411382ba065c0c980df0222283c0a08adb08ee09740c8813f13b61dbc089859f138a023c0c38a590e4615d471f8e490d0e38d40af8a5f05d614cc184879d0e66058648286ec82bf065c0c98a0f05263354004800715a218bc556415d832e064c06f8111141e050456d847704ba064409f89db0ede044c2cf89c5011e17ac1d18187073a179432c8759124a249c60784070c1a1c9c1cb8a590aea1e742998a5f09b61a6c490922d124e061c0c985750e6e1e7419c852d15861ac456a41418bde0e9c09d413f8326037c08885ef074e04fc0b28ada827f044c0c980df0222271404785eb0bba0e8c0c88395032a057409f814114be19ec0f78ac901de032c6b1875d0af5050632c8197032604445078abf00be11dc12e877512c2046c2cf89c5030e14cc0a0879d0d2e20d44728c4f0472101c6a786110196301a0a0c1930bd6065c0c8839d0bde17942ba85710a9a2b7c56a85130bee180433e80811a16342430784c508262b4209fc0df0222064c0ae8abf0226065c507859f138a17741ce85e5072a118409f86bf14be14cc0a0857515be144c34d8d450daa1b5c47d8ad71592313c0688d4e82bb044c06f859f022227142ee8193073a17941d383950cfe118435f813f14be14cc0a0857515be144c34d8d450daa377c36b88fb15ae01745648c4f01a205c20a0c0df138a14cc175819703260444507847704ba1dd4089859f030e0e742f283a70c560c243ce8611120a2ab4374869b0a2629645598339185e2b0a09fc5dd072a11840cb81930222283c23b825d0eea167c4e283a30322061c1ce85e5074e065433d81ef159203bc56b80cb05ba35542938d590d0e2fa437785131aba2dc452c41138326037c088819106ce0d8c1af89db157e155456440df822617bc1d380df18c204ee2f681198bee47ba06fc19502262a0c08c8c630a660bac0cc819315b2065c51c8191167a061c1ce83a704ba11dc06f8141066e0cec09d813f18222ebc6918007185e2dfa06fc1951506065c51c8191167a064c1b3815f02b60d8c1af89db01be2f7460e82a5000a001c6a68b7e8283057423b825d06120e3409e8141058e3204049815901f5057612e816302c205741c682c719020c3208cc19902260654541819315b2065c51c8191167a023c2f583a3030e0e742f282c502320b9c16e82e316fe30746088def0cf631844ed84770b560744289845b0ef631ec35f8c470b0614c464b41d1832a2a0c0c98ad903222cf40c3869b0d621abc62c8c7b0afa14b460d4199822606440c985ef074e1dd43b78c6113b6059633985ec8233044c19182c502320654541819315b2065c51c8191167a023c2f583a3030e0e742f283a7071a47ac10d82c7190209149168321188e0a545bf80070c6231640b2851309b631ec30686290b06095c0e88c61033211dc3248097175e00d4113429582260c8c1628119032e28e40478def052a) (ReplayFast.packedGroup 6 0x2afe18782891b8519ee144867a91630a244584aa183862a8255cc3b11b8d2ace78c80ad1ebd2abe21d8980955b1cac5d54aa99e1602ac7914aa7861e082a552c1bf17b52a8e78380ab1e3d2a8615c81b2953f03248e742dd81aa036416e80fe953703c40624a999e2602ac7964a979e2e02ac7974a958c6e18ec843464189560a2c3204a918c6e22ea541c2bd187919f631b82890cf929d614680c494e7000c6d588910925297e1f58cec94b320246244a57895a0eea528c23711e9240e2568902949707141684a398a76040a50fc099143d28de1f587fe946708dc4c04a1f99260b1616280229437230c00f491b8132246c2d9807c942b448442a4a0f91ce3dba492c6371249276e07983f30606343400a49c5845244a24c0c4e507ad258657c8f668c8b00cc32249258c7642da3c2c4e50f0a34fa491c6530cc6082248dc099225201f448bc37703011e2e3c58d3e922b12bc3104907895a0fa4481c3bb248a23d627283d491cf18dc46ccdc10dcd230e08081050a8a008a459c5350999227e02980570b2647ea44ec2130066447a44bc193032e014a449c7c30189220e242842e90ff1cac38b48038342195c387880290eb18f445c485987d221161d78c248cfb22e48a388b08c8702d415446418cfa19043214841a2ce124241acdc1103f18ec373481b91861f2661585e88f8300cc187913a86d30c3c6e1418786d20c9a08ec7c1023a2a5c08b8b22823b04740c347c1958630440888b1e868b0d148fd47bb861e09e23dbc2770f67033c062477b8bc2179c26947558eba1c7a3a9c86107751d466068b1d019a29ca3a7c5b302fd1ce639c8b21019629d2178c2f102091ce606880cf14ad1cce31985f484c7098c053472f98ea2012396cd670f3e241a384c58906491c0609b80588dd3216435542fd85fa136a35ec63b0d791b8e18a91008daf1bac35246d389c61882368c6331ded1af631b8f028d630b0c0d98b790bd11abe1458ba88d471e64466469f87d20eec9228b6c8d2b18dc77b468f83ea0672345c1c3075e1a2c34781f504022bea347c6e70f2220240f9819c8d17070c62a91a11026202c3c7914703f6067233fd1870921190e1de886110ba20243a38643034119f61d7914b0dce35f43a388090d5619340d0464583de1b9a320c6450c8206845d58747100919ee1888dc28cef00cc18786738f1a450a336c747175518fe1f581c1194118ae2728dc119c118a6019881e82bf06340af46238c6635e2310c3b3113d07460c681d0822706340894071806201c22e8c02d108113462a084d08b8b18cc5a5457b8b02317a20cc18d083115ae0c6862a8aab00cc46c454f88ce372a025c08f009504a63b9812889670cfc3e4429588f20a520f7c3b1000501461d8805083d714cc0f741e983d60e840f44381881a365a070c2f101c10dfe2d68cba86fb085c37140ed86e603b21b3c53f1b910d8e1bd8da286c30ec46a143398a861dea198c2ff10e90cbe17f8a36865b164465843238b2a12ca190cccf0c390c362558b6d09c6220a183c29d199a0c0440d430387e60eea163c02101560b1617d8104854b11fc052429588f60f12149c39307420b3a12bc4af1875091627683d4844f14bc30786ea844709bc31186748437094420341b784c20dc40db823e83df0bac37541d18a660bac2b54199a2b21f0c3bf4187821e2b120b2c63b0e9d058e45e910f1169057e29988f482bb1d3436641558e921f9a0a0c009175904fe2ba870b0ab904663db866c822b18d4519408f8322064c09a808f1add044e17585332405037e114807a811f17ac1d181970322061c0c9839d0bca065404780df0226047408b8a45141a0504552877504ba11dc08a81190cb204fc4ed872706b60e5c3ac8aa9124224948ea8575066648b460786970e6e101c299869b0c1a136c553413f8232064c06f8113023a064408b8141154a047c0c98197032228344ae85eb074617dc30086030bfe19fc33e845f152a020454f8aa700c6345c6818d0b19fe183c3088ccf0f0504660c8819301be044c08e811702822a940ca8a450bba0e5408c84610daa17e436b80ef15422a640678d591aaa1a1c6a8411982321a6c08a819301be044c08e81970322045c5068141154a11dc12e8775032a29144ae808f030e0e742f289db0e4e0d6c1cb8e3f1c922aa4343857506661cdc71a8919123617f42fd879d059a36bc6fd85270a620b9c16e8154823304540c980df022604740cb8191022e28340a08aa508ee09743ba8195148a023c2f583a3073a1794289811915521c944ed8575066638fc724835b0d0e04fc71a85330bf2116c553413f832206540c98a450bd6061c34b830923aa0b74175875715322a9c35f8ae08233064c06f8113023a064408b8119152e17941ce851315520ccc2ba8115032e28340a08aa508ee09743ba8195148a023c0c385ef074e04fc35086f7245a1e6c39c86470c922a745848435044600d40d18097000e2a4208cc1130322037c08e8117032617941ce851315520ccc2ba8115032e28340a08aa508ee09743ba8195148a17740c3839505c6046423086bf027e1b6c18491db06aa32dc54c867b154d04fe0c98191032a29142938533154207bc553411981be044c08e8191032a064c08b8a4505c617941ce851315520ccc2ba8115032e28340a08aa508ee09743ba895d011e)))) (q (q (ReplayFast.packedGroup 6 0x37d434386230cd60d943b7874d0d8e1b0463d855d18ee186405588a7050e0a141268d47059937f682c900d169237360558fcc95472a8c3fe815d095a18046e3c637195718842738df8954718143048601075e418c80d80ab01623f6c6e6908882bb181430486010ffa0ebc6e38f43154632ac79a8f450c66139c15e916122960c048b782b10fae05747a34dc7875e1ff430486050c6e2cd47be84e718e212842558c1116920af440c8f5118ee213636f884c9a7b20a46e349db93b634f41814dfb8c6e368a6fccfc9015640226facfc5015640126f9c4e710821d124edc0f313b62e140624c9f8d0e327a6f8cfed016241126f7cf1d015a3d826f5c0b11e5d357637786b8985f30bc0568d5c9af3222c6bc8890988f311c7ac4ddf9bb202b483e85ff20f137667e485ff1f99372e80680b120f9372683a80b120092e3683c80b120112d461f18d068ff7139c3fd4a8f84622e323fec3af0ffa2a3c30086090bf643b481f905d0c6637246e58b509b9b18dc5a44dcba02202c45a490809b9318cc1d78aaa9b8f20fc3144a8f8c6e2a3a6e1c8bb058634968818b2c984b0a346924a8f816a02cc3fe83af1aaa18242fd88bb1fde2d446128a8f1fc936fe64d81b2951f440c6d547fd8c6e2a3c3fe8f72969345ac6d54aab806608c45558164967b0ebc6d147fd951e1ff430480b5015e0ebc59e436f86de118259ec6e7232e3c3c7ac8dab1e951ff654783af167a1ff43048f348ffb02cc78f80b50ffa3cda547c63711ce2a3c30490331692413a6d7c2a103512d261d786e7232e2d246034b4d8e522d325a4cb491b570ae463b8b850365300e35d86b517c70be46604a8f8c02300c05a90790c0a180460180af17c618dc1d786e70f2a1eac54786291f512a3e1d78a8f21c535e688787ab0c51300e30486051b7e02bc0598c031b5636bc6e18d7905763e526e1cf9f05723fc26d0c7291b4135e61d786330dce1eac8cb8d8b119e1be434382bd10de31dc14181a9034e083c0df8651036618643948d9f20ad300e1d786330dce465c0598dc3180635e47ef823111b5370e1d786330dce1eac057903d1b862aec7d04dc38f562c6a6dfcc0d075e18cc46c4daf875e18cc37387ab1b16233c37c8687016621bc63b82830352069c10781bf0ca2186439486df0d6e402a6d5c3af0c66368e37387ab0f2a18a26d0c2830d75367e36f86b697e70c3c15c823117e5366e15c91249af341040598fe89ad30ebc3e04d6581563ffa6b1c8370df62282554caa9015a02c47824cbb838632ea6afcf07015a3cda6aecf97016230ba6accfb3016a3f0a6abc3af1b4135561d788d891cf0ebc4734d519f0a02bc78b4d4f860209ea6a2c2b910f5350e019830f1a470ae46af4d178c6e429a688c63b21b134368d186529a1708a4684c63323d1340e10982088487083c1214ced81e6031266ac3f31a0d333e04c889e9977445c6144cb788a2113419442c78b7201f2093c12704f5008e16380229963155c61d4caf805a3b02656cc5f143d325e64b8f2699573cdc0588f1e995337046084ca1950e3b5a64bc0b11ead320e1d791848fcb0c4413d47b78fca0ef443087a50f561eda63dc55d0ec635b46b886a091a323442f44c79861e440263ac6e109ce20622bdcde90af531c627386208ffb0c3c3fe476d85724592223c76d088d046e08d849486db0db46e64c658462457a631c3af15a131861f880f3038e005262fc5df0bce10bc6614c5b9eb202d47b94c59815a3f1a628cfb3015e41ca623c0ad1e1d310605880ad1f2d30be7d980ab1fe5309e1b68180953f042c54f4c259fea02cc8404afb83862bea60ecfb7015a419260bc3e900662cda608cf5901623ca2606cc070166302e05a8ff2980f41cc05890029807300c05980af1f25300e7f180ab1f492fb60578fb68487106c1214be99f4602ac7f04ae195c21b9a43cc76510f12f8e86380b320112f760ab919c975b02bc7d14b7f87d22dc62568c2496d7430c059900496bf40cc0598fe096bb00cc0724b5b9e5a02cc7c04b55895a18825a9c4ab0c412d465a880b3015e3e625a8d01101563f425a4cb4901662d2e0578f969693400c0558fc289e716842794aa780662a9a5a1cf73015e3c3a5a0cf7301663ca20fcc1a103f209e259fcd11113d2cf678380af1e792cee1f488f496733e0c0578f1496432c8405980af1f352c7659c8b1d015e3c1259cc10b01662c7259bc3b1223223d259acf29166702ac78741cf9b36073c6cf91c90ba52cae43588f4964b0a3413c4b23805a000a590cfd30156404a58cc0f116312c7e0168211223d2c7678880ab1e552a8655081c31016451c56f4b1987c60092589c21124152ace25684ab15650666015829103311e2e1d8878a960700b40724aff91ea462469f49198f8620da152c26d05491ed63da891884d709ac8f74af5895e34fa56ac3e315a9295e1f48a56824f049c3c9883e95e714f42a08c9295e320fc13c47bb851a1eea0fbc1f700052bbe1468c8295db18dc1054aeb98162b7a06ec3b101b92b9e34381c71882186a571c6330f212b864048ade80e31114119815900e12b7e144819e95bb0ae456dc1c115b3302c0cf4ad7805e1e42036c06d037e2b56042802295a70a243dd4ad180621e42566c1bf17d9271621d89c4958b20fc3dd4ac3806629ca560c3b1184d1f0631b82130f81) (ReplayFast.packedGroup 6 0x3a3c4ed90a48e2b06240c680d28aa3154415b81250c7a12b438a84e50c411c56551906a8aa30adc256855109ca18f43104551856e12b455183110aa237cc85645518c0e1544380caa3209115461d782b918d900e615c84ad15460ebc144882d0f6e09dc107841b107e1df43c780c700721c0476242b786d22cd41b48c11103a139431e8369075e0c4463685f5117a1b9c31082b710d61e1c447890d150e129c25188f51bb612541f583e50aa21c542e9921d0f3e05bc16e47158ede1dc438a487f87c623d240ecaa31ed519162718e4086d30da41d786450f2718dc70d475389c612421b4cd67154604948388f7106d240c41d78e271b450da6144836921751c5e37786b48c5718d443f40eba27a03ac13c8da10e2d155e0f78752824b32c405881251e6609cc31e8aa3192e2aa427280b11a3e34741d7862111761b9c8a585f5094e128c88991d322de260447a849508760fac1f285511cca174c650878f243a00b416e8bdd1d5904967148cb1075e049427280330aae1e44019863b1f2217dc7c683e9166d155e31e881c89670ebc3154125996202b413983af1bde3464019863d0aae0c5461d85f5117a45fc2508ab30f26443c486812504161c5c3948d991abe084c10884b29c5332c45518f711acf00cc31e8c98996338a465884ad01620ebc62084e51a7e224431080030c7a359a714ccb101622a8c7ff4cb1815a38a425683af0c563f3c31e8cb09c5312b45518e051876389e31e90ae9c2f18f431d90be9c0b155c8574aa3891a2a8a6f5c4e70d61046e08d878e9acf00cc80742cb853a2d640d481df043a0c641658ccc9aab1cf43914b7d8bc2330a551c1af15462df430286090c020ebc6b380331aaa12b464c8dc1112212442738e349aab38bc6aa8d6781620ebc6f584ad1ace31c48064deb81623c846f58dc31e61371e31d863d21c9359e31d8b8c98b309b4053439f8b6e0e7a5bec15d035e41da551c1af02ba316483b468b8d162a5e101820122bd06be0d78e1e91b312e43a948d5850606fc8aa468b875e2df48c743bd9f9a02ac80641af835e12b470b8aa30c0a09cc1d786010bf60ef406482b9016e042c13e903d05122a8463b863b21ed0ef62fd8601095a2354144868b05762ea4416883f106e083c3be885f228e031c06283bd07762b7c09b804101e2106c1f181bf0382070c02c80251cbd1a2e46c81c30d1638a246cc3af15be451c71a88b891ab18040ae8e3d0d170ebc71988d884fb0ae42738491111222448e9910311e61eac00188ff01ae236c0d986cd17521d140c4835901ea0194126876f1ace0a1c46a41af9c2e181471f85fb0c021a2c13e81ae8237139c08d427d875e350a0d7ca970c0217ec34583af035e09f2347c37b08c106be15d8abb106a20e441b8f892206451c0e1868f035d09f615d81ab075e09f47134a978c0217ec34583af106a3e3a345c3af1b8e2a5c702868b176718ec7c44a998d163dd254bca97153218ec11881c30dce465c5d9411b8f0e223c08d4dc38c76370a720c841157538fe5518e409c2f2a8c3028e3f1c2e180430484ad1c860a2482c8e47857a139c4184e43a046408431d8c709c8305747a04e3f9546385c30086091c5a407c14483af061e09e482a913d0c76452a71ecfa701563f9a71dc02d23092cf631d8b3c8aab18ec2aa4e398576459271bd11722c938d631d90e295472a8c3008e3382ba3442717c63b1ef1388e31d905499373f1c0559006954718141d78609193617ec5a48e23095a2a8a711cf531e9a139c15e83af18e231d463b881909420a0c36f86b91ea12df689e8b7d199132ae07980d69937388c25686090c0a0ebc3008da3075e1b9c3d591971bfa32ac7168ba904620a0c64d8bb29c5b3fb40558fac9c533f5c05590149c4f18042fd8f891e9a2a642aa8f8a9c470ebc6d18b349c4315a40474e1f82ba431270ec63d2199386e31e90de98cb0ae46324e1782ba3dda632c31118c9384e44c84f483ef20243d581a103ee09e2344c63d0d112aae31d8aaa8d130c443444e0b8f560c4413c4c9d90be0c0a603c63b1f912d360df8ade8cfb3f34056907c8c832d34327415d8c6e35540ae43658462084c019820882bb0574246867d18190576320815d075e382c1b286090c0a301c1448c9d05720af482f47a58dde357435b858d09991cbe3978ade86cb382c32087a50c0218146e583651719383e76f80b11dd11e9632084ad02ba0ebc14486090f6e106c2118e0f05121e9440487ab018e068413b8137041e0ae402c8ebc9c1f18dc3734e0b985e19f6320815d075e19f2473c809116119064738c1102ba0ebc3e08641168135a67c380b31e61327e7c380af1e35046e08d88fe909b180430490548c83327c6b4815d075e18043048641166a382c27382bd1e9e3d443198c7118ee2064250884c9c1718dc702d1610dce1e448cb81fd11b503be15780ee9b8f1a2c7c54d698c0a3df264fcd6902b92eae4788baa8cff236c273867e954731c482c47fd9f5a02b4822441f875e37ea0aec8e702b90b363198c9e82bb181430087fd02ba0b34256903d083e18cc6388be8883f12b46e342cd82ba18143fe8aa3059a372c1b2c633095a31c461742cd954618cc3fe815d095a17ec3028609075e2dc445e88bb1172188461d83e30a46235c383912d09aa16641de83e1083a107c21d8dfd18e2)) (q (ReplayFast.packedGroup 6 0x1ede68682088f672a140e3921119a91d462118e3a8e731ce43a8478d8b0a16c419447858382310c0cf472d9b4e124a380c6070c12146234fc5870ad91a2e2de807502fd19163d181c11ab60052320c2771072444c12246278a860f4a2e8c6bb0d6a150c17c845e8af7161429a85ad0651107e0428044877320bc1dc41f98572107c54b81f886cb18dc1b240718c7601c22a9c3b10f1d15361d9888c82570ec409544e18c6e1742259cd270791129e118863b241d107e3c88d2303fe366a1f3c1a911aa0692112c26706a208921f2c63720a50a1615e831c8073107c25684a707ce0f9414280391bea1a7c1de44a78bee107c25683e707ca0a1401c8df9077a138c31d8620883f0a1401c8b3487cf00e414283e50bf22cd42ff83af1bf237d41f4863b16e10f96551828500722f72160c2bb05810e0e7d180ad204d0da68f488670ffd0b96172906a850f41d40568fc4850b0a1401c8287095a311a143c28700660a1401c8c990c76377c0f784e319c10a1e5518039050e0b960568fbe850f2a8c8358285875e0da46fd828506d20b942568aa30c0e17f414383830d3e43721c1d0d509c6180c24890d10c7635e2143cb3d07cd0a1620f8383094e0da417284ad050a414434f8b3d20b217fc82a4285861e00cc1b482e5095a0ebc0f78a730f1e1dfc448886105060a141438829107e1f0c6c78491035209ec15b85530a9a135c10782b5077608141f483e5045638241844383894e17e4259860d06d20b94256838309c612442fb8e231af112ce17284ad0c8a4372253c369075e37ec320441f883e0da61b48033237a32621f3c60321510e0e82885f920b10da61728289095a0ebc56142e585ca0ebc6fd8f7685cb0ebc79d87c11eed0b76019878d157509f6434886d227a465c5c1420789c6081a08fc11f092904961d78834807312cc01c812505ba12b469f88892226440c59d878504fa37242fc8dcb0bee17f45c68df10cce236a16ec12509663042092c03909ca12cc1b48125095a241c48187851a7e1e2c1f3888911222acc8e988f30f560b7415e883305c9049601c827d06d213940928f7d057a0e0c59d8869227a45bc1588626894744f48cb855087073dd42fb8e2e86d300e42fc860706d212b4483878b156641421b4c6071e9609f42fc85ff00720ae45d983e9152e2cda13ec03909ca2d5413e42e5857a1b34365827701b20b94033872d0dd90b7682c85fd21a909f601c84e50966049437f83af0c42452c2fa8791094e128c3e8916f10d6376c24a898111ea166c23383eb0aba229c3a4921d0f3e1a5c16e838300ce05ba0fcc2b911761e4489f910303fa06d201cc4b3154600e4062cfff016241aa01ccaa30072207425680c503f21c0485684e7057a124444887ab04ee0a0c81585fd1826276a0fcc81d095a00e42598aa3075e09f485640c5903a0da414480c5100e20fc0fc403986d22a8c303881d20920ae401c868b20550da6270881d095a2a8c1b4862089c32a8c1d784e10af6199630390488c832a8c853457b9176440c6d5902a89c3207425683af05121eca062c4ad05121edc2598aa30efa217c44780c5018e0eec24880f708da1384067857b1059189e40a87448c2f1a1c3208616896721042598a990c4e199425688f90c0613947ba8f79118e18cc7bb48f990822a7c25584ad09ca3cec7be8f4b1eea3dec16183e911f22d62313c665096612ac25684a1153e3dec79d8b59053a189c35c4a99896612b430385ff0cca0ebc79d8f7915563d2a47cc1bf02a1199625984ad108219942fe8c171ee9199642084b3095a139454c86651e963dd47be82c31941199642084b3095a2a641d784e51e963df408d82c3102623e42fa86cd036a19942fb8f78953312cc25685f915323d2a259c4b31081283e35d86b505061b7c13b8c2b0d95210642084ad15460ebc507484180660ebc00188910f1e2a8c42085ff1aae42a2420c49106d3139c856420790821244444889122061eac13a8ba8824b0da4103812515ff3f3c055900e824b081c57f812520fd2bfe5c08c97095a1e2c57f83e91566081c82d85fd21ad32861f481c302a1325e1038f7e9703081c5518b8120623dc425683af192e328482686031c2d328615c868a992f18845a484e718fb413430390c097030ebc55182071ee212b41448e270f6722e43108c770f861eca2a8c2b91701081e1b48551040e30ba5bfc23117c90ade0c582b684eb0a0c13a8dbe856f0634061420796fe02ac65083110c7a154415b84ad06d20ebc63e87950f5609e4141828917d2069c0d481bf041e081c8038c971fda32c4301900520120fa42e24c97835645841188dfd0bfe40225bfcca1062218f42a882b7095a0da41d78c7d0f5609e41448d1917d2325c5bf8fc49a330c4431e83af22c22dc47e683e90bf237d2658c5f91962138c24888891122444c3d5884b04f20a0c0d381e303b239da658c5fd1fe1325e2fc85fd1f62138c24888891122444c3d5884b04f2325c739484189c621048a64be5896a0a0c13c88391076440c8878be5036112d60d381a9037e083c25a81b0994315441b48aa317b9325e1418b7a97bb35947df4ab3895a34fc44887ab1112440c8e9911309ca0ae41ea81b50366035c13b80d90f0a0f8c1f5822900d206fc07882830512055c21d8025034e020c7304aa9834e06a40ea821c93b7) (q (ReplayFast.packedGroup 6 0x131425080df02421f8467881991c991f868898c2d09da2cec5894121943207945678423141a30b4505878322261e3c409837f098a01c43f081211c9a36a450e88dd1a251f860f28071185a339467888dd143a3362090c0711416037c0f28acf1432463c3898783222644c43f0878f10260dfc2508199143a04820cccd39033245646c4828303512876616819703220e9c1ca8195048a01441f1843b010208a412088db0bee00845aa4a0d94320dfc25081e5141a379a50cc033143128360388c2d16e20794567918f22de12447004a0b83ca379a1bfc0710bd629bc2ee81e50a360dfc24f8de71aee30b40f28acf00e22dc43c1911310a6108a1bfc5dd0bca15a421185ef0bca10d450541e583ca0e741ca8a990bf618041bf47198e3228321bfc42300e229bc50e837f07ba0f1a50ec3a700e20e8c0ca8423032e1fa430481ed05ad0796304842303ca0e8c0ca81970fd20e9c2fd81ed01be069238cc7191859145e5618ccb197a070c65f41e58bba29bc2f58071016a145c0ca8423032e1fa41d183a70c12079430082d6941b30b40c8819519091c6638c80d1019e470238ccc2d0322065453380cb16010b5e1d1839514de0b5c2ee83a708c2090450685fb143a29545268a470cc21c6252ac5eb0746117c1ca85dd08c230b452a8a5b17aa30dc5bb86610c2238aa52ac5eb0746117c1ca85dd08c2064452a8b1116622cbc33086c11c8929562f583a308be30b40ca80cd14fe2a0453286111c6128766168191032a287453e8a88941b17bc1d385ec8e3330b40c881950e322832523cc2d148e3692526cc2d0322065452d80d1019e298a523c2c31c8928766168191032a2a2406880cf14c11c666168191032a2952047c6371a2101c603880b50e3101c66b78c2d0bba065c0c885ef0bca0e9c1ca8569011e0c042ff86070c0a090422b80811a0a38440388de68e332ca43038423143a0f1c1f186051aee2b3c001886d0e3213541ea8de68e3329bc1d18395059e17740cb81910bde0e9c2ff824108ae020438c8b151a1d28761ce8395063e023c30385dd032e06442f783a70bfe09043028457010229bc2118a5d159e1e3c41f83a3072a0b3c61684c5192a1c6467f8cf51a022bbc6894a0b89360f2238cc0ef0bba17bc22e8c2d032a1c6450580d1019a29e250cc02d19bd108e2f785e5085e108a45ac1bf045e44cc45a4a0d962e032c5384a078246281401e80418082281a502c197032606540918a47007e2812211cdd1192e286450684231c19286601a8d74941b2ad461680df0246282406680cb1ade0ebc05980b11c022d1c6dc4a09941a2862091c193032a29340cb819514d600ec5044121805630b46948d05027205640908a9f024528360cb81910326283454e803b143928360cb81910326010401f8a0c956b325c06f81931a52383409c8423042e2ad2549c3af000528660cb819103262c2c549803d143128ee0cb819314762ef401d8ae4992f065c0c980df00b633a2091c1590245310e43b8b6c985b29bc6a4489781be225a615c3e3078d308e06f805294ff29fc0668c3686d318cc1b4411b8766046a60bc41b07892fe600981b297b307040cf4bd387622ece88b81b095872ecc5618d9c96ab36345aa8cbe976707040e38d80947b20744094a13942628a40208a3c970f45cc3f0913097031fc441c472f85121cba3f9c3b10fe52c4e6748d291c2a2c4c6bf4b5587e236725a3c54d0f1e152441f8d4f011d185e3198616944f100c1e34a11832e064c51380411421037e06f860716a92c9e5a38c23019a2c9a5a3c0cf01962d1a551c60915452d5606f860916aa2a8c06f4b7189ca13b47124b4f998a03cc6944a0b8bba17bc22c819101de282c61680cb169d2d5653780df0c122b3c6f38d491b06378c06f8e1909da1e0c8898b3b99c60f5466283f10bfa381a540ca7f14f61b0454047cb8dc22d8a077cde7088a384206fcb55032e064406f8b550f96379c6c980ef1a922b3c59d88231052440c0da82b91b721e3c0588d769677083c59d820f14ba023c706830117f103be1078197032201ec6c28229087603bc4118b3b015635da077c191032a444c88183d7036a13540774b558f962b3c1078d831a0a364c117919916772acc7064a55819e034452a47cb8f9618047084b298bba0e742f2839516752c5667f8d0119f62fcc67c47cb8f960e9c1ca86590482065c0c8807b1a091f2e30285ef0cb229bc5c387ca94df02bc2ee839d0bca0e5405680ab16751f2e1ca85dd0cb2118411985ef00ba11741d38241074606440ca82d70f9629bc58a8bd3019635223e5c3a3072a0b5c0cb81910f9638646a98bd88e33064438c8b2891d318ec4744b3d8766380259dc31f1c412b3e1d88de69587072c0e38d7a956718dc1044aa38bba065c0c885ef00f601f411e8456953f1524180808e95330c7c0474a7384ce07b24edc2fb01d124762a08102920f162c26748d1895e2342481cd3108bd23e614e86b88f531ea41ea48cb8e8e232a46ac26d0151068e0d186ba916f14d42c683288e0b0eac2ff83a88b1f168c3828757123a1cda1a7c58f069d229e1e284cc911b3ffc70290a290cf15cc420c6a10ec6157239dc65f080e1cec3ac4833891e156a417c485009a164c21a418785da061a416c30f159e2a9a40ec3b30f1d205647991032226138c15d88b716d9) (ReplayFast.packedGroup 6 0xd441a6839b114d05d60778597019205d4583810f06b205b43d78927118a2e6c0578328918b165c2dd85af0b6a2e9c5d08b9f0e221b043ab432981de165c0b687af124e10fc2bb8ba1064e0ca45cf8ba70d821d6c453c6590cbe17b45d1443f82da1fd48d88c4f0ee6062c0a584cd087e1a5c2978533172e29a41df81091732006401e8a20887f119c2328b97077e2e620bac7730b2e062c0bc81750b6616fc2de85b903062e845d38b9b173e15dc1ad87110a4a1b04770901d0eae18144939001087e1e7222dc6ad08b50c260648351068e0d345ca835902da1fd48d8879f189e179c23185e106a62ac40c5832b0b02052c01e8a210916122423f8ba3172e2e6c3ba854f0d2e2e7c2978531174a29a435688c50a12133a0c1c10f022e2c1c5d085b3030506de19587f52362052c01a879f189e0d441a680bf0942281c1cc839b036e04140848019172e14a418485d30eea2e8c24580ab14121644453843886130d441a6839b08c611b42398b9917460ba62c88b8b168a10e20dbc5e70a8e151429d80a9174a2e5c5cf80170ee62d9c2a782e917360b44699824d171d017e5ca8359021e06241cc832b073605b40b780c900ba0414080832f01d2179c28f8545174a2e7c5cb877301a22e4c02f8a21002e02945b3803505d218540a587eb0fde1ef48ed838d0a9e1bac1268b9b0d7e1b045c78d2f174d017e3b9805d172a0d6408781890656017c23a8b8f0d4246c40a5808906120ba40db8b66941b11b435091b1029600d401e8a0b814a2882504ca07017e2e643fa8c4f2362052c01a80a900320f0c5cb846d076e14a46b58696940f281c53480bb1739281e05f80b914d907360c4846b00c216a40e64a058b7e0602471c58b11bb120407748b38b161a341df848101de13fc45948c9890a0102462c54705fe116a45bc6c70ead032e45b80cb14ce034453240cb819603345bb48b79602294c0678afc831b0634299879c8f6b1b3c2db87b4896711dc25948a789420f8c0b34897819a03f23dacdd519811cde2ba87370f6a1562438c5bd086d194e34386331216194c38788c88fc312fc07747d388f6105a11bc3b1046e2db23c6c2c309da035a38cc47f11a91a0654187448cbb0af48f045f19cfe3a0c1458e7a8bdf3f2c7d1828b1f6517ae79a81c71e7d179624084348bbb070c734459585720aec78d45858eea096c168457b83822f4a2a6c2111899145e7bd828920f513a632c875888b3166c2328866883309c4300865c8713029c1c4807500ee2c121c4cb0d00e62e42171c2511ac1050628f85d70bce063426a8141017202ec5d08b95173a2e5c5d18599022e14fc3ba85d30db62e943de921d23b61d94175860f0296089c01a845901fa13b41fd41418a3e179c20c82e3000a05045e285170eea029c05480350faa16942d08b0f00ea2f020a0c0050a3e179c0c6859907121f4c2e980350f7a02a40b4814114450e263ba8bb11792045c29f8bc31a3e123c0598d2c85c7147c0c684e90b320b8c2e9877507122ec408b879685c71ef490e816901fe0b8c5ca44e98a3e175c0c68baf17422edc5e282e30eea1e5c07f810b021e1f6c90e8b090f36153c0c18bc100ba01d451584b384ba025220cc51f031a1dcc17584b301fe32041a589050db616645db8bc50c1e089c274841889671dcc36f84d50a3e175c2f3800508b200d43ea87d30b4a16845878517178201d40534459831a001405484590966145c2bb85990a9a1dcc35091b10af602e45cb8009144115ee09480c9019a05240858181161115365dd8009145d145e5db8009145512ce2598bb908ee2892259c00908e628b222ccbb5001228a2214c2f7020106462d78585097e0a8c077819111c5108e0168ebc875b06d41d3d18d01b10e8e41c888910e10466343811911750e762718839107e444c4478c42872b16541a991fa86ff0f142158198807f00fc45b4329807e1e32193c03f0af5061e01f8186859700fc16542d7807e2aa2151c03f196d09a601f8dc4843b00fc10e4221807e33da0f2c03f0965066601f88c4832f00fc2f84195807e10a20c9c03f0441064601f83ac824700fc90440ef807e0ca206fc03f064d01c647f8c7311b501060278268807f064c0cb8c230bca00fc2f78434807f01c46828ce9024601c453785eb0bba17bc06f8459141200fc0778061008217fc28d4041985a282402080cd032e064c509412399d2065421181970fd2331421180df032206540cb87e9185a021c5a78041832e06540918041140906460ca8423032e1fa40388cd9196a30b40cb819501be33d40798a0680e301c40598e0100e20a8c0598b3d05ae1e3c41f8aa300e2065c0c88193033201ec03e80b1026a0c0406f8c2d14de0e8c1d38395059e09040f285ff1b6a1d146fb42a3832e064403e843b05ae2384616403f832628ec508803f007a2ada0ccc54903320f2c2ee8197032217bc03e807b0d02115a0f2c1950846065c3f48071016202cc2f583a3073a17bc2f283a706fe07b40d282a303ca0f64453816686ff01c405984230bd6179420188a7144d0b5e44b8d74833306646f384d50c12065421181970fd20e8c1d385fb0c0207b430282d683cb0e8c1d381ed0e32069c28b419980e2225c6ba80b30a9a3802090ca4f159501c644b8d6f03ca2b3c2118a0d1432282c8c787130f061e3c403807106fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c0c58347172a0e64195839b071e0174003803d011602345cc814d029205a4085810f17422c1c0c080c90252168c5d3871b0d3d05363f587ef23620d2c1c686a1028a0d5c2d080fd960e2e3c03c8b9a800f1514534800716ce00142a18ba505d614dc5cf82e90a3e05343f387eb0fda04cc1a5879b01f6024c0678ba3172618b46a681ed1a362e3c0d5865906ae093c11c40a786a60d441a68ab103160d1c5ca832b07360e3c0db8a6901fa175c28f85430a6e0ba45d28b9f0ee60bac0b080050152029c01a814d0fd61fbc3de834b028a2c1c0398075171e2e6c1ab82e30b420e345d185d3049a11945b38b990c5a2e2a0b0c2eb0ee61e5c3ec810b021e00d40c18b07015201cc0c0801b171e03245b38357049a074207ec34d06a206dc534801906a62ac41a3832b073603bc07e833d01520174002801b16ce0b9c0e78161140d073e5ca8ab102ea1e5c0a485270fce2e7c627811c82eb043c08b8b070b662e820b0c351069a0e6c07e80a900362d9c002833d003203bc0db8a69073205840ba84d3077e210c5cc84db174a1dcc299848d0b2e0d4c1a8834d1562062c1a38b9507360c948f786ff0ac22e8c5d0846f022e2dca0bac34d068e02d4173801901de165c1a983511562062c5ca839906560e6c1c7869b0e7e1ab42628ba508721dcc0ba85331732073c30686ed120a1e74232846f17362e8c22a85ec839f14cc3b982e70b2e104c8f78ba30c1211bc12d8611059e073c2b582b317250586173801901de165c1a8834d073613348f683bf10861a6c3568b9923de2e945d187730c2214cc237818d02c103f600c80ef069a0d440db8a6906a62ac419580350612001400d809916ce0b9c2e78b9d01fa02cc91a805881fb0d441a6832b06a62ac42e78b9d068e2e541c7818302961f9c3f58c4f0e920d2c1948b070b7205f45cf80c90a4e03f2194c59706a20d1c1a68b9506b205b406684f5173d0c260db839b014e0064077805d006a165c1a6835114d20d4c5588347172a0cac02c8329173a281c296814d0fce1fac6278767023a2e7c18483b5097a12ec34d848f064a2e8438d85b3174e2c1c1ad810f02dd0c261848414823b165c5ca85b90b5a2c1c08e855d86b205ba194c8b30d1a0efc184c451147d06de1cc8545036d00661a98351069a2ac41a38b9507320cac1cd85df0b2216342c48b991742045c0e687eb0fda0d2c3cd8019036e2ac45ce8a69061201640544309800a006c3188b6680332ac45cc801900b6288401e8eb08033281c0848bff000a00645b38a21007a11c412c8096839b052c0a4803d140e28840dbc019021103d60448351069a00a40e68b9b068e2e541ac83531562043c0c5832b0fea1ebc8d889270296052446280f5172e0ba407785910b1a2e645ce803d036e2882174c53d0a8a281a07ac32b01120d441a3834d172a0d4c558810f0fea46c40a580350f3e00a43b9818b0a5e174c2368b990b2210d2044c351069a00a40e68b9b068e2e541ac83531562043c3b9818b06560e6c2b785c90afa15dc5ce8ba10b5e0c9c0778b9f0a8214f45348b97019a0bac0b687f7189e0d2c1688897000a00240068a2116ce029c03b8b8f04a2088c5d1402986a20d1c1a68b9506b20d4c558810f071e17642f380290b0215dc5cc8ba1032a12142418479172e28845d18b9b0c1e01840b787f9181e147432c865f174e1c6c1d5402988c60d441a3834d172a0d4c558810f0ee6062c1cc872905d200a462786970a5e14942998b97173e29a424080e906122e62014c4630bc22e541ac810f0ee6062c0b7802923621a842978525172e2e7c0c98489173601845104029972a0d64087816f02da118c17484a10ee6265c195814b029200a402f878f14d223bc0af853301ea063404489051442122c2448ba3172e183c35586ec85d32e54087877303160cac5ce852b0d42174c8d8879f0292017c50341cd86a20d1c1a68b9506b20d4c558810f0ee6062c195839b05d22e7c19481cd0fce46c4627874902de01740308a21014e001427a8b9d0a561e843508a6908ce00645cb44f586a20d1c1a68b9506a62ac40878327007e2e842db843f974e1c442ae4329869a0d441748b9f06a62ac42be83290a6a2e720e6c34d06a20ba45cf8347172a0d641a98ab1021e1dcc0c583990656052421f8b9d140e14ac074805f019206dc0e68a20887f0d341a882e9173e0d1c5ca835906a62ac4087877307320cac2c683270a6a00fc5d085b7174e13d42998a6901d20324281843e89eb0d441a3834d172a1c441ac83531562043c195839b0eb6229c3ac42e986a20d1c1a68b9506b20d4c558810f0ee6062c1cc832b0736149450487f5189e1e7c8d884f50296153c34b8035172e11ac234846514422e8c5cc80a905d2164448844f587360e641a6835106a62ac41a38b95021e0d6450487f70ed214941c7857d0aee2e745d083290bae150429e8a69172e03341e684f50d7e1b045d3871b07510ca61a8834d06a62ac42bb8ba10ade0ca40774a098a4a1dcc0c5816f02da017403080c9019a288453480a7002e001400c8b67172e185423383cd07f60e1437b857d17122e723adc18b1242249c8d887af0f3a052c0b7846b006a0174505432986a20d1c1a68b9506b20d4c558810f0b5a16c45cf8ba70d820ca43ad89270f5e05b406480d1019a2e4c1788a688653) (ReplayFast.packedGroup 6 0x1dc5d380fd000e2e5c0538ba308e6011c07083531562062c1c78ba50c1e02343ce85d30d2e241447287bd0e9202945cf80f507560ea432c86bf080e0e1c37540f586a60d441a68ab1068e2e5437f871b1742045c41940a586a60d441a68ab1068e2e54195838f0a7629a4503816901ea1c6c5d0408d86a20d3403b8ba7008e0e3c04686590756118438d8ba10b32166c5cf80a5173502361a8834d000e2e5c0538ba3174a183c01f8077174e03f402380e106a62ac41a38b9506560e6c1c7808d173e14ec5348a0701ea1c6c5d0859b01f503d61d48cb31f1a1afc0f5828111fa3d748d88313029102361a8834d172e2e94307851f0bbe11cc1c785990b4216945d08b9b160e1c6c1b183ab0d7e1a0c5c7821b11be476c09486e4807f0d441a68077174e001c5cb80a7174611cc023838f007e14fc07a8541173e2e9438d8a690c1e0eac1d486590d7e32342b582510b422e3c3418b9a80ef0d441a680a71746011c0038b97011a03bc03b853f174a183c08e4077808e02340778351069a001c5cb80a7174611cc070835315620d1c5ca832b07360e3c07c8ba50c1e01da07cc51f031614e42a38b9f14d2281c2d186db0ba61f541a587bd006a0524085810f160e060406480f9000a00240548a2081fb17dc1a8834d000e2e5c0538ba308e6011c07083531562062c1a38b9506560e3c07f8ba502762e9c1ad808d01de147c37a85390a8e14fc1928b9f140e1bfc2d1879d0ba6249c3de87590292197c330810f01fa022a046c0e106a20d340038b9706a62ac41a38b9506560e6c2c8858d0b122e645ce8ba10a52023209dc38f075611843a086f301dd03fe2fb860d06a20d34023838f00ee2e9c2fc8460814b13f422b407786a20d340038b970a5e011c070835315620d1c5ca832b073601dc07785910b122e640468ba080ef0d441a6811d173a0d1c5ca835b000e2e5c29780a7174611cc07083531562062c195839b071e177c09a8b9f0a7629a450380ff0b4e16ac5cd8b07014a2e4c361811303d6097412888fd14422e3c8d880770116052207fc2eb03161b6c0af87d50696097401a80ff1442001405441358b461b043ce8927120a1d5c37286ff02531a6c192411d86a20d340038b97014e2e8c23980470b1a00fc0778b9f0a82168c360856b14d1041e32c8351069a001c5cb80a7174611cc02380e106a62ac41a38b9507320cac1cd80ef0b2216345cc8b9d076e14a40468ba70d062e3c10d88e50fde1ec40b483fd140e001408440fb973a147c5ca8ab11742045c5cb8ba308e6062c5348a07028205a45cf87ed236214e460786a1174a147410d859f0f422884002838881eb0d441a68007172e029c5d18473008e0d4c558834706560e6c1c7803f173e15040a08a6881db2e7429484730316045c2cd879d0ba623943de85650a3a05a40a58b671442281c01a801711a903a607180e8814f0e6c09d40a599e603b403a810b144200243d0408d88da062c08b871108b216745068b9b0ba601743de879f0aba052c583803d00ea2882023c351069a001c5cb835315620d1c5ca832b073605d40238b99014a02343b78ba70b7e16c409a8d70814b175c2ea8351069a0e64294852f0a4614c45ce8ba5173e29a4356845b09b6143c28081071086132a046c46d02ea165c0c58a0d0ba601743cf855d160e16cc2df8ba1174e1c444334047869a0d441a38b9506a62ac40ba85d70b2e17540038b9703160cac1cd841b011a28840238b0706b2029449480a701c2174c233847317362e8c09185af174e2e842f6871109d103861a6835107361dd43b98ba3174a187c8f740a78bae165c1a88347069a2e541cc85290a5e148c5ce8ba5173e116c2d685b70d7e2e845d387110ead0296195839b0f7a1e7c0a5855d006a0174052404782ea165c0c585b30b7e16f42dc8ba1174e2e6c5cf87110ede0d6c233854f0a461e743df87bd124e0c5c0a588b7005a09dc02387ad106d02361a68351068e2e541a98ab102ea165c0038b9703160e6423a808d014e29a429880e1160e16cc2df8ba1174e1c443b7884081c3175c2cb85d506b203840308b9b024616d45d38b9f0ede033462e40e182de1fe4627879b0d2e0e2c04a40a786a60d441a68ab1068e2e540038b970732023423a859703160e6c0708b0700be029c3fc80f50f362e942598095174609646f68b6681c3175c2cb85b30b7e16e40708ba1174e2e7c5c987110ede0d6c2918817116d029e23a85d70b2e17540c5806100be2e6c62781230b6a2e9c5cf876f0a461a5a046c5d700330014004810914d1001e195834d06a20d1c5ca8353156200640538a21000e03bc0ba808d029600f45cc8035045902365ca8ab101de05d42cb87e723aa313c3a4808d01f62c1c1ac806102da2e6c0c981230b5e2e7c5d38ba10e221d5c273855a81f7165c2d985bf087e2e82046c7e70e92313c8ea87bd172a2ac40ba8597031604745cf855d160e16cc2df85bd17422e9c5cd876f06b61c443ab846b0ab613642e94007869a0d440538a2100320d4c5588347172a0cac1cd838f0bae147c2a185370a8a0ba45d28b9f14d20bac046805d000e1f6407f8035007a1f6c5cc879b09662e8c8f7840d0871023604581490fd60d2c07d814501920614583408b8216060a003c34d06a215145348543174a0bac3b98537173e0d4c55882e90a3e)) (q (ReplayFast.packedGroup 6 0xa45ce857d0bb2118c0c58347172a0e64195838f0b4e16842cd85a9174e2e7c5d08b070e361ed465983ab07522e945c986590d7e0b7c3078355044e46bc47e825123622e3c0a48073011500660148007069a0d441a98ab1068e2e541cc832b071e011c00c85c7007e2e5c240847b090e2e645cd8ba3007a04c42d385a10b3609743f68ba7173e2e843cd871b0f6a024c6598ba500ba2e4c16f808b06aa051a01fc38f06560e641a9834d06a20d1c5ca80070052011c00c8ab1173a15f4231803f011605243f587ed23b61dac02d8ba300be2e6c23c8b99007a0edc212405f800e17641a6835107320e3c2d385a10b3616a45d38b9f17422c1c38d87b519e60ea45d28b930d7e0b7c113405b86560d4c1a8834d156200a45ce857d068e001c023838f172a00fc04581490fd61d9c1cc801900ee11f42418b9b1732169c2cd83b7174e2e8425e871b0d361c2201fc38f06560e641a9834d06a20d1c5ca80070052011c00c85c70bb2118c2f08ab10316017401f8b9b0b4e16842cd8ba7173e2e8438d87b519660eac5d28b930cb20b7c1aa805b1746120c33c8b99171e00f42b6824f0216051a02dc25d0c1e46ba01fc47908fa2e645d1803d191e04c200ccab100ee2e742be85e7007e042453480190eea32e45d18009090e2e5a00cc5e708c6062c3ea85d3007a1ef45cc81490902022c5cb805d0032063a01fcab1173a15f4231818b000a016c5d187750dee174c3cd87bd096600fc0a4405b810a2e74558848709062e5c1e18b9900b60edc01e8eae808f02141c7832b07322e545588077173a15f42f384630316281c0828109000a017c5d1848708fa120c5cb83c317362e6402d83b7011200f467380470ba5017e50383990bce0424002810501920e3c1958b9500ee2e742be846303161dd403c803d1732120423c8b971736022434b86f7189e22641c2805f160e038c5cf83cd07f212b427840898b4216a45cf80e3160d01e612e8b9d0afa118c04b87b92362052c08780db160d01de5ce857d0bce170c294852b0a5a14845cb8ba514d22e7c240847b0912121c3da8b99173628845d18ba706b6197c03b81cd021e03a458340778fce1fb48ea8c0f236a147435f860d08bd00a60038351069a0e640148ba3090e120c5cb80770a5e14c45d28a690d5a1344198407786a60d441a68ab1000e00a45d18483173216042458a21007a121c5cb85e708c60d1c5ca839906560e3c00c804710fa01dc1da842480ef0e3c195834d06a20d1c5ca83531562001c23180291746122c5108483173200f42c083990bce121c5cb8019008e11f45cd85e103161dec26686ad174a1dcc2e9854f0b362e7c24b8ba0808f1ef41e7814b012200fe02e808a8053001c2f3846306a60d441a68ab103160e643ba803f174215dc0148485090211e45108b971736166c0238b9f0a460f3436d876500320fe41fd83b50c1e1dec3568ba4808f0d441a6803f1742001c01484791736166c2408b97090a28841a38b9506a62ac408b85770eea179c2ec84630bc2062c1c78047174a14bc307879d0d2e23943a4851d0cb2197c5d383ab0dfe1cfc03b4047800e179c2f086ad0932133a014c351068e0d345ca8353156200fc5d081170aee001c231832b071e2e6401485990b36167c5cf8b9b160e11fc23d8a21172e00f412e814b19221fb402e879b06ba025c0048a6880530d441a68b99068e2e541a98ab1007e2e8408b85770eea001c231818b065601e45d28029160e011c510803d0112052c8ef8b9e808f0e3c1a68351068e2e541a98ab1000e17643ba803f1742011c5d381170316122423f8b97173614bc22c86ff0e0902263ba818b007a052c64891b100ba1a846d8853314d101e600385e707321ab426d85e70bc2134c20483c4808f0d441a3834d172a0d4c558803f1742045c2bb80070bce17841cc835b0e2216740238ba50d5a116c35f875712421d8c03bc55b091a133a023c59d06a20d1c1a68b950e220d6c1a98ab10aee1dd4003846303160e640148b07008e249c3ce818d0a4a29a40748b9e808f1d5c3ac86c10d86197c3308b9f17262e6c5c7807919e500fe00385e70bc20d4c1a8834d15620d1c5ca803f174a01dc37f873f0e362e9c1ad8089173216040238b9f092e133a044c463090a120423c8a21172e2e6c12e860f0b4e1cea03bc0070bb2178424d8566808f14943ba800708c617841a98351069a2ac40c58347172a0d6c36085a3026a47e4307865f172e11ec5cd403f8732001c2f38046800f0d341a8835315620e64003857d173a00fc5d2853f008f1ab422d85f909b500fe1a88347069a2e5401f8ba706b60d4c55880070aee2e842be8b9d064e2e7c2c08b990b9a17042b7832b07360e3c04486c1160e16cc077853d0a8229a403b8ba31716011c30686ff18d207aa03bc2eb172e2e7c3608b9506b6183c113811311f6097412891d514422e3c8da80732445011e3848269085d00fe003838f06a20d341a98ab10aee2e842d8871b0e09001e1a98351069a2ac41a38b9507320cac1c78007172e011c07080a7174603f403b8ba7007e03bc3a0858d0e8616241d584db174219645d2860f020e03b45cd403f86a20d3403b8ba7000e2e5c0538ba308e6011c1a98ab1068e0cac1cd838f0bbe00fc29c8547173e29a40a0871b07521bc4192403f86a20d3401f8b9d0a3e) (ReplayFast.packedGroup 6 0x2fc2005c1c501820afc00588910766000c11e81c501820afc00583b322de050c7bc8af91eed002e44883b30006222427280c9110e1f0c8e9848d01e6035c06a82af06be1fc41f183c7078a024c25080c319da0b6c19b810d0312444c45486fd0c0617f438083d700ce16a40b78c4f0016003c042803700fa3aaa005c005037e002c2c281bd02262fbc66d8a408227120c2428a40812700d41e383c50942106c30180f3110e1f0c0618ced066e22248e984e501ae0b6c44883b300060354086835f0312222c38786fd22260d8c1eb8067088205bc12787f9189e1ebc2e685830f360b440478113001e0214049825500fa195477b411385a20a0c0df8585022607240d38655206d0d8e88988a90bfa434215fc88922262aba11ec0311db507164449113155e030444883b30006222488984e51152474c01c81c501e6035c2fe8607214200cc15e88651ff507168b78039076600c476c814312c23da20a1c23d0105030615f8889222613944488039076603047a483d5070e0ae47aa80b11b823c92060c2bf11220ecc00184e50072050c25084a9095e1294823888923a6139407980d701aa0d7c0c488910766000c88988a9110e1f0c01c83d50f1a0ae41eb83ed071216a40e28283018204340b78c4f06c507160c4889100720ecc0e28697189e37040b741c59bae37846ae8ddc828722248e980f301ae03541af81892226221c3e180c319da043416d904707aa0ae41eb83ef07da0e242d4816f038a313c0a183638d2e35ac0588db2857f222488982bf1301093e44387c31112474c07980c319da035c06a833706be05bc6b9814a838b221c3e188892206474c37e80f3018633b415b80d5066e05bc3fa8c4f2362052c2e682d1038a06c4127800e857f0d8c21d88910766000c27288870f8622248e99113070a0f541f183ed078e12841c382bf07120dec07980c301aa16a40868ca68713440c8e9806700d2035400681b086f72224881837b038206c411480831db50e1e88191d301ae00340d9438591220ecc00184e51e9622248e986fd01e6035c06a85a900ce0e1422583ed08d600421c2c35f110e1f0c4449113110a1e7c0b7810d018612844294363887622441d980031112444c27288870f86474c222844111ea0f8c1e384a106c60e147a580f3018633b406a8289021a37c21c2c8892206070460f43639112444c47a83e3078e128427288910766000c45488870f86440c8e98363070a0dec07980c319da0adc06b80d505b60cdc15f810d02de1fd462791b10296307c2e68a4a86f73cec44883b306f632a21c2c89107662c8a1bdc8910f562224881855086c70d8c1e288870f86222437e800500fa23247a580e1203d0dbe82385fd21290d8e77a85fd1dc90d761188ee4866b01f422a833486b313f407741eb83d612bc25c906686af12b436943418b420d02130c26104810d5624283c486a31284310434b80661f7218fc0d11f99038e1b580e3063d086e2fd821a8683148c1e68467067b384c34b4335889e03ba198c37906d61c82195c5b706dd094615e8a0e844f089c12885ea8653161c2d680ee8243048452480d1019e2912193c6e904f1060e4878182862f103c1e3854100410c2634383e319ae26442e242ff8c66362c343878085d7210c5a284110e6a2dec0f1804f004e0ba617b8b8885cf0ae43d942e385f6040216fc4ed01e60fc467e824485671cf421a425d8062340a12dc3e3182d096603e891700fd094e1bb8cee84a307040e58f4c847f08fc78c8fbd095a3f5211fc23f1e2212e47dc423f895e12ac78642279ce21774733421b8a8e0bfc22f41eb9eb63d7c2558f5483a31c7469b41cf8a6e120428087170b2203ba0e6c5d90bce14520dbc2911142070c52c88f0831f11340c6c3ff07c1061e3138d9707a506161d98a3283070ec42fa418189fe05d626180ee82db315c450416980562e1a0b0c3c90bca0f1a0afc053110601620a6c47b091201f20a4c72922de44f43ae87550e42152418087e3092501163d68044828f1e8c3e641458c6e3a620a0c2bd0c8104ee2228368826b0fa45b6413185860eb2094c5e723b1047601583b1170d044e12983350719042e1a08186820f1a5c44c84f081ff16bc23c80ee81fb0ecc3c140fb8b6a066207cc3bf198503d61468d63175103b615e827701d220e425086fd16a20f1a074c277123233b2071c38f073608fa070c1a9034a0a0c0df8ced1182341a06dc6250d21029e130823f072207b2052c6e1181102861188c30812f09b4050409185762a12046c6e10d4e232c30e408b810e138200acc050029022615d87ca80f30fac0e083b880ef315c354407380be3f3428390ac80bf14142848fbe80b70dec50240478a6e0f643e9403f8cb208d43a689a313820de41d2403d8b5e1172014c5950cba3c2200cc4c30791005e15d8aea800f0d441a6834706a60e64195838f172a2ac40c5800708c6179c0148b9d0afa01dc00c8a210916122423f848517462e5c5cd8b990eea0edc01e8a07020a04240448005002e1bdc5b383850c260ff201ec351069a001c00c8a2109122e5c0148b9d090a2e641db848b17461dd41c7832b07320d1c5ca8353156201dc2be85d908c617840c5803d0ba61b6c3de8767029205a425d810b174212342b4403d86a20d340038019144211fc5cd8489172e122c5d183531562))) (q (q (ReplayFast.packedGroup 6 0x1784003850509fe141c06c86ff000217cc26180b3016a17ec1e383c910ae23dc6a085db07b2106c2c88593015228e40518cd30316022c1428477126e01844be447787be01841f6c93b0d3a24f2142cef71dfa3b7c76e8ea91dd2085c14243df930a1a744c3408ba1b643847678e9d1df608cc045418b88ca25ec4ef89e313ba258c4f0894d13ca24d42cf85330d3a0cfc23b818a86b305644bd892f00c625ca195c0d9000e13fc282849d15ee0cac51a42158a160d62105d0f321ea1a1c877415b935a0fb44fc4007800e133c2af85df0baa0f7c1d783b30762422c7b584c301663ffc057885707923efc28d8ec50b22164c35f81390e4625c44b4896f184e1a4c0ad895c800f133c1ef80d900020ec42f984d121563dac003902b042a083c41e87230602082c413913d016a2c94835421583522ba438f4007876242ac8538291042a084c00342158e460c0410a44d1893a133e1d983b12145118620580ee87bf0ecc1d890a30daa16dc05784990a3614dc1e3836086670ec47ff8f6b1d8a053c18ec13912b9001e0038512842b00042f982131b7908364e189cb0d3a272206cc215076208340598fff01b21d2c26a86d5215a0c743019049016a41ac15d8c3d15750c761d88215063a429410680b31ffe429c06c85b7215211841958687072602d42f1906b061e271a18ec215076208340598fff0bee42a42fc85fd215a412405a855520d5085606c820d0a0a16dc1d783df07ba18242fd860108c205bc1c8839306f233042f18a8d212e425484c83af07621a1c4e78983135627e44f0852f0b521854233806b132211240f68881000a1d941fc420d81b216dc1d983b1218a428c10a90c70db21b5430485fb08c2432c82790c307261a1c2f189bd05760b0c839815f815a3f0a06cc20d0166133c1ca873d075e03647fc820d06c2141484e85071f6e0ccc0af831d20c913363049046863b02d4106415f857a0c74107815e863b00042f9831c81b30ccc10683b30762135426280b310ae247c1e3841b085602d4057853701de140427f848f214e3ffc8358fbf04a20af4394873f16360ec47ff8f6b0be620e441b91d3119e32ac06c86571d1e05641078ccf1ddd0cce1068333099a133e38f849d0419133639e891f0bca2a32199c20d075e425c24e83610bf60ebc76187270e3e1ca43008301075e425484c8687000217cc10b91a504150836106821587660ec430090a2841b0ecc1d890a3075e08345fe844c815309640548bef07262f1a106c3af0766424c266869b0dfe134418084cf083616d42d685970bb20ecc86290c709d200041d985f30c1a1a1c2ed89fd13c227d4334820d0666208410a88cf0e6e193a267cabd0766431c74a84cf09e3182482744d1899a16b439343ad85860eb2266c4d109e2133427a83b30c12413c2158ec70836431c86280010bf6085c86182310d0e0cca27ac0ef06523552278c3af089913461d990c5218e182482784d1206608c41098c4509d317ec86144e18386005a268c30109a1136e34384d3827225aa268c3b30be608c45f284b5053a41ca267c3af089a00041d985f30462083441191031916430c20183c4899b0ebc22683dd0789132e3a6895a897b1d344e044bb9eea04e480244b387663b1c74a80871de512ae3e4886e89532564381895a894b15c4420449b8dc225b2247d0cb09fe42b211bc621118208da245d1a1117207cc563447585862f5c5bc86cc84d72e2c135839b113d11be0e3861a88d70a2458f40a18462441c05041d383a6075416b82a101bd062e0c58583183511963ba87710ee6328a22dc3c7120e0f12227c8f5118234fa1d6c159045e0eb2226c3b32125112e11a876d237230ca220c4e501b107de1d781f6879b1dc43b986a4823b152408e43c388560f0a0e6c5e70bb2393c0e6404f809e172a083c5a1079a148c0834069806208bc5d94067805a1e42032c3b100ca0eb406c8cd10fa201a48c740658762019443683d700d6019c8924065a32e07bc03281b4887f130427d849e8873092c42386690d0110561d180d6880f071c60f41678bbe14ec649816687fb032c39c81cb038617c21fdc3b320e50466319811887df10b41e143ed84ca178a1e7c0010dce080e10181fb10550ee67fe80ab1f750ede1178388874f05641d343a583860e921dac637212d0eae31b908c875318f484f43a5a2422b7a1c6c63b18ed0e2e1448ca4871328f462a434f876620d2124cc7904921eea02ac34f00a90e1e15d8ada870b1cb4063437b80722c821b9c1c718510d8e35b86bb0a7e0bca190c3f1038e1c1c19040e786e6039a1afc47901f616d4675435581ae46340da419f8396067a19bc02d0a990cce31b87b685b70ccc2c742bf876631d20f5c69b03d503d625780f484bb0ec48a542558a7a3082127c63704b908f61d8873283a300c447441c9868e074207fc58701fd071629e88e282df16fc347414d8c762a3a0a1c4890036316200ac3f1038e00544544113875e1d4201bc08300fa00dc1aa8bee821b444c1c383d4818700cc802409380663fb2005c88909ca474c005815701aa024c06188892226260401c888909ca22441d9800323a6002c0ab80d901aa03040798385057200cc60840c381e6440c88988f5001a307c7a540c181e63d8a049c88923a61394005815701aa03cc4449113115217f47ba4037829a) (ReplayFast.packedGroup 6 0x16d4163401d850a14ec17d8087003a042407b809f13b6025e281813106b1007617d853b02120a144ed85090762021c04b8ec500be00741e18b450a29025e28389da808f022c1d784d506c2427c28385051f6e011c84e401b8036021e1d7828506c2141484e85071f6e06fc043408d8762111a043c3af0116427c26a804786c20ebc3048601208e42643a6847480370a1404684f90a0e051c0c089db00361fa42428abc8037023414284f9028e06041ff850713b6022c26284c3064a011c00d8097010e0d7c1fc842508ee0fb407985fb1a8202fc4ab86e121d61cac86e447792b200244e944258bf6022c7508e990e563a7c6a084f51d2d0fe649e892b07da03cc750872b1d310fb67e3872b1f9d021e77d8e9d1d9e0e9c043892a828f0a1404684ff0a0e13e4023801b037e022c26a88f7012e0f1c1f1840307fe03bc1f786270792164405a89db028e3a747678f7b074e0fe4495414787da0d7c0a384251d2d051e1fc8eb31da2051c76044259d3e39d474382bd09550fe60438efd1dba3ba40a3c2bd028d0fb61f6893686bf3ddc7bf8eb11cde3b6c395835e87df300c2c8891e874f3f2c74e80f31ef502fe86b90cf0e56434a05ec95913fe24f44e989fb0012183c74b408d808e006c14281bf076242b41d380bf168a429419183c3215614546a086e107c600744f38957011a02f47b543c3923e0f1c11680af14850c8e1d890a7011642bc394872b180642aa05fc3a70762006c7628eef214e022c85780471d1e025c04380bf127a1cac85586bb0d6a2f8c31783c6817f24dc04583b1064624b47b580bf017624cc49582f517cd0e9e1d8801b1d8a3bbc853808b215e011c14284c5098642ac192872b00be3a3c04b835f810e24f202fc3b1214e022c8578285098a42ac39584c3064a017c129c3b1215642b42088627074d017e1d890a7011642bc14284c521561cac7b585f30a2a0f140f1841b205608641488802808f0a1404583b10a0a140428484fb00be42bc8538eef008e1314261837f215603bc192872b08160f141af848513ca24f4030806304a6261a023c3b100360a1428290a7011642bc0238339a1561cac18ec3b11d8a0f241e38f6b090210d405985910b263ffc09c896e808f0ec42828ec51dde017c284891f078e120421a8f6b0166164c7ff8cd302b20c7200dc28501160ebc1d8801b0a0a140428484fb00be42bc84590a71dde04c4855872b01ee0dfc28e85e1064a27a41e18409008e050c19c89e5127a11dc031825384a626ba1bfc3b11d1e429c85790ab0e560ebc84584c3123a0c9427e8f6a81ef0ec41428505214e022c857850109f60ebc845813121561cac02f8509006a00141bf8497098603bc1928f6b13b6118c215840b13ee25644ec89d301ee15cc1fc887908490dfe1d883af2116064e1b78461078d04c6262891f06de23741e3401b850a0ec41bf850f003604c404f902b015e064a1acc3590a390e9e27a90a486b310ac20588430a29064e1d890ad050a06fc7df83b1016a3dac83582bd0e5d027e27c850709fe10141f780ef013e276c3f4413180360a140df83af06c2427484b90290a0e3edc26682c30426305200dc37f0a1e0a140df83af09aa075c00d8361213a3bac82385071f6e02cc1618bd7074e3fe200dc37f0a1e075c14283b109aa0dbc2938537080a102c00d81931dde42b482480ef016616e42818fff1f7e05641ac82290261149e24c83c68a1f0a141d783b11d1e3a3427c84ff0a4e14e21bfc28506fe143c27c84ff0a5614bc29cc3ef01de14ce21583c487df130c1f7452f86fe0ebc77582850a1e141c7db909d0166334c7fc81590c12411c16189770a5b02d416a452b86fe0f74287452789fe13e41ff851d86de03ba287c005050a022c1d783b1215e422c85390ad214a066429b84170bc210ac48f8d4121560c942874199850a02bc0cc45158762429485690a7075e422c04590af1a8242ac39586e113fe0c942c685910781143e39584f58dc227fa0ccc3b11f7e0ebc845808b215e0a147b589db01e613d428d85e7033113d604585d50b5a16dc546895312b60c94381895886ff0a140df808b075e0ec42fd90af2116429c856836f09ea0dfc1e385031ed6276c2628fbf01e60c94855850b8e56256227ac3af0762422c1c084d507c61024077850309ea3efa27ec0f312b113d61d880b520d6134615e81471ed50dbe2618856828f32ac0a38d06850b0ecc1d890a30bf60ec41d990a307ba0a12195c3b32196431404584d121990a1614283b3218606fc195836e89d30b544a4436f87660a1486590c3075e113486283b12146022c86686090c0207a4863839f0d320dba195c3af089a0ecc86590c50762428c04590cd09aa182455e904f065614340cc860109061346863839f06df1a1c3a689fc86570ecc86583b121463f0c23a86010e9a431a142c3b107661814851415b8eee341c7b9408b800e182404540d9876608c4827408b81160ecc82780070c0a001c30082850bf60ecc04590c72196431406c90c92186350434386e102b50a161d9808b000e180411890c68117001c300808a8317062c4fc89d10c26264a0c5c18b131a183c4c8418b8c2a18444e740a982b225da045c0070a0a141c06c83af09aa022c84c909b213a3edc7b180b3016a3fe48328bf3057a12ac1b740a381663fe2045c32b0abe)) (q (ReplayFast.packedGroup 6 0x181486585fb218623dc649858b04d23b1c077814f219204e429f849a80770ecc1d890a300520ebc226801108f2021c30290cb0bf6430c2288fc3007623dc2c5826901de43242a0853f0dc201d4069c9ef12ae017e066898480770ecc1d890a3002218248278fc30c0a432c1618f730bf6430c22990c708763a540e380f3150a204c40787770f0e235c00780d3010a055c8628d0b00f500a61d980110762428c22990c7075e113423c841b0802101420182a31d2a430c2168593218a176c763868712d6027434383e30612194c38c803b127100461d783b307620044851844d0bf6430c01483e3080a3a54304904f0c0a071c865805f1f862f5c0ad881280bf004402f80ad07f500a61d983b1214617ec1f080290a22043a02fc3af002211341d983b1214617ec302810f07c20efc02f410f8766430c1d7844d0762428c04f84830c020caa02fc01107660ec4851860521960ebc22685fb21860f8430483e3080a413c74a82bb150a2d8c04488110dbe432489e8b7480530ebc22683b30762428c2fd83e1039a027a008c3b1016a0b24057802920d600441df84bf098a017c046c3b121563dac14684a11f7e17cc0598a1f1ffe3a3c48e8ced01e61f143be8947221e20fc314864280bf0ec483584c521563dac14684a11f7e3b1404683b100be0ae4332405f851a0ec402f408d87623efc83590ad057a017e13b883f01661df48ac8ffe80230b241e383b100520bcc24082c9011a103407590af08220f8c05780b520d6017c0ca83b10ac63ffc85380eb215e3a3c7df8f6b020603cc00890ab0e12142a02fc3b1214e3a3c7df822121563dac081828d0e5603cc02f894681d7065c24f4011876217cc1108549032e16cc857807d0626021407587a7002102361648481015e0ec40148fbf1bd2379417990a5021e42ac1108f6b01663ffc8538dad0432246c20b8e8f0bae147c2a280f304b225444a68955105e16842348687127e04f4046410f890202bc1d880291f7e02d483582f30592043c207849f032a36b42d9919c821f1a6c24083b1082e3a3c2a185451ed60a34079894f12ae251c34e805f8ce22562014c0af05e60b2405a83b3031e18142fd83e10c1218041f18401077e101416a80b3093e161c0ca81970b6616c401b807d0106013410c808504520554087805f0052316a0aac15508be0e6417c8d3482ab1ae412986b4821f434c74e90db20ae2b9c870405f8d36189c384805f021e40348078155201100a67a58f751cde00a40e7410f83121194112810f05560832112c96312ce25944b589710a4212dc11242f38592044605a8110817b062c05e421581e6250a088c08b0762127424c80af078e02cc2408537013e100c208906b1ffe3a3c8578f6b1f7e040c18980f312a6252c10a893f02220db44a042c9875e0ec484580b520ca18243009047213202bc0598fb717e63fe205ec0bf01790b1e334866313f90a164a080611299098e242826280270dcc0e3801284e312041f0426b865a0e5c1a681a8844b11a41124253869a0e5a112c5a70cbe0232110c4c5093d08665c5827104d508562c9834480eb01d401041e992aa256c3308944839f071c5fc419993da03344c141938dc213ba0bac4a912a5059e370895682c30ae407441558e9a052c4f986c51381052e50089ef0d8e26fa0a3ca01135a19844fc413f82b2261a08bc4810825042619786b481ef0cfc2ba8117027e05540a5409f810e14dc04b8417077e088404583b30762428c85790a7013e140407781931ed6164c2c88ec5063a02cc3958fff215604e435a89690d9e1c0c4b8409f87620efc1d990a3016a41ac04590af064642b404f83ef180602bc05983971f7e3ffc1c78399068e0af418982d3136d027e1648252813b071c278409787ba021e00d83b3078e14d42c580ef010e025c0c08609042a1434861904f21963f0c161809d03160bcc4de89b90c26262a04ec6010bb5025e1d983b121462a342808514810f17ec1e383b30762126485140738a6a05d200ec65f00390126323899c808f099c1a1401d8cc626c200dc1bf050a011c1d8801b050a007427c8e8f09f614dc0cc401d850a007426183c707ba012202fc3df12f90126142801d098617842ea80490036146c28e83b1214e022c85783c707920c7420b872b039e42aa00ec04900360a140df83b30762135400e805f1d1e3efc03983c707920f8c05a842b20d6147428084d1091d01ce00e816080bf13fc07783ff078d0076024801b003a0a140df808b09aa1314192805f0a0a06041ff86090c0217ec0f482fd078a1a6424280bd017e01cc04383a721ce022c874839f09964382043c0870e5643ac358905a810f4374358905280e70fb47e5405f87620dfc7df4049815e0a1200dc01d00360a141d88087013a025c02480c90a0e140c2848073214e3b14077805f168a0fbc1918217214a0bf485585150dc2094c112899e812f14dc29a81668093006c00e809d050a0124261818101de140404b4049876223dc0248fbe813b102c04e802080930ec40438ec5214e022c8578285037e027c8158c350432201c3bc833900020ec448f841b1ed602cc0248ffe813f0a141d890a7011642bc04381d720920c7405a87290e5641ac85582b903460f9a04bc3b1010e3b1428d805f045a0f22043c01b003a0a1464980f7013e026429b80970a36) (q (ReplayFast.packedGroup 6 0x3bcc86382350876430c40788d71a12431201ec00907660ec4851860100120ecc861803d218a013482780111de6431c11a8687037226aa026c3b300120ec401fc609214500f61d980091d2a430c01e80111de60ec485191ef1a561824137904f013a08bc4c4403d80260ecc1d88009214611e4138401387660ec400490a30052004400d8013085612142fd884f21863a54259809d1261004e04b8028801302cc1d8800905e600a401e83bf016a41ac7ff80111dde00047b58013215e0c4c01f90ab044215242c3856d015e16cc7df8159024e25e44bf80cf039204244a0403f876200241798029007a0efc05a906b1ffe004c8578313051a09e441d890d007e152424f403f876218ac8534013805200f41df801305e600441d880091dde03ac24f85610252103c2a280af1d1e3efc0bf80f3007d00f600982f3076200247ff80111dde00a454690ab1ed600f405a906b078e1284026858b008242bc0578fbf02b2017c2df817d23760e3c289872280bf0ec47df90ab1ed641ac1468fff12fe25d45e682e91282026c187810b12f1013614683b106260c9c39590a6807b00a41798a8d0026002401e85b30ac20ec48578011088642ac7ff8eef1bd237941d98f6b214e1c2439589d313e227944c3846700c20564083893d027a20bc4b7403d80820f1a009c009076200a42158ec5090a11e42ec85e11ffe00447778f6b029e04e44b1892d00c2018c1998c0112bd0026014800900261204201809e8027004401480af0012334c282801b0116021c2f084830bf62a346a0832503163bd48028fc5017e04fa004c6050bf600a400984790876004405783b30012086c300845d007a175c2dd80b504420bc408181050c1203ec20283a105f619d40c58ef516d641d4868844b20a100260098011015e002476e804d0c0210da026c0111dfa3bd401485d70b7a16bc11083d31df61b8406940098052004c23c8011015e002420287e9146218043048223151a0f1c345804f054a064422e8187006a013405a85bb01a20b5407d8b2700be066404d81210a621dcc23989eb12fe266c19d87c681f73f34054814a8013004c1ed800881831b84060405f80be27ba074ce9701e63dd2068c3b312ae25040548159201a2dac370900a81533f347e286e11f9500260098479002200a40578a8d0c12180422e88710bae16ec05a83d305aa00244ad894912822544363831e801300a454683a7015200447e68fc51f5a39d40e386e113a2264c0048c591275004e00983e0815302a4060ce9f01e63df2054c0a912fe14b404d40a982b2033473c8fed200a273400686b0807f00444a68941050a01ac49582631289004e01485fb0c12004405783e309020efc2008405016a03ac30081030c0a127c16a874f032a16c4009803f1dca3bfc77c8edd058612f201fc2d5007e02a41618977137603344a440a9a08a3fb415e80a8807f0b547d98fcf1f923eb415d803e8137033c06689768027004477e90d51f9a3a7c87190591efa004c0798284811b434474d907921c2022482a4075875e0ec4304908a80530ebc1d9909317da0ebc1d8908b0c0a00a401dc601213100a61d780111dd60ec48458609208e08d432c80c90766424c84e82c3016a0b540dc89a280230ebc1d8801108f200a401d908b08a601d4045801b07b2141427c8507086610bc84f88ab073e0ca47db85911d1a040c060817480eb00a400883af076200ec845845100ea071423c808c80eb0ebc1d8803b211600a400884790c0a17ec84e909500ea023624f8587085d01d600883af076200ec8458451005211e42c5843101de130429f85411ec6426c64986e11d1a255c0798bec807700a40088479076200ec04d807509420efc25f84c5008203ec7b590ab0b7a02d4835828d011a17f482480d1015e3efa068c2b910de20e441f91030efa06cc5668a74811b0ec47b584a11d1e02bc7df810301e603a44a880d1128101d6014811100ea00ec0148381011901d604d8029002211e422b85b500e9026e2fd803b8052004423c83b1013e00ec852845100820f1c20082a301fe03ac21685910b2608840598ec9017e12ec4b7403b802211e404f80290076180405a808d076241ac00884790052115402080af078e3dac7df840f0a8a17fc74790ad01e60af430184e8811b00a4008847908aa010407f849e8083162c3f0403b802200a41d8803b0082162c1df84bf098a0a8c05a906b015e02341d88ec51ed602cc66e8fff029e134a020c01108f2027c014804108ae01d62d7849e808300440148479013e01d41e3403b802211e404f802900820efc01d807588a210040ca849e80770ec401d4041802200a41d883c70b1612fc151803ba1521a1c8534029802211e41d983b12146114401485fb21861814865803b008203bc03a83af089a0ecc134853f0a82059c8644075875e0f1c2264041875e11342c583c6807700ec1d980110762428c1d7844d08f23dcc2fd90c308a6431c0559003008210b42c990c50bb6136c763404187660ec485183af089a004423c802908a203bc0208269078d01061d98029075e113486483c707660ec4851801108f200a42fd90c30c0a432c3708609209e03c403a8e95038e3dcc250853f036e27444c99033001224ec38c804101362da40d44075876600ec1d7844d002211e401480ab20060ec485184511ee6) (ReplayFast.packedGroup 6 0x1814804900d015e020204ec0011c6d026e0008c6c811b12ac794408b816a400a043c63b201102066e18f9680ff000415c8c4b1e5101d66558f2880e72bac79440718bf63ffa031c00102c901861f98ae680bf08d409d405b881e1182010c5410a7a008202cc2c50041015e15d82b91f9901560bb807c809b00048d040498422028201dc23121c500de273911323a6440c1eb843b00e100a631d800980021e42003c00116ae096c2e24001875e00241d8908b0c12411c000805720c9000600385f300020ebc004802904960ec484582bb003500a61d78009009a0c3c051401b8c0a427200cc5fb2115002602683b10be6006401480b31ffe0024416801c8013006c02680190762429c03984c52156128401480370d5617dc39480070012083c326803b134a09942f68487078900de00c83b1214e00a40398f6b0942001c00480010be623bc475877d221e031c104837d026e083c02c8ec4803700641d890a70052013403984c5215612fc26184a1003642b40038009000217cc85283d30dc222844eb89b511d62ba48878c6b13fd00a600c83b1009a01cc26290ab1ed60a3400ec0b520d5006e026801900120ec448f90ab1ed602bc05a8fbf20d6199400382b9036a455c43740198c0a00240268029003201540c083c8803300640c68009009a006c55e80370052040c2fd891f07a6180400c86090bb601240dc83c9098603bc02f801d06f20dc402d80fa803b0124026824107360e8415680b50039016e026817b06e202d402d405f834a069c1a4825f04820e440b54049800e26244d689ab128a02a430880e8803b026c0c583e305aa018400e805b02de01244f68955019e26f2024c0490cbe278c308898e809301244ca40198012013400c8009009a00a400d8abd006e040c48f805f011613fc1ec832501de11fc23e85fb07a602f202fc009009a247c01482a300aa03bc09185bd016a1824004804d005217ec1e9801b157a00dc0818601000e0b5407d805b034e0d245e682a70722091c4d48945019a25ca02dc0cb0552026c11383fd0e7240ec146902680ab00241ff83c4806f02bc026401d8bde02a44da401b801217ec0268029123e2af41e283c907fe130c077801d00aa182400d8601054600dc0bd826100fd006e02680090052006c2fd891f05fa0f143028609157a02bc5ff8007014e26a44d689450152033c02b82d51345015e05a804c80ab002455e85fb07920134014891f078a0ffc261801d0166015402b401d87c60134003826d0832050c30082a30c0a02d4304806103da0e4412080831356269c0b7801c809b0ecc1d890a30c02431c1d980090762428c1d7844d0bf6430c55e8e95009a0f8c00390c515ce13c2026c009075e0f1422640498c22280201dc009009200ec324864d13a900ee00489d90c9627ea009c2891ed5001e02f83b1214e00ec00483c500ea017c02680130cb208a41d983b1010e001c059808d08c611ec2448409214a1a1c4f689e112720b1c2d080631dde1124040888100b605bc3b480c90d7e13da046c05f010e001c37f83b100ea00ec004891f21563dac1e283c90a7a130c0268013076603bc0cb8597016a41ac146808d214a1a1c4ea89ed13ea26cc2b9855906ce228c4fc87690a4a064a046c05f0762002401d80751ed6247c855828d015e3efc1e484a1108617f474781612091021e02f83b100ea00ec004891f21560f2426183c5009a004c32c90af064a1cac4fd86630cc22794501847b17d501d602f84ce809300244d080491331017e01d8009078a17ec304801300be08c4828405f801200ec03a85fb04522af41ff805f011a247c014860900260f2426180ef015e040c30280b505aa02742dd85bf0106021a04ec04d002608a40f4814701f603041d3409ba0a23dd481a8e971f8a070410a40758076002455e804d00ea17ec00983b30136430c74a809d1321026e1d990c30d0e431203ac60900e9021e119835c80eb00ec0048abd037e004c03a891f016a02bc30282311d02416482b90451e963eb414680ec80f701ec2de8456809b00ec00483c50076004c32c804d0806335a03ac0d900250136009804d076208c4824404d807600241e28487002619642fe85da80770ebc00980750462411a009c3af0762004c01d908a8027004c00483b30762428c85480871086247c8528073009a40ac04d81bf034e0d241b383b121560ecc85185ff0c0642b482486e1035a26fc176816a813700241e283e307620ecc851891f2156210c85285ff0c0642b482486e10c3a23348cb8bdb17ae0b92026c3b10766428c0398f6b0942002448f90ab10864294148804d0762070c04bc6032091021e00480870789013662488050e8e2284026408780260ec485485f700260ec404384170766428c004891f076242ac854822908f6122485285ff215a189c370893b13c6018c03f8eee810f0ecc1d890a3001212fc1e4404d8bfe42b2009c013010e0132046c91f0c0a189a043c609001217ec1f18405123e181405a860100c101ce00483c880c30234871405f801213fc03983c8809b00241e2403d8c024342014c4bf08020f02009c3b300231804863400987660ec400490a30bf60ecc00880091de60ec485186010c121814863904f219608d40098e3911b6057c1fd401387660ec400490a3002600f4014840507c218040088609209e))))) (q (q (q (ReplayFast.packedGroup 6 0x33480584af04ae452c2fa862100ee16643a3886b0a4a185435587ff0aea10f463d40cd800202040388073037e06942ff85f9200a402410781a705063fb401386051ffe1afc34d8b591fe6401c3438d8b16ae097463b88cf083644f40d682b50ca2226c13c81190afe0b6a060c001022a1cac20d8bce80e700040608ff31fda3f84039900503863ca41448ae115be201c101878e818300040388027015a3e5c3028fff008203041f18a50818301040568f97004e020403886051ffe13941a883c68083010403840bf89ca0ae4418409f800207e2044c4e5002901ce2fc807180e2020403980271fda40340448ff301a23ffc47b8abd0b1617ec802840505763ca407a900b098e027c26a83e10c020a8c8048edf22ca0f9c407820f221e074204fc071010201cc0138fed201a02247f980d11ffe23dc25082bb106212441418889034e440c552408980e601c480680811fda009c24680ad1f2e139c1618f290112401404f88d12015027e14e8b591a4206fc4818bd711f2204c25087fa81132dec4218b4505d60a742c589070bce10d2039d00d1fda02247f982bb1fc201cc8068fed01123fcc15d80271fc201c40408b450bf612847ff84e31e520a2441840899fc20204013900d1fda022480281c3015a3e5c1618bd70142204c44780cd17be3ffc2508c2b190d02260388027201a3fb40408b450bf612847ff84e30ea630e444488f3015a3e5c161867f0d9a19a405f4071804e40347f680811ada35c473c809f00e2402c0608ff3057603447ff85fb200a02440e380890dc2204c405881101420f8c1fa83f7111e1be437d913d0562026c1e38bf7229a17a436484a10cb60d6c26f84930d4a15d445640d184fa0362060c071201639e47f68027018240140e380ad1bd63e5a060cfed004e02042fd8fff09c603040568f9705860434643888910ed03062fd8fff004e138c0df81a71e520a0c2578909112a221c006889280e302047f68e79004e03447f98071200a02440e3881310d603647ff900700e240147f6808105760f9c1078007018101c60408fed004e03a40df8bdb102621ac03840e981023fb401381a705062ea441c911300e301c406cc20701a723045b640d19cf23fb4013827316b23ca461781bf019d027e7f68e79201a009c7f081c11e52033c620809e819f139c1618cab231a2f5a03ac00100e901ce0399004819b18ec060c601201102860008152811b12b4794408181023fe2045c3eb0619020601c802680ff18dc8034027804e0334000808b019e3e5c0508027169201062ff8086804f022c05080811ffe400c80680410182009c2fe81d7200a069c14180af1f2e0af42768141011a0f8c546900a804f02840608041011640340408fff00fe400c7f682bb019e3e5c27683e7004e4014046900b098a2a3448f8251081e102c075832c804f2dec5a282e9004d0306020808b201a02840408fff1ff2033c7cb80c11fda17f480283e902820a0c60940c1a01a02047ff80cf1f2e13b404582bd1ff2028402080d1200a0fa44578c87018221a2068c2bd16f6078c141814104ee0f8c41c802523a603c43c6407585761e0c3c7887b220620fc13a914c8083022c80680a101023ffc73c80411fda033c7cb82bd09da3ca416f8cab200a474c0ec8839122501060508e79011640340408fff0576033c7cb84ed021a20e42a888130f0e01d2013c1e310861044175822d0082121401340a98002216c52f40a1a0063f84050808b168202bc7cb80a9200a2a84066c6071fd902a62fc80a19fc202047ff900d014230340548ff9019a402c2fe9005019e3e5c15e84ed1035033e0579002819b02047ff9003151a3ca405783e3051205047cb40a9a01a30347f080811ffe02a480283e901023ffc8018f29051205045a540a98bfa02868068fe11fda022c15d80011e520a2413b887b1072440c0da8277106e451c0f981a080ff01fc30380a92016028406790048153403406680a900fe02047ff900301a23fe426280b510e617f41e38ff312060f8c05786b91f2e0a0c32040d180020334054807f2006034460980b50c060a0c7f9838d201103460408fff201a02a403f84d51cf2212c4318869225a44f4158808b0d961b7c2fe900510a20c0a045c08b1fe5033603f860701424014066900b019f000426a80a9201a17a44798a91200d03360668ff9201a3f8405480811ffe400c2628f29016a0f1c7f980af07c60a243208f96819b022c7f98fe10142401480680811ffe0fa405490031e520a243208b4a8197000463b40a98152181c03f40a9a006022c7f9900d057a2d2a050c5fd00ff13540408fff20063fb405090050152022c7f980cb2016023480685091f2e3ca403f886f1072444c88185ff07ae06d433390088197032c7fc8fed01424014054808b1fe601cc7f080811ffe400c26281e505b202bc434886d09463e5a039c1c300e5032e0458ff30152028480280811ffe3fb426a83e9115e32840a888691fc203060df913d122502a60548fec802b03cc00a40bf8bee4022054d0030152302a05ec2310f0902a615d82b9201a14247cb40a78002129a03bc00100ed02860508fec8147212c0968bd8814317e42fb900d09aa000480480811ffe022c7f982bb200e18cc57c823d11760ac443591030d9a0f5c33481b4813f005c7f940818c1200048018fed0c02) (ReplayFast.packedGroup 6 0xbdc50d423d8f4a2bcc6ae42358296090c64141f783ee0f3a0e7c2dd046a3d8c0e79064846b00b411a81cf095a08de0899076846b040c3ee420d9ed641ac55f90a681473a548638033041901e60e0823d05122bac03c863f01460ae420e8579096213ca117c26320ed07360e6800880ef06fc03b41f5846e2a9a0a3c147215507360e681f50af506b6300907882cf070413e41038c6e3dda017c103005e06b47074103805e009c081803101620bf2081c1670205079685685ff2151076631b82f8838b0aec40a80a1152e048a0d6c02f004e027c0c0c0ab1db9059e018822f030201a42a981c310260b046e685f902b302ac7e2412b806207941604103806203344098829058209d4853860521b90276236884080df1bec085406d9dee1a541098102805f00bc036806f015e02d40e2831280df00bc03680af016a0c4c05a824e805f01b404e8167005e0bcc77a402f805e05640178115236e092c1238445046a06fc0958ad500dd059e04e81d9005e2ae4436889102ce093c0d680ad0bfe0a1c14290cb076e4352143cddf1f8600e40698c1c82cf00bc06e8167050d0a967bc86011ed5027604e81c51dde0a943008ef8854b3bd40e186591db61af40d041c5805e0a940acc1ad0bfe071204ec09d1dde3bcc77a8601038609f477c409d805e048c8e9809d049e066c0ac81ad0c0217fc85188ff2159066e05682e50c023f2204ec02f0cb2059c04e830320ea02b47e282c30c0a4352036c06d033602bc2fb80b505b617dc05780b5091a0ba42fc82fe85d3314406e9078833702bc05a819b0bee0b6e7748edd17e63be20cdc5f7015e02d401780cd102620a40cd82e90eda17ec7df419b8bf641aa036c06d03360b6a178c39d17510b6e2fb8ef905563bda08dc11b01b1066e0cd802f0006224443680cd105217dc056827305b600e417880d305d203742fc867c85e3307406e909885b73f0c06e90c680db0bc4017806d000a0c22036c31d00da00bc0668003024220fc44887c3003217ec8518e8f20d62d1425082db1ed501b613985f7005e033408a8813236e00642fd8e8f05ca42a42088159046a01b4614431d8072387c85143139db63b7477a8aa11dd10c360f28bd681eb0c3c07a424b8496059c74b43098bf63a3c12585f721510a9601781d0838b048c88182a503862f6c0e28f7c854b3dd415290d485ff00bc17f80dd0bee438c1528f78860742a40b390a485ff3c3c1528fcc85fb0454887827520ed093e01780cd049d0bee39085890a250be62fd90a685e700cc0e28eda84b7057c77b41ad84b643420cdcac1107e20a4017827500d241dc0d6830f033609e2127c22f102620a412741d99dea070c77b869503b10bc62fd8eee85d309d486c42dda0e6073c7b942db85120e12032c4e50572019216ccd250209080e14481c304050b2631b810e858f18dc0814203838a080c0d0421787e211ba104c21704110b162aa8faa855b071c13242ab86ca00cc11b4261806608c4130424f98aa093c84242a989ca20944e28388854b0a240c6c2bb031906b618781ac81a7034c3a942a38c7601c2142c4ed075906b613d81ad0409091e017824684fb00cc40e8813183d09d6117824e84e318cc087426f98aa09b60fa800884cb08c431d804c84c718dc00442118422053a0bec12d02f9074618781d084c3079446d425f8c7608c40cc409d805e027212dc1c300d1096615781e50365094e31d825180660022125c1c1048f079461442418642048a11ec3eb146e19144314237819a20a2113c2bd0195089615e80f48447033441f421b8df2233c25083c707920f8c20d8616842b09a435a420d846215ea104c10f040f1e5457641f9819a2bc20f9c21300c507a6144827683cb033440941d98216451c64441d184620642000c001091505b6000816c839f000423540678002019a0e6c00111d907260008874838b00041d24069800201a20dbc001224506860008ae08333000445f419580020bfa0b4c00102d1064e0008732832300048be40a58002029208cc0010231063e0008336831b000443d418b800244420c4c0010ce5061e00082dc830300046cd417f800235120bec001103d05ee0008d4282ef00046d141758002370a0b1c00102c505ae0008b4882cf000465d416580022aaa0afc0010f81056e000868882ab000456b4153800222720a8c00115c5053e0008afa8297000488f4147800219da0a1c001142904fe0008dc0827b00046c541378002188a097c001199104b60008a868253000457c412780022062091c0010f050486000877e822b000489841118002463a087c0010dcd0436000914a8217000445c4109800222f2083c0010be9041600088ba80070004001410380021f7a07fc001025d03ee000914081eb000489f40ed80024582074c1c70141036640988da819b00043c740c1816a02bc16a40a780024512046c3e3030501fe15d80a680ef0f8c455404183820282013c07f0082181c013407189c608da013d00d00ee3ffc01384e3046e01c47fc4081965608f203bc609008101ce0008ad080e3009c0208071200a18247ff808d10b101c62fe80418082000403880731fda17fc5f0900880e700040408073037e069c0d28283041e01dc80780cd2016452c3a380c1200d01de0008073037e069c141802700e218147ff8f290dfe17fc80485f9200a)) (q (ReplayFast.packedGroup 6 0x181481c903d0462046a01bc0011e76031473e90270162009c1c180ad006e40f42ff903901ba3b8c0198f3b007240a40908003166e1eb444883e315ea0f141e3903b083601242638ebb00b204e420f40378002409c058802707060a147718037006603f2062c001204e02c40138383038e0224815860104fa40e205ec0ab004d01ee43491130fa2105200bc11716fa104a008c4a1153500060008011002e430c7ba80b300f60a2400b8011004e030c0668ac4817300cc031c0b3004d005e05c81c300f6000400b8b1d017a18ec0c38062817b2c7418780330f12084c59c40178172070c00b807a8173027c03dc07b002241d4000807b20e602cc0138033029e0334409826e80f702c40138033019a204c03d826f029d003e079800e80f702d40008011218500be1908e86802b0a5403d4001802a00bc04f80010406070c59a81c5069e00f67be85ff1ef100060e18001002f0a2400b81a115be201489e82790c760c3c1de85ff1bf1000659a82a500020742017c015002200bc15c8f75051209dc41b91471162433a017cdf51eea00cc187828903f1005601e81c3005e0364062814309ca005405e80b9004e02c47438ec100020aa205cc4e5038600cc0918389029e23840db91d3045207c421d808302ae03fc05c80d48103139404088c10c41050e01c8c1d185e04fc13e886d1122034c6ef40c5807a070c06c814702ce033c0a180c50c0a372a0a1c1c3019e00cc13e814303ca180486c4167807a070c0b3802f028e03240ba8027018a02c474380bd080a23dc0248ec082eb00cc1c4826d029d059e01c9065211602c4300802704fa42620a3c1c3185e0b940a38c2f04fa066a0a3c34f035903666238c11006609f40668f79102617fc5eb8f7c807b004401790751b9202b47e280b1018603340918829007a00dc86a85ff01b2434201ec03d01b30d948674001838600040fd8201188902f60168210814f026450d40a38066009a01ec03d214901e67b681af1ec9018e64f85ff1aa101265798a1e803b023c004401998a202b46ac4011803a0064024801d00c617dc00c801100f20c3c0f980a3015e18ec5f980a71f9501e600880190bf6051a031c01d0032061c024c027016602ac123401d80320044017848d0072007402485fb017a009c055807900c617fc87383bd1b0e3df2031c27300c6093a05ec30f00660d3c05185ff0312439a051c5f921c5012684d828b212e084c163401d803209cc008801d0bf6012403c839d05e21abc28b4079813e2f72024c5fb00920e7455d4049a1560c3c0ec80a6803b0aec01c909b05160ed40654019802217dc00c8c0d18b6007405a907b0522054c83b40458bfe41f200cc0450032004401780790bf60a1c0244079891a018e4218b450b16241c2f38af308690126062834f03c90116008802f00c6303462d801d016a17dc83d906500660a4425c80bd046a08da00ed0730bee098200cc6bf0bf60064022801c803300642fd86bf005e012403c85f704e901e65a284a10ea622244488037027e30ba024c2e50bee05d485440198d7e00640b380458bee036200cc039183a17dc0ba90988023006402285f7031e00440248199014602bc0598079004d028e2fb90c701463a54118825f168106665a284c50bf2432a024c019008a0aec0248187004e2d040598aeb03823a52024c045057600440c780190bee00bc5a28411033213142638027218e008c02480991d8d00460c78019008a07340e781f7004e02cc00841cf808a00640c781cd04e600bc0fb8027168202cc055828921963f0c0e782b91d8e2b6404c8243047907de2fb81f3015e01e62fc807883e7431c31d8b5c839b061c0138b4101660a240fb909283332aec0198553107d063e00c804504e617ec85180b3041a009a03cd0e317e63f3200cc5f7031e00642fc8e9f1c6a00ec0cc4019831e011400c81f3073a2aec01380ab00f207320c7c045003207cc2fb8b4508221284263824b0bf200bc71a803b031e3b441a580990046009a125c2f105761d4c14488891a4a3de20f9c0390bee426431d90970212042c082910f228e440c1b288b1165a0ae459a40198bee00642fd824a803317e42fb80190bf62d1485490ad094208c42aa867f17b9011602281f2803b007485141f3981a17dc1309079006607cc83b4261981a02d486382ab21890366606826120f200cc628907d0462154c06c4261981a02d405690c7219609846ac416782ce02d4832906b02ba41da0b3c31d212501160b38063008a17dc143c5f904eb01e474d82a31d3d059e031802f10862d14208858b098e059c0558023143e2dba0b3c063168a131c2508411008a17dc01780270bf2059c3a9813f1121059e33e8e35007603240c78a1f1da1018e01c85f720ca426405880270066018c1099096808b17dc01780450bf6031474781672151011600c85fb10862d1420882e5018a106c26380c9143e01647b58ec5010a00ac09c80450241006601c801884bf0a243c2424f817a093c0e681c115d60ae412f8fc8849f39bc12f8f7884973a3c12f90a8817b3d64743907b20f20a4405e41f783ee063211bd065046e3b020e6c09f1ce901e612581cc8023424c0088e951ee6380c6ff8289070e01e486240119d2a07047b990a315be20048818c1f0021092e0e08001040207ec50b4247813e3f0a121c1bf003e) (q (ReplayFast.packedGroup 6 0x23c058824e825318dc86e40dd81ba41cc30180dd04a6181c0f2808f02522d041448255044e2c82094cd6904aa43ca06ec60301ba41ac06e803920ca03740948a95030a00cc303907d0da6042408384a1221e1c3c43583c707920f8c20d907920ee0f441098922830b2a540afc0270156081c7d940dd844a0634112803901021bfc04781b702be03742728107030a1884435888f11ea125429484670b36374c6e784a482bf057c84b40dd804e037405582551e1906de0478225036e081e27281070c4221ac13541b7836e0c3c0af810f07163dda0dbcb3504aa326a094c1292049063685382551ed5062627187d68103182404040298052431a040c6030102094c0c480b1004e43340c690c483130624040824a831b0c540c641898c0602048398081219a181c70e80ab036e3f040c490b4836f02ac18890c71f8606dc865418d8066081a040c6090c06063404080b1111a42bc013827305ca42a411a86072159063604080b10146180c6e380e4810300e4040908b031a00cc01c83a90fb90636301803920ca00e4013909f213202ac1888fb7036e181c84e40818c060204130825f20d63dac33d90a68103371c1a582611b8e097c0c68c2f171a020483b418d831a0c441368f7901023dda136c28904f220e441f9113011109ae250887f078d063605e8311031a3c3a130c25f04c241c47b88255217509866e3834b15fe439404090de84bf180c11242078426081c164425591ce0b220fac03303e9094e094902c8423139c108415182a240e2127c0a30fb9092e70e81248493181c86542478132007a121c0f314f508f63d48caa846f0fa41f58e9684370a8435d41518cb2086c05880270066054481b4235862a18e210dc225003639f410d82250bf640d4156901e844b04a48154223857203a210dc1290c1240aa10ac6f1042904a60949039016a409c057821b1f46018c5f98607203d086e5d6806300660c3c81e863b057a13b421c4129825200e481941b789da06da094c1292051084618881b6825340e409490270c7608360588124825304a4246820d203e08447d18bf316bd08460578128841b02bc7d180b3004e0c3c31d82250c0e40f20c5c7bb004d04a68198129203e08c40c58fa309ca0ae41aa8b2d22060e8c79d418b8252407c118863b0156009c18780ab0146062a094d033041a023c81b903b025245bc00480331e762bd45f4420da066023c81b85fd0c0e40d481e813d04361b4a104c6370411036e1e380db0d710826016820884070fc457342018066088c3dd41fb9c16043a0fbc2b911ea139403d41f3895e30920f8c4450cdd034e44880d2805700ac08841d1807240a20e0c48d006d06be0168c9882cf0fa40a7c4ad108900861f4805e803701fc0e0801b20e618248228c2f0072419420283c70c0a1284300907d20f208c433f401b8382009c00d814f080a0f1c1e286050b1606bc055802103e2015c0b38049086906be0a78405078e0704250807f0c0a1824827905903a231c4716414f8382009c03f81f3035e02ac04f8fb6803701fc2fd801b029e00dc81a414f8002006e00d84050382009c0fb83c70156053a0fbc07f09e1053e3028609094241640a78e471f59073603f81ae803701fc0d7801b03e606ac35f85fb039907ce03f8609035e411a010c021004507c62f3848500450796047825083bb03d412841d98c02371a0e8c63b1099073e31b90c4831b0a240c641cda13a411c84a9065205213847b1407f815e181403f41c18066180400e41ad884600220c8c0b3024901fe05a807e82ff0c040bdcc7f021d01360e3804c829f05fc80f41258146002207ac63720ed03b6187802680ff180403f40938c6e3f1a03fc0b300fe070483c407f8166024c03f90e301da05ec013407f80fe024c11880f5029e07347cf830f0066064207ac001024a03d40a781ad1f3e3c6c1248fdc835b18ec0b5414f8aaa009a07ac4c501e904960138bf3058903d61e38bfb07fe053a049c0b30c1241543048093005101fe03f8fb300fe41e405980f500fe08c483e88db2206009c019812281eb01fc3049043024a3faa03fc60901ea01fc7d78fdb016603b67ce830f180e03b203fc0f51f9a01fc0d680f58c1203d404f905481eb182405980f4839b2fcc632901c81eb03d482c8bf3004d03d631d80f4838b07740d240f5857a03d401341c3805a3b420e0c253004d06de3a68680835b18247d641a18c0a38d20cdc60520b106660338ec082fb05f483c418f811e01ca0c6c279227a04320c4c311044905fe1448f4a82eb0aec050c0a1170a032a0b3c04f07cd058e4098829029904be0978b8502fd053e1ee80ea828f069c53981a8828706345c28bda823f058c452806882371e4c0044117993a041a07ec59104d503761bd83b881b3162c12a40d58c762dfa062c3e906d10226447844e80cb307c61f890a806f000401b806517d202248158601207218142aa903c811300040328be9006600048198039205200dc0328be9011240f42ff81d12071022640a82bb09c60e744448123023e09ea032c001206600dc79d80392052019481580891cfa23dc30284a1207a180433f8231207102260e380cf0c0a40f2032c2b90192000479d80392052019427280891dc601ec73e88f507c60f1c02484a11d7600b43c54037800240cc81383830162009c01b902b0c02) (ReplayFast.packedGroup 6 0x67408d402b9d963ddc145802a80d30dbc2b0819700b614ca021c0df043a071200fc1e30e6a2dec1a4801f04fe0bdc461403d84fe286a002c02900360012016c0ed01a90016048809f0c7600b401480050112033c013830f00d202fc0c38111022a0a0c0be913d0e1a443c0d4827b041e0ad4102822b007a05a409c917701fe010c23880950f36167c3fc8170819f00b40448091013e09bc06780750c7602bc6ec40cf805a023c05cc5ff01a102460168009011302e4044402d8052006c016406980d22e1405f402d812200b41da4091812200b414380e4812300b41d5802d012205dc7fb4091813e02ac7da402d824200b404880cf0312027c08985ff01720444066913d102607fc0578eb68227027c08981af0145044e7648ec71d620fa414840cf812200b42fb8188817f0c3c0fc4091805a048405f81910122039205fc0290e6a2dec1078283105a17dc05f80b9013e03340b1811c817f2dec14180e5049a061405184ad017e06ba016c1211606023c581802d022244f40668813170617fc0944091849a3ac40b38ec880e70a0c0a9402980523a1c0148e5b005a04bc73a80ab004e0c3c1048e9880cf019c20b40298226033c0148caf019a048c0b1807320f217dc01740738bfe04ca014c029012201cc08b8185019a204c0b18143007906160168eb0822f045c05180cd102620fc0b18143031643842ff90e6822f02ac08b80b30111045e066812f1026058c0a18dd880df18d403781f28123045c657811701221804066816320f1045e04880cf822e00b403f80a31d8e3ac42fd80ab1d923acc0e380cf0c0a070a08bc6010c0a023c066812f00ea058c69e8fdb0156406a048c091022703d40cc40918122044c08b84c5123e0f1c057822d090236b421a82b30442177c35a851b0dde105a08bc08900ea045a08eceb901563ad208bc0cd02c604bc1318117023a17fc0948d3d203104760478d3d202d045e86c85ff01563f62089c0910226131448f83c701fa120435a85430c4a105a089c0910f260024044c02d01463b147588ec701563acc03dc2b909ca01ec0448214812300a4039c28700d9019e2eb85370ada0882014c07300ce024408e806700e63a3c72d8e6f00521bfc0a284ad04a2041c4228c3b0c4235f43be846d0a46166421082b7198e2102014c07f00523972048ce591cd63a1403f8e89095a044c745406780ce3b040398067012200b400486011529024675f802d00060b24837406780ce02440c28eb1095a18040c481170bf63b220c2c07f1d8d024601680cd102620fc300800903fe0682014c02d00fe00a401680cd107e204c03f85ff001207fc865406780e63b14039802d019a204c03389250bfe17dc856809121490476039811d1d823b140c286011da601fc1888ec71d9a43fc6328027035f02ac759411d80e604740ec8066823b389c0334073835e396c0d782a11d0e2c0c039809f023a17dc11b41af854206bc760809f015e3aca0d7c2a103de03d40d741ef87d6027c08ec02d091a07bc3f9886109aa0eec05984a1004e127c187811d16850a960e484b918dd07fe15d914d03fe06d2150c2a1028a0a845818e5a85430a840e782a285430a8431b83eb020612b41dd886103de3b2a151cb031d8d0a861f5814f035e3ac20fcc03303f10a46256855685171c4c8ac401f834a0d2413f801e850f00b476142859dd2017c83c427d84ea009a129c76104a509d603f826f81563efa136c40720f109ae10e81a484c343740958ef684bf061c86e425b8c6e05da09ec633027a1a1c37c88cf0ca218643948d9e83df00b40f7425385f61c9a127c16b1f6d092e1258ee8849b00b476340d1839e0344094424b81ea047a11ccef301a23bf211ac11f1dd108be18880d4844b41d41669078843341ac0b58fbe805f41ac83e802f20e90856409883f0aa1084e87590cd215e034483f41fb8352069c10788b483cb175c10a405180a2004a09ac4830431034e15d8815026a20e4444886901a645320cec0b1014505564258ea280e718ec74d40138c0605540ce801300e61af45ae419d811e004c0878ab900e505560aa86091ddd05563018013011e0554039c0b1004d004e03980131dc5063e2768b810e8901ce0098072831318ec76641858c7a18dc76a4013830a3ba400980b3031d004e0c28ef30072004a069c2b106020622009c013030a3b9c76c82551dd901b61da8008802701b40098ee8810f000c069406d802600c4117401380da180c009819d0166021a0cec1851de6063c0c280130c063be40558edd0da2081a0c7c18504b6009a0c2c603031d021e0188553107e00247178ad3010d034e43680d280db3b6c144806c82f7083c0bd417d9da217fc76641538c7a07ea0a5c545082d04fe00d8e868027004c835860100263ba4009817c8267033454a81068027182481586091dde182401890a70426004c0a541219d8a345c0334073a37a01ca07cc28d1019037605180e481030fa40a040518c12180c028405d89da432a028c18521460374058818504a609cc040808f004e028c2fe8019218a04848a3812323a60454887813f11a621b402e81ab042646b40a98aed0c0e2acc0ce828306020c14185824d05c20a0415784eb0e2a1ca416886510266082c11c866300a1012607c8048836f0f2407cc4c901f106163018184831b028c00e418581ba)))) (q (q (ReplayFast.packedGroup 6 0x1de86282031d2901a62ff90c721b201ec12d8df880cf000c00c81ab20ee41d483c86870462080c7438043072600542f181e7037234ec5fa40158ebe026400a836b06ee01f405f85af0e4d017e2ff8003000a00d404780190356247c26280b3008a02bc21583c7004e0f8c20b85d71a6214dc21f81e508ae1ae438d829f0dba0a4c16780e703da0dc40d28083041e07d402dd077050a41d201ac5ff006a371c00c8059a0d601560b5817717b900d62ff80351b8e05dc0b58aff045e37e201acdc7000a006483b907520f21a1c01a906507d2017c7748055003241d400280af002e3ecc7438c610d46085a01ac01920f241fc01a907304e2081c3ca86e3185d00d600c9075000600d42628ee9078e0f8c02f4055829e41ca015c005000600640154043805208746d78042808f015403d80471f9d015686182231f85012e750804784ba0c44480402b805608d2022c003005206ac00c891f098a0dbc059842b078e04d4207805b00d203ac2da85b70a02300c39f80430726182c01480450d0a038c025401581320054894404581320c5c011891f098a0dbc098842b01d616e419a4035806a00ae04c8029016600ac0f18017123e131407e821b0346227a01ac91f098a0dbc059842b00ce0f1a015c0af014d005e05780b30132317c00b80588047026418b803501320c5c01580230816016c1348856806b02dc01a81b7078900d6215842d01de05e419a402b8132115402a402983be2d9200fd065007241ca001c003003e00ac0148035039e1e4c081808f076a1a5431b803121b609840968111051a05245d540358006043c00f8029013e04b412880468057007c0158087020618dc05990db0402009a015c01f000600a600c80f520ca318c774401f8006001400f8029008a00ac0e78039076900ae0b58177004e2ccc00c8177004e006c01a80ab0055012688191130ffe01dc0d8402b82d63f0c127823f1f96351c6a5802b1f7d011600c8029003e006c0018005006a03d46db8f591b7641ec832907320d607ac015c095013900a600f8003000a02cc0518027015e32b41f18029009205da014c0191eb241ec0159064803f000c00f8029008a073c3c98103011e0ed40a28637039a436c853828d0116297c094885d029219b2022c0030052027c12880270156093c73a8fcb1e1e07340224029803203d483b8e871eb241ec83280a902ba41aa00fc01f005201be05780488053000c014404581523efa014c09f02ee009c05582751f6e39d47e580a91e1d007e03f8003003203d47438f5920f641ac05490648007001400c80030036007c014806f010e026418b845b07c61044022406f811e02e468b40458032006c0bb810d021604140b580271bea44f437c88cf2226440c59a8c9b17ba02ac1ea8b831f863f2c6a38d4b09ae1ffc037825708b20b346ec4029803e000c00280890166009c0bb87930052023a00fc0190006006c07a906b003e41cc082810900e2081c881910f1f6602ac051814d1bbd007e00c907701ea000c002824b003e0dbc00c801b20d602bc04c80b31f660c5c6618a1f08360f8c08581050df2233c8898225048a0112043c17702d6047c023c181004d000e0438047000a00d4001808f0c6e01242ff825f0179000e00c810d02d605dc3898747004e02ac7e180031e1e3f2c48a84af04ae17ec10c828d01f6137406380f70d550226036808f0d2a18dc2ff812b21b9021e0578047009201b60bb80628093027c0494003821e05ac7878e751f8a3f2c001804d03fa03ea023c01901ea3a1c0239073020a002488180a301563ecc103906b0bf618041369074808f006407a819080572a4c46c4029815e02cc1b7809919860c5c02c833500d2036402d85b9093d007e05782ea800b00640028caf01ea00a400d80e520d500760f180a7003d00660588019014617dc00e4019805600e400c402b8162028c036802b015a0a740d381bf0352083c00c80cf016206ac043808f03f602240488903008e23e40248ef91dee04f477a4089815a0a740d381bf0162028c0d5814705de33341838301104612d4881823100762f5c7e4408780560a740d386990352022405880b50356180406a802b053a069c05880a30356051c17780db0252021c68b40db999a0c0414e817b03510066067802b0162028c14e80b504e6432c0d381bf061a006206ac091008e036c10e84c906321d843938ccd0ad20dc42d78684819f0224015829d0bfe06a40d38267037e023c05880a3019e0b2c1a182591999033e14e81a9041e06ac0a3817f053100ae0678089005602c40d580a301aa007404881a9034e03b4023cbcb008e0e3c0ed828081db087410f80ec81bf06fc00340cf816217fc0c6402b81120a6c14b80d50056010c18c80b104a60632015c02b011e0832015c601019e0a0c058802b02063ac45818f6a8057009c092863721b612bc01540cf8162037c05a80ce81bf035414b829b0112037c02180ed8632094a06fc0b5039e180405a82a32145035605880d50146048c092808f0c0217fc68b81290c6e0c8486740d5828a0832067c02702ca431a05fc29508ad02562568094813b32645a9917f108a35f401984dd09ae15cc04e40958c7a0a940e48b5322fe1b4c42287c30df6137426b854b08da0fa415b83cd0db61bdc8ed876b084e2ab4395828f0dad024614b8d208113) (ReplayFast.packedGroup 6 0xae0178176805300bc15f4027805e032a011c02f024d00860178620803b00bc086400f805e0422005c02f0cd5001e0038033209d001e01c904700163d2c0178007208a042c37d810f0f560a3412b84af0d5609e42a4872906021c2c392905a800f00bc01c90471e9602b40038fad20ae12bc00490490c42139c0cd400b800e415a004c02f040d001e01480611d0200cc82790530012001c822800f0c0a41640179051021e202442a901f004e05dc2738e2c8013001c82290530012008c80f4009805e00cc82780310bf6412400e8008800f001c03082730ffa02c4019904f1d02002c01083e300560fc4828402b8066413c1e385f9094200aa010c0a3166d001e0039048801f00848244007805e17ec058905104e61ff47a580611d02001c087901f0f3220240e5819f1092003c141820f010a227c0298b3f0c0a0d4c1b1828080c300bc010904900fe006c30288f7209e09cc82c84a118e21ff2010c033209e00bc02c80ab0041017e0588058803b0074051405b805e043a02cc0a3007500c67728031019a123400290550326414a014c02f0359001e822905120a6016482b8029000e4152014d045016a0012003d0531d02001c05a904e800f00bc7a581090e1e04343a381070efa041438386fd1b2a3644257891504ae1664003820f17a206940d480e1059a06540df828307e20fdc1fa873100520cf2003cf4b000e06fc0d380ad050633b47d64059a0a202d45ac829d037e06a4002820f027a4152013c02f04e60164824801b1d023d2c01380ab1f5a04148e98cab057a066a013c02f02ee009a02cc02f00b2413c8288043208e414c08281090c421c1c38784a107920f1c20d83e3059a001482a405980b200bc03f9049098a02341e34059805e414403f9049118e411a00ec01d0166413a00ec48d03c20f2c7a580ab1f5a007408084e51d0203cc2fc8fad208a416416a851923c9015e017818280ab0bdc17a8246809f0fc430d404d805e0412025c02f021501260178106802f00bc00b404789da0af411e4045857a1f3a019c063006600ea021c02f118d00ee0178008806f21cc0e9826a805f00bc0018001237900d60278a1a805f0f94301808e800b00140008005000617dc81a8005000600da016c00300023cea00cc0011e71001630186012092180c00c80050bfe4164829863700e100663018015a09e000c0009032800b00640008015000a006200ac019000200e400a8019805e00b42ff860320b20f9400c402f8c02025a016c603209d00ae3a99058805305b446080a4804709547a54021840e3eb200ccf4b06ae411a00bc001002e000c0a840178c02006401c801680330834832820d20d608340ee8017041a057a00bc20d032241ca00ac00320650016814800380063ddc00c8f590c6e05ac12d8b348007000c2fd8005002a000c300808f02e900560028019000604fc07a907501d200241618033185d001600185fb000618040d080190036181474f90d500760132001c019004241ac00a90ad0576429c6f48de51a2e008c8518003211612b40bb809b0c4230ec6be84d909be15cc20e88408007008c010801920d6005485682bb000a000c00b81e1035600a4064818717b900a685190ad1f7e146416a82eb0202139c1218e8e8047008468b801920d6027c0bb827c8043005401080230576028454b807480474374094825b02d60ef2010c015003203d483e802120e601c436984ad20c9008600c8017091a17dc83c81651819005e00a80190042005c83590a9124a42b415d82d8802f005c0108015011e0064015802880430064010906b1a2e0152010c015002e008c01680190052008401586370252073c06990ce805b006401480d1005702840bb80bd00ad00a607a80288047006400b80150f2600a401181070142217c15d90d52196295c84e40238032000c0028015002e1e4c014821302b608e4011802b01560372015c0570fca20e488181b3037e069c1418047009500a683a907320fa138c03888c720c9005e00b806f00d900861da81752139005e0108015000a006407a8029002e08d2014c02f020900860108015000a000c00c81ab123e13140598045015e030421583c7004e105c0a585d1006614dc1ca82210e3a00a402b830f18322b2405d8a76805341d483e82411d0d008600a879300420284057805680430064082802b005d00562fc85ff0d7e001400c808f002a00848358de51bd2429c85490a5211608c4030811f1d1e3bbc00b90a3095a05ac09b8621187621146be8573068100862ff8015011e0164014802d00be008408f81071dd6217c52b4021a12643140108ef2805317fc00a8043011e00a404f80091f8a02ac061402980b217fc0018005002a010c047805b04620194014809902ee04141328027009206fc21d803480cb01dc083804d10be295c746405ba18e059c84c40598bfe0054021805900b5017e08f8ef480b7023c04340598bfe001400a8043015e005c02c816500c5016686890991d360b9c7e44043800a000c00c907720ea41e4832823107d20184062816500b60194743843b004e06fc0148099006b05cc05340158bfe023c00c8059000a17fc01a8067011e0054043402d823e3be200ac0050bfe00d402f8067000600b40348015008500b686890c300f60564016406980d208c403b807b005a02ac7e382031ce9)) (q (ReplayFast.packedGroup 5 0x947314031a206013200cc011002e000415c800300a6006200fc01705122b74000401983a20052008c011002e000402080188023000c2fd8017002a0044000801903ee40aa00cc0110bf6000c00f80191e71007e00a800109ca015a00cc01909422d1400085fb002e0ae40188e6c803317ec00f801880230f8c00083c70942007c2fd80170572000c7b5902b03d20a2441f883702c21df48a38e8f169a004200fc001006a005200cc0030031005e00a848d00be005c00f40098002002400a4017802a00dc00b80070c12017c835403b80a2001a01bc009000100ce00084ed02822c64022402f8002032401e40158066005401f8f73005e01440d5805f006e41ca017c0510bfa000402f9093005e181c01d908121de13b402183e307d63a8c6098c67050603c4022404380be01442fe9081000205040c78283061e304c5ad80471d4500ee303802f2126000402e8042805f181c01d80510bfa1824858909300be41b400090b51aae00bc3bb8283034e304c0df8e9119aa01e201dc6090076180c859403b8c0e424c01d85fd0002012443590cb09da010c0aa403b80a217f4000805f1826180c141908321da020487a4037800e181c0038001006e304c14190cb09da050402283e301e2319a01bc00101920f2c28c8005000e00dc2fe805f00760abc02781a705da10a4025404f855e000406483cb0a32017c2fe81d505c6012e169837521963a5400084ed01e60b7c54590ed0e9a015201dc00101920f2c28c804b05c600ea025c00101920f2c28c81a7085200ee86582bd007500de00080c9009e00dc0eb82e30c0e1c040dd90cb007713b453d80f31d2900de01d804b006e17f40d3828300be000406480b70636181c02c81bd09d61acc1e383e30282432a02cc60705060004114823b06621acc1e383e3028243bc87a90f302763c02027c001057a0922025c03b00b2181c2fe800100be012402d804b0f0e1eac37c8061071e0a9c0d38c13037e013c15e84ed10de32ac752404fa1de3a9c105804e80c301243be8777000209ac16b821d03ae0a0c0708027057a3a9a02cc00107220b5c1418607004e0af4865403b849a00ea02ad0610bfa43c2020c2b900a500462088b4500220092015c28900020ae40134001800202ac02c4001806600ac00180011f4500ae7e1806100aa3f1c0038fcd00a217f47e2800f003a012401588d70e8e21ac59a80f91f96180c4398fc90c121a1c7df84e303e222a476e8e75007b010401e406180be3eca02ac6071f5900f668a8c5303ae00f2029c289004d010660981d700aa029a01ac4e50041004e0098c5303ae21cc01a402f805e089a018c02f0081) (q (ReplayFast.packedGroup 4 0x21cc4818f6f001a12841e486b9050609dc41c91d319563a4c0178012801b000c004904b0002005c15e801509ce2f7c72388890506474c6098cab1d25001600b80150002002c01482bd09ce007c00280090046008401386df09420a0c00c86b92179002e0058009001a000c63e400b800a0024854800b0006002400a848d00a24122005c009214e005c00e913d001e235c00f8019050609e4180801b003e002c5df87210e521acc5b0819480171a1c00280090e9605bc08c800b045210ec04182331de1006e303801a803f002400a8039211500360028009002a00e4006908f0036005c00082110c0e4242006c0050036003400a848d00a20024854801700e6006200dc003000d00660d481a7041e037a002c015091a0012006c009214d000e00c8017005a0024008800d000600ac817400d805a006c00f8019001a004474b401b8032000c00890348033005400181c0801b017c00d40098032001c004800c8033002400a848d00a2005c01c80191826075c30382830066427200cc0150002012443588f5004a0fc400c4025802a00e474640198022005401c9094802317f400380110032005401c8f62801b005c00082b9006206d40d98049037e08a4000801509ca005c15c803910d61e1c1ea89810882035c1f1843b02ae01ac078800d0106) (ReplayFast.packedGroup 1 0xc0038609002200248528003002a123401d8017002a000400580290012001485c80050002005c00582bd002a139c35f801f0006002400880c92096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35475 : (runProg 6 (evenMask 217) (s35475,get4 s35475 0) p35475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s35475 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7460,(R u1 Z14 1)⟩,⟨(R u21 Z1058 21),Z4727,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1846,Z5576,Z1846,Z1846⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z6602 u37 37) u101 101),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3683,Z7712,(R Z351 u67 67)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5001,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),Z5813,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u115 Z2832 115),(R (R Z6810 u37 37) u101 101),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R Z612 u74 74),Z3861,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1466,Z5202,Z1466,Z1466⟩,⟨Z2227,Z6126,Z2227,Z2227⟩,⟨Z3107,Z7156,Z3107,Z3107⟩⟩,⟨⟨Z773,Z4235,Z773,Z773⟩,⟨(R u32 Z1629 32),Z5372,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6378,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3318,(R Z7272 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3517,Z7497,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1142 u85 85),Z4800,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1942,Z5662,Z1942,Z1942⟩,⟨(R u115 Z2660 115),(R Z6636 u118 118),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z400,Z3735,Z7757,Z400⟩,⟨Z1351,Z5067,Z1351,Z1351⟩,⟨Z2136,Z5868,Z2136,Z2136⟩,⟨Z2962,(R (R Z6862 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨(R Z639 u9 9),Z3882,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1514 u85 85),Z5241,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2243 48),(R Z6182 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7189 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4363,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5438,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z6428,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3341,Z7307,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z267,Z3561,Z7550,Z267⟩,⟨(R Z1196 u85 85),Z4890,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1994,Z5704,Z1994,Z1994⟩,⟨Z2742,(R Z6688 u118 118),Z2742,Z2742⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3773,Z7796,(R (R Z480 u2 2) u9 9)⟩,⟨Z1378,Z5110,Z1378,Z1378⟩,⟨Z2165,Z5992,Z2165,Z2165⟩,⟨Z3005,(R (R Z6984 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z680,Z4055,Z680,Z680⟩,⟨(R u96 Z1546 96),Z5265,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6244,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3194,(R (R Z7210 u74 74) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z992,Z4511,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u114 114),Z5483,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z6512,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7363,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z309,Z3641,Z7617,Z309⟩,⟨(R u96 Z1232 96),Z4933,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2029 u101 101),Z5743,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2796,Z6734,Z2796,Z2796⟩⟩,⟨⟨Z544,Z3829,(R (R Z7812 u37 37) u101 101),Z544⟩,⟨(R u32 Z1424 32),Z5147,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,Z6046,Z2202,Z2202⟩,⟨Z3054,Z7081,Z3054,Z3054⟩⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,⟨(R u32 Z1579 32),Z5306,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z6288,Z2333,Z2333⟩,⟨Z3252,(R Z7247 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1030,Z4635,Z1030,Z1030⟩,⟨(R (R Z1813 u67 67) u97 97),Z5539,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),Z6563,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3445,(R (R Z7403 u37 37) u101 101),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3496,(R (R Z7464 u37 37) u101 101),Z159⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4742,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1856,Z5585,Z1856,Z1856⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z6607 u37 37) u101 101),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z356,Z3699,Z7728,Z356⟩,⟨Z1315,Z5043,Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z5825,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2862,Z6832,Z2862,Z2862⟩⟩,⟨⟨(R Z617 u74 74),Z3866,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1479,Z5211,Z1479,Z1479⟩,⟨Z2231,Z6142,Z2231,Z2231⟩,⟨Z3114,(R Z7175 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4259,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),Z5414,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),Z6394,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7279 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3524,(R (R Z7523 u37 37) u101 101),(R u1 Z195 1)⟩,⟨Z1148,Z4807,Z1148,Z1148⟩,⟨Z1950,Z5671,Z1950,Z1950⟩,⟨Z2671,(R Z6656 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z405,Z3756,(R (R Z7772 u37 37) u101 101),Z405⟩,⟨(R Z1357 u74 74),Z5071,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2143,Z5872,Z2143,Z2143⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6893 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u73 Z645 73),Z3886,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨(R Z1518 u85 85),Z5250,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2253 48),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4399,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5448,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),Z6438,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,Z7316,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3596,(R (R Z7597 u37 37) u101 101),(R Z272 u2 2)⟩,⟨(R Z1200 u85 85),Z4909,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z1999 u37 37),Z5715,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2749,Z6698,Z2749,Z2749⟩⟩,⟨⟨Z512,Z3795,(R (R Z7800 u37 37) u101 101),Z512⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨Z2179,Z6004,Z2179,Z2179⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7010 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z4075,Z694,Z694⟩,⟨(R u96 Z1556 96),Z5272,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R (R Z6262 u37 37) u101 101),Z2295,Z2295⟩,⟨(R Z3210 u118 118),(R Z7217 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1001,Z4543,Z1001,Z1001⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5503,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2461 48),Z6528,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,(R (R Z7373 u37 37) u101 101),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z316,Z3647,Z7691,Z316⟩,⟨(R u96 Z1241 96),Z4953,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z5748,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,(R Z6751 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R u73 Z551 73),Z3842,(R (R Z7816 u37 37) u101 101),(R u73 Z551 73)⟩,⟨(R u32 Z1431 32),Z5164,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2206,(R (R Z6070 u37 37) u101 101),Z2206,Z2206⟩,⟨Z3075,(R (R Z7120 u37 37) u101 101),Z3075,Z3075⟩⟩,⟨⟨Z743,Z4171,Z743,Z743⟩,⟨(R u96 Z1599 96),Z5330,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2343 u101 101),Z6308,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3261,(R Z7253 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1038,Z4667,Z1038,Z1038⟩,⟨Z1821,Z5547,Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R (R Z6571 u37 37) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7409,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3503,Z7468,(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1101 21),Z4760,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1860,Z5603,Z1860,Z1860⟩,⟨Z2646,(R (R Z6614 u37 37) u101 101),Z2646,Z2646⟩⟩,⟨⟨Z375,Z3706,Z7739,Z375⟩,⟨Z1327,Z5057,Z1327,Z1327⟩,⟨(R (R Z2107 u9 9) u57 57),Z5840,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2887 u118 118),Z6849,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,⟨(R u21 Z1484 21),Z5223,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2235,Z6156,Z2235,Z2235⟩,⟨Z3121,(R Z7181 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4299,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5423,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R (R Z6417 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,(R Z7289 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3531,Z7538,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1161 21),Z4812,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1972 u101 101),Z5692,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2680 u114 114),Z6666,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z3761,Z7776,(R u73 (R u65 Z449 65) 73)⟩,⟨Z1362,Z5089,Z1362,Z1362⟩,⟨Z2151,(R Z5934 u118 118),Z2151,Z2151⟩,⟨Z2988,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2988,Z2988⟩⟩,⟨⟨(R u73 Z651 73),Z3987,(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R u32 Z1522 32),Z5257,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R Z6212 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,(R Z7200 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4419,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2430 112),Z6448,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3378,Z7330,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z293,Z3616,(R (R Z7606 u37 37) u101 101),Z293⟩,⟨(R u32 Z1210 32),Z4916,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z5727,Z2021,Z2021⟩,⟨(R Z2756 u50 50),Z6706,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z531,Z3813,(R (R Z7804 u37 37) u101 101),Z531⟩,⟨Z1408,Z5138,Z1408,Z1408⟩,⟨(R Z2186 u74 74),Z6016,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3032,(R (R Z7014 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨(R Z720 u74 74),Z4099,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1560 96),Z5287,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2307,Z6270,Z2307,Z2307⟩,⟨Z3228,(R Z7224 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z1015,Z4579,Z1015,Z1015⟩,⟨(R Z1787 u3 3),Z5521,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2466 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3427,Z7377,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3656,Z7704,(R Z326 u3 3)⟩,⟨(R u96 Z1247 96),Z4973,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2813 u51 51),(R Z6758 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z565,Z3849,Z7822,Z565⟩,⟨(R u96 Z1445 96),Z5183,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2211,Z6094,Z2211,Z2211⟩,⟨Z3081,Z7143,Z3081,Z3081⟩⟩,⟨⟨Z749,Z4187,Z749,Z749⟩,⟨(R u96 Z1603 96),Z5337,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R Z6319 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7264 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1044 21),Z4687,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1828,Z5560,Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R Z6582 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3458,Z7421,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3510,(R Z7481 u118 118),Z185⟩,⟨Z1114,Z4769,Z1114,Z1114⟩,⟨Z1870,Z5656,Z1870,Z1870⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6622 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3716,(R (R Z7744 u37 37) u101 101),Z380⟩,⟨Z1337,Z5061,Z1337,Z1337⟩,⟨(R u73 Z2113 73),Z5856,(R u73 Z2113 73),(R u73 Z2113 73)⟩,⟨(R Z2892 u118 118),(R (R (R Z6858 u37 37) u101 101) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z632,Z3878,Z632,Z632⟩,⟨Z1505,Z5230,Z1505,Z1505⟩,⟨Z2239,(R Z6171 u74 74),Z2239,Z2239⟩,⟨(R Z3131 u57 57),(R Z7185 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z883,Z4335,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5434,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z6424,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,Z7301,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z257,Z3555,(R (R Z7542 u37 37) u101 101),Z257⟩,⟨Z1173,Z4854,Z1173,Z1173⟩,⟨(R Z1976 u118 118),Z5696,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2692 49),(R Z6676 u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z471,Z3765,(R Z7788 u118 118),Z471⟩,⟨Z1374,Z5097,Z1374,Z1374⟩,⟨Z2156,(R Z5963 u74 74),Z2156,Z2156⟩,⟨(R (R Z2996 u114 114) u121 121),Z6942,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z676,Z4035,Z676,Z676⟩,⟨(R u32 Z1532 32),Z5261,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R Z6226 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z7206 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u115 Z969 115),Z4475,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5469,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6502 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7355,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3620,(R (R Z7610 u37 37) u101 101),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1218 32),Z4926,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2025 u101 101),Z5733,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2787,Z6720,Z2787,Z2787⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3823,(R (R (R Z7808 u37 37) u101 101) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨Z1412,Z5143,Z1412,Z1412⟩,⟨Z2192,Z6030,Z2192,Z2192⟩,⟨Z3044,(R Z7043 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z735,Z4115,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5302,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2316 u37 37),Z6278,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3235,(R (R (R Z7240 u37 37) u74 74) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z1019,Z4615,Z1019,Z1019⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z6548,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,(R Z7390 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z346,Z3674,(R (R Z7708 u37 37) u101 101),Z346⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4994,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z5788,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,(R (R Z6785 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z587,Z3856,Z587,Z587⟩,⟨(R u96 Z1452 96),Z5189,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨Z3101,(R (R Z7148 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨Z768,Z4211,Z768,Z768⟩,⟨(R u96 Z1607 96),Z5359,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z6348,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 Z1051 21),Z4711,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1840,Z5564,Z1840,Z1840⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6596,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3464,(R (R Z7445 u37 37) u101 101),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3491,(R (R Z7461 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1062 21),Z4731,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1847,Z5580,Z1847,Z1847⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6603 u37 37) u101 101),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3684,Z7714,(R (R Z352 u67 67) u69 69)⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5815,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,Z6815,Z2833,Z2833⟩⟩,⟨⟨(R Z613 u74 74),Z3862,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1472,Z5203,Z1472,Z1472⟩,⟨Z2228,Z6134,Z2228,Z2228⟩,⟨Z3108,(R Z7163 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z774,Z4239,Z774,Z774⟩,⟨(R u32 Z1631 32),Z5381,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),Z6380,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,(R (R Z7273 u74 74) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3519,Z7499,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4802,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨(R u115 Z2661 115),Z6640,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z401,Z3737,(R (R Z7769 u37 37) u101 101),Z401⟩,⟨(R Z1354 u74 74),Z5068,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨Z2965,Z6863,Z2965,Z2965⟩⟩,⟨⟨(R Z640 u9 9),Z3883,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1515,Z5242,Z1515,Z1515⟩,⟨(R u48 Z2247 48),(R Z6184 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3155 u117 117),(R Z7191 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z920,Z4375,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5439,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z6432 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R (R Z7312 u37 37) u101 101),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3564,Z7578,(R Z268 u2 2)⟩,⟨(R Z1197 u85 85),Z4903,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1995,Z5706,Z1995,Z1995⟩,⟨Z2743,Z6692,Z2743,Z2743⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3774,(R (R Z7797 u37 37) u101 101),(R (R Z481 u2 2) u9 9)⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨Z2167,Z5996,Z2167,Z2167⟩,⟨Z3006,(R (R Z6993 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z689,Z4059,Z689,Z689⟩,⟨(R u96 Z1547 96),Z5266,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6252,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3203,(R Z7211 u74 74),Z3203,Z3203⟩⟩,⟨⟨Z993,Z4527,Z993,Z993⟩,⟨(R (R Z1760 u66 66) u97 97),Z5490,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2457 48),(R Z6516 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R (R Z7370 u37 37) u101 101),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z310,Z3642,Z7628,Z310⟩,⟨(R u96 Z1235 96),Z4936,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2797,Z6738,Z2797,Z2797⟩⟩,⟨⟨Z545,Z3830,(R (R Z7813 u37 37) u101 101),Z545⟩,⟨(R u32 Z1425 32),Z5152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z6048,Z2203,Z2203⟩,⟨Z3067,(R (R Z7087 u37 37) u101 101),Z3067,Z3067⟩⟩,⟨⟨Z740,Z4159,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5309,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6290,Z2334,Z2334⟩,⟨Z3258,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3258,Z3258⟩⟩,⟨⟨Z1031,Z4639,Z1031,Z1031⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6564,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3446,Z7404,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3498,(R (R Z7465 u37 37) u101 101),Z160⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4745,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1857,Z5586,Z1857,Z1857⟩,⟨(R u115 Z2626 115),(R (R Z6608 u37 37) u101 101),(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z365,Z3701,(R (R Z7733 u37 37) u101 101),Z365⟩,⟨Z1316,Z5046,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z5827,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2864,(R Z6834 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨(R u21 Z1480 21),Z5213,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨Z3115,(R Z7177 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4267,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5416,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),Z6408,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,(R Z7281 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3525,(R (R Z7531 u37 37) u101 101),(R u1 Z199 1)⟩,⟨(R u21 Z1149 21),Z4808,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1963,Z5679,Z1963,Z1963⟩,⟨Z2672,Z6658,Z2672,Z2672⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z3758,(R (R Z7773 u37 37) u101 101),(R u73 (R u65 Z443 65) 73)⟩,⟨(R Z1358 u74 74),Z5072,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2144,Z5883,Z2144,Z2144⟩,⟨(R (R Z2971 u50 50) u57 57),Z6895,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z647,Z3975,Z647,Z647⟩,⟨Z1519,Z5253,Z1519,Z1519⟩,⟨(R u48 Z2254 48),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,(R Z7195 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z936,Z4407,Z936,Z936⟩,⟨(R u96 Z1657 96),Z5453,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6440,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,Z7318,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z287,Z3613,(R Z7600 u118 118),Z287⟩,⟨(R u32 Z1203 32),Z4910,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2001 u37 37),Z5720,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩⟩,⟨⟨Z518,Z3797,(R (R Z7801 u37 37) u101 101),Z518⟩,⟨Z1399,Z5132,Z1399,Z1399⟩,⟨Z2183,Z6006,Z2183,Z2183⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7011 u37 37) u101 101) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z4079,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5280,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2301,(R (R Z6263 u37 37) u101 101),Z2301,Z2301⟩,⟨Z3211,(R (R (R Z7219 u37 37) u74 74) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z1005,Z4547,Z1005,Z1005⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u48 Z2462 48),Z6532,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,(R (R Z7374 u37 37) u101 101),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z320,Z3649,(R (R Z7697 u37 37) u101 101),Z320⟩,⟨(R u96 Z1242 96),Z4957,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z5749,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2808 u51 51),(R Z6753 u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u73 Z554 73),Z3845,(R (R Z7817 u37 37) u101 101),(R u73 Z554 73)⟩,⟨(R u32 Z1432 32),Z5167,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z6080,Z2208,Z2208⟩,⟨Z3077,(R (R Z7129 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z746,Z4175,Z746,Z746⟩,⟨(R u96 Z1600 96),Z5332,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨Z3262,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3262,Z3262⟩⟩,⟨⟨Z1039,Z4675,Z1039,Z1039⟩,⟨Z1822,Z5548,Z1822,Z1822⟩,⟨(R u112 Z2483 112),(R (R Z6572 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,Z7412,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3505,(R Z7469 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1102 21),Z4762,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1865,Z5624,Z1865,Z1865⟩,⟨Z2647,(R (R Z6616 u37 37) u101 101),Z2647,Z2647⟩⟩,⟨⟨Z377,Z3708,(R (R Z7741 u37 37) u101 101),Z377⟩,⟨Z1329,Z5058,Z1329,Z1329⟩,⟨(R (R Z2108 u9 9) u57 57),Z5849,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2888 u118 118),(R Z6851 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z626,Z3874,Z626,Z626⟩,⟨Z1485,Z5224,Z1485,Z1485⟩,⟨Z2236,Z6158,Z2236,Z2236⟩,⟨Z3125,(R Z7182 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4303,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5431,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R (R Z6418 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,Z7293,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3536,(R (R Z7539 u37 37) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1164 21),Z4820,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5693,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u49 Z2682 49),Z6668,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z3762,Z7778,(R u73 (R u65 Z450 65) 73)⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨Z2153,Z5956,Z2153,Z2153⟩,⟨Z2991,(R (R Z6924 u37 37) u101 101),Z2991,Z2991⟩⟩,⟨⟨(R u73 Z663 73),Z3999,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R u32 Z1523 32),Z5258,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,(R Z7201 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4455,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2431 112),Z6495,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,(R (R Z7345 u37 37) u101 101),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3617,(R (R (R Z7607 u37 37) u101 101) u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1212 32),Z4921,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z5728,Z2022,Z2022⟩,⟨(R Z2757 u50 50),Z6708,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3817,(R (R Z7805 u37 37) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨Z1409,Z5140,Z1409,Z1409⟩,⟨(R Z2188 u74 74),Z6020,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3035,(R (R Z7015 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z721,Z4103,Z721,Z721⟩,⟨(R u96 Z1561 96),Z5293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,⟨Z3232,(R Z7225 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z1016,Z4583,Z1016,Z1016⟩,⟨(R (R Z1788 u3 3) u51 51),Z5524,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6539 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3428,(R Z7378 u118 118),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z334,Z3658,(R (R Z7705 u37 37) u101 101),Z334⟩,⟨Z1254,Z4979,Z1254,Z1254⟩,⟨(R u48 Z2047 48),Z5760,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z2818 115),Z6766,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z567,Z3852,(R Z7825 u118 118),Z567⟩,⟨(R u96 Z1446 96),Z5184,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2212,Z6100,Z2212,Z2212⟩,⟨Z3086,(R (R Z7145 u37 37) u101 101),Z3086,Z3086⟩⟩,⟨⟨Z761,Z4199,Z761,Z761⟩,⟨(R u96 Z1604 96),Z5339,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R (R Z6320 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1045 21),Z4691,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1834,Z5561,Z1834,Z1834⟩,⟨(R u49 Z2500 49),(R Z6584 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3460,(R (R Z7436 u37 37) u101 101),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3512,Z7484,Z186⟩,⟨Z1121,Z4773,Z1121,Z1121⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6624 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3719,(R (R Z7745 u37 37) u101 101),Z382⟩,⟨Z1338,Z5062,Z1338,Z1338⟩,⟨(R u73 Z2116 73),Z5859,(R u73 Z2116 73),(R u73 Z2116 73)⟩,⟨Z2946,(R (R Z6859 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,⟨Z1508,Z5231,Z1508,Z1508⟩,⟨Z2240,(R Z6172 u74 74),Z2240,Z2240⟩,⟨Z3134,(R Z7186 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z894,Z4347,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5435,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6425,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,(R Z7302 u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z261,Z3557,(R (R Z7543 u37 37) u101 101),Z261⟩,⟨Z1191,Z4868,Z1191,Z1191⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6680 u118 118),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z472,Z3767,(R Z7790 u118 118),Z472⟩,⟨Z1375,Z5100,Z1375,Z1375⟩,⟨Z2158,(R Z5964 u74 74),Z2158,Z2158⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6951 u37 37) u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z677,Z4039,Z677,Z677⟩,⟨(R u32 Z1533 32),Z5262,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z6228 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3184,Z3184⟩⟩,⟨⟨(R u115 Z971 115),Z4491,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5470,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z6503 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R Z7357 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3632,(R (R Z7611 u37 37) u101 101),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),Z4929,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2026 u101 101),Z5738,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2789,(R (R Z6723 u37 37) u101 101),Z2789,Z2789⟩⟩,⟨⟨(R u73 Z539 73),Z3825,(R (R (R Z7809 u37 37) u101 101) u118 118),(R u73 Z539 73)⟩,⟨(R u32 Z1414 32),Z5144,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,Z6032,Z2193,Z2193⟩,⟨(R u115 Z3045 115),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z736,Z4119,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5303,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨Z3236,(R Z7241 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z1025,Z4619,Z1025,Z1025⟩,⟨(R u115 Z1797 115),Z5534,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2475 112),(R Z6552 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,Z7393,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3675,(R (R Z7709 u37 37) u101 101),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4996,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z5795,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,Z6793,Z2823,Z2823⟩⟩,⟨⟨Z588,Z3858,Z588,Z588⟩,⟨(R u96 Z1456 96),Z5192,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,Z6110,Z2218,Z2218⟩,⟨Z3103,(R (R Z7149 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨Z770,Z4223,Z770,Z770⟩,⟨(R u96 Z1608 96),Z5360,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6350,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1052 21),Z4715,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1843,Z5565,Z1843,Z1843⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6598,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3465,Z7447,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3493,(R (R Z7462 u37 37) u101 101),Z141⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4733,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1848,Z5581,Z1848,Z1848⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z6604 u37 37) u101 101),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z353,Z3688,(R Z7718 u118 118),Z353⟩,⟨Z1310,Z5028,Z1310,Z1310⟩,⟨(R u112 Z2071 112),Z5816,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2837 u117 117),Z6830,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z614 u74 74),Z3863,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u21 Z1474 21),Z5208,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2229,(R (R Z6138 u37 37) u101 101),Z2229,Z2229⟩,⟨Z3109,(R Z7173 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z775,Z4243,Z775,Z775⟩,⟨(R u32 Z1633 32),Z5389,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),(R Z6384 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,(R Z7274 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3521,Z7513,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4803,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1946 u37 37),Z5668,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u115 Z2662 115),Z6646,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z403,Z3739,(R (R Z7770 u37 37) u101 101),Z403⟩,⟨Z1355,Z5069,Z1355,Z1355⟩,⟨Z2140,Z5870,Z2140,Z2140⟩,⟨(R (R Z2967 u50 50) u57 57),Z6866,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z3884,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1516 u85 85),Z5247,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),(R Z6196 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7192 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4387,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5440,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),Z6434,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,Z7313,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3566,(R (R Z7580 u37 37) u101 101),(R Z269 u2 2)⟩,⟨(R Z1198 u85 85),Z4904,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1996,Z5707,Z1996,Z1996⟩,⟨Z2744,Z6694,Z2744,Z2744⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3793,(R (R (R Z7798 u37 37) u101 101) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨Z2170,(R (R Z5998 u37 37) u101 101),Z2170,Z2170⟩,⟨Z3009,(R (R Z7001 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z690,Z4067,Z690,Z690⟩,⟨(R u96 Z1548 96),Z5267,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6260,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u118 118),(R Z7213 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z995,Z4535,Z995,Z995⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5499,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6520,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3415,(R (R Z7371 u37 37) u101 101),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z314,Z3644,(R (R Z7689 u37 37) u101 101),Z314⟩,⟨(R u96 Z1236 96),Z4940,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z5745,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2802,(R Z6749 u74 74),Z2802,Z2802⟩⟩,⟨⟨Z548,Z3831,(R (R Z7814 u37 37) u101 101),Z548⟩,⟨(R u32 Z1426 32),Z5157,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨Z3073,(R (R Z7099 u37 37) u101 101),Z3073,Z3073⟩⟩,⟨⟨Z741,Z4163,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5312,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6292,Z2340,Z2340⟩,⟨Z3259,(R Z7250 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1036,Z4643,Z1036,Z1036⟩,⟨Z1819,Z5541,Z1819,Z1819⟩,⟨(R u112 Z2480 112),(R (R Z6569 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3447,Z7405,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3500,(R (R Z7466 u37 37) u101 101),Z161⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4751,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1858,Z5592,Z1858,Z1858⟩,⟨Z2628,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2628,Z2628⟩⟩,⟨⟨Z366,Z3703,(R Z7736 u118 118),Z366⟩,⟨Z1317,Z5053,Z1317,Z1317⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨Z2865,(R (R Z6840 u37 37) u101 101),Z2865,Z2865⟩⟩,⟨⟨Z620,Z3869,Z620,Z620⟩,⟨Z1482,Z5214,Z1482,Z1482⟩,⟨Z2233,Z6148,Z2233,Z2233⟩,⟨Z3119,(R Z7178 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4275,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6414,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,(R Z7282 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3527,Z7532,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1159 21),Z4809,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1968,Z5681,Z1968,Z1968⟩,⟨Z2673,Z6660,Z2673,Z2673⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z3759,(R (R Z7774 u37 37) u101 101),(R u73 (R u65 Z446 65) 73)⟩,⟨(R Z1359 u74 74),Z5077,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2145,(R Z5887 u74 74),Z2145,Z2145⟩,⟨Z2984,(R Z6902 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z648,Z3979,Z648,Z648⟩,⟨(R u32 Z1520 32),Z5254,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R Z6207 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,(R Z7196 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z941,Z4411,Z941,Z941⟩,⟨(R u96 Z1658 96),Z5454,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6444,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,(R (R Z7324 u37 37) u101 101),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z288,Z3614,Z7604,Z288⟩,⟨(R u32 Z1206 32),Z4912,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z5723,Z2010,Z2010⟩,⟨Z2754,Z6702,Z2754,Z2754⟩⟩,⟨⟨Z519,Z3800,(R (R Z7802 u37 37) u101 101),Z519⟩,⟨Z1402,Z5133,Z1402,Z1402⟩,⟨(R Z2184 u74 74),Z6008,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7012 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z4091,Z697,Z697⟩,⟨(R u96 Z1558 96),Z5284,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2302,(R (R Z6264 u37 37) u101 101),Z2302,Z2302⟩,⟨Z3222,(R Z7221 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z1008,Z4567,Z1008,Z1008⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u48 Z2463 48),Z6536,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3422,(R (R Z7375 u37 37) u101 101),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3651,Z7698,(R Z321 u3 3)⟩,⟨(R u96 Z1244 96),Z4959,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z5750,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2809 u51 51),(R Z6755 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z557,Z3847,Z7819,Z557⟩,⟨(R u96 Z1440 96),Z5173,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6084 u118 118),Z2209,Z2209⟩,⟨Z3078,(R Z7132 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z747,Z4179,Z747,Z747⟩,⟨(R u96 Z1601 96),Z5334,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2345 u101 101),(R (R Z6317 u37 37) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3264,(R Z7258 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1040,Z4679,Z1040,Z1040⟩,⟨Z1825,Z5558,Z1825,Z1825⟩,⟨(R u112 Z2484 112),Z6576,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R Z7415 u37 37) u101 101),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3506,Z7477,(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1104 21),Z4763,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1866,Z5649,Z1866,Z1866⟩,⟨Z2648,(R (R Z6618 u37 37) u101 101),Z2648,Z2648⟩⟩,⟨⟨Z378,Z3710,(R (R Z7742 u37 37) u101 101),Z378⟩,⟨Z1333,Z5059,Z1333,Z1333⟩,⟨(R (R Z2109 u9 9) u57 57),Z5852,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2890 u118 118),(R (R Z6856 u37 37) u101 101),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z627,Z3875,Z627,Z627⟩,⟨(R u21 Z1486 21),Z5227,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2237,Z6160,Z2237,Z2237⟩,⟨(R Z3127 u57 57),(R (R Z7183 u74 74) u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4311,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5432,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R (R Z6419 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z247,Z3542,(R (R Z7540 u37 37) u101 101),Z247⟩,⟨Z1167,Z4822,Z1167,Z1167⟩,⟨(R (R Z1974 u101 101) u118 118),Z5694,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u49 Z2686 49),Z6670,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z3763,Z7780,(R u73 (R u65 Z452 65) 73)⟩,⟨Z1371,Z5093,Z1371,Z1371⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨(R (R Z2993 u114 114) u121 121),Z6928,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4019,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1530 32),Z5259,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6220 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R Z7202 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4459,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6498,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z7353,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3618,(R (R Z7608 u37 37) u101 101),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z4923,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,Z5730,Z2023,Z2023⟩,⟨Z2758,Z6710,Z2758,Z2758⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3820,(R (R Z7806 u37 37) u101 101),(R (R Z534 u3 3) u9 9)⟩,⟨Z1410,Z5141,Z1410,Z1410⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨(R u115 Z3042 115),(R Z7030 u118 118),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z723 u74 74),Z4107,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2311,(R Z6274 u118 118),Z2311,Z2311⟩,⟨Z3233,(R Z7238 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1017,Z4607,Z1017,Z1017⟩,⟨(R (R Z1789 u3 3) u51 51),Z5526,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6540 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3430,Z7380,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z335,Z3660,(R (R Z7706 u37 37) u101 101),Z335⟩,⟨Z1255,Z4985,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z5785,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u115 Z2819 115),(R (R Z6771 u37 37) u101 101),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z568,Z3854,Z7828,Z568⟩,⟨(R u96 Z1450 96),Z5185,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2214,(R Z6102 u74 74),Z2214,Z2214⟩,⟨Z3092,(R (R Z7146 u37 37) u101 101),Z3092,Z3092⟩⟩,⟨⟨Z763,Z4203,Z763,Z763⟩,⟨(R u96 Z1605 96),Z5353,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6328,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1046 21),Z4695,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1837,Z5562,Z1837,Z1837⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6588,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3462,Z7438,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3514,Z7488,Z187⟩,⟨Z1133,Z4775,Z1133,Z1133⟩,⟨Z1936,Z5658,Z1936,Z1936⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6628 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z386,Z3724,(R (R Z7746 u37 37) u101 101),Z386⟩,⟨Z1342,Z5064,Z1342,Z1342⟩,⟨(R u73 Z2122 73),Z5862,(R u73 Z2122 73),(R u73 Z2122 73)⟩,⟨Z2958,(R (R Z6860 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨Z634,Z3880,Z634,Z634⟩,⟨Z1511,Z5235,Z1511,Z1511⟩,⟨Z2241,(R Z6173 u74 74),Z2241,Z2241⟩,⟨Z3141,(R Z7187 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4355,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5436,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6426,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,Z7303,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z262,Z3559,(R (R Z7544 u37 37) u101 101),Z262⟩,⟨Z1193,Z4870,Z1193,Z1193⟩,⟨Z1983,Z5701,Z1983,Z1983⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6684 u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z475,Z3769,Z7791,Z475⟩,⟨Z1376,Z5101,Z1376,Z1376⟩,⟨Z2162,Z5974,Z2162,Z2162⟩,⟨(R Z2998 u114 114),(R (R Z6963 u37 37) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z678,Z4043,Z678,Z678⟩,⟨(R u32 Z1534 32),Z5263,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6236,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,(R Z7208 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4499,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5473,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z6504 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7359,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z300,Z3637,Z7612,Z300⟩,⟨(R u32 Z1221 32),Z4931,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2027 u101 101),Z5741,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2790,Z6724,Z2790,Z2790⟩⟩,⟨⟨(R u73 Z541 73),Z3827,(R (R (R Z7810 u37 37) u101 101) u118 118),(R u73 Z541 73)⟩,⟨(R u32 Z1419 32),Z5145,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2200,(R Z6036 u74 74),Z2200,Z2200⟩,⟨(R Z3048 u121 121),(R (R Z7060 u37 37) u101 101),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z737,Z4123,Z737,Z737⟩,⟨(R u32 Z1577 32),Z5304,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2319 u37 37),Z6282,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3248,(R Z7242 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z1027,Z4623,Z1027,Z1027⟩,⟨(R u115 Z1799 115),Z5537,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2476 112),Z6559,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,Z7395,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3679,(R (R Z7710 u37 37) u101 101),(R (R Z348 u67 67) u69 69)⟩,⟨Z1281,Z4998,Z1281,Z1281⟩,⟨(R u112 Z2064 112),Z5801,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u115 Z2830 115),(R (R Z6798 u37 37) u101 101),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,⟨(R u96 Z1457 96),Z5196,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z6116,Z2223,Z2223⟩,⟨Z3104,(R (R Z7150 u37 37) u101 101),Z3104,Z3104⟩⟩,⟨⟨Z771,Z4227,Z771,Z771⟩,⟨(R u32 Z1627 32),Z5362,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z6352,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1056 21),Z4719,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1844,Z5573,Z1844,Z1844⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6600,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3467,(R Z7448 u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3495,(R (R (R Z7463 u37 37) u101 101) u118 118),Z158⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4736,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1854,Z5583,Z1854,Z1854⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6606 u37 37) u101 101),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z354,Z3697,(R Z7723 u118 118),Z354⟩,⟨Z1313,Z5030,Z1313,Z1313⟩,⟨(R u112 Z2073 112),Z5824,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2841,(R (R Z6831 u37 37) u101 101),Z2841,Z2841⟩⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,⟨Z1476,Z5209,Z1476,Z1476⟩,⟨Z2230,(R (R Z6140 u37 37) u101 101),Z2230,Z2230⟩,⟨Z3113,(R Z7174 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z777,Z4247,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5391,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),Z6392,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,(R Z7276 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3522,(R (R Z7514 u37 37) u101 101),(R Z192 u67 67)⟩,⟨(R Z1147 u118 118),Z4805,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1948 u37 37),Z5669,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u115 Z2663 115),Z6648,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z404,Z3741,(R (R (R Z7771 u37 37) u101 101) u118 118),Z404⟩,⟨(R Z1356 u74 74),Z5070,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2141,Z5871,Z2141,Z2141⟩,⟨(R (R Z2968 u50 50) u57 57),Z6867,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z3885,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1517 u85 85),Z5248,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2249 48),(R Z6200 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7193 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4391,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5442,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),Z6436,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3355,(R Z7315 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3572,(R (R Z7589 u37 37) u101 101),(R Z270 u2 2)⟩,⟨Z1199,Z4906,Z1199,Z1199⟩,⟨(R Z1998 u37 37),Z5712,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2748,Z6696,Z2748,Z2748⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3794,(R (R Z7799 u37 37) u101 101),(R (R Z484 u2 2) u9 9)⟩,⟨Z1385,Z5126,Z1385,Z1385⟩,⟨Z2176,(R (R Z5999 u37 37) u101 101),Z2176,Z2176⟩,⟨Z3018,(R (R Z7009 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z692,Z4071,Z692,Z692⟩,⟨(R u96 Z1549 96),Z5271,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R (R Z6261 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3208 u118 118),(R Z7214 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z999,Z4539,Z999,Z999⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5501,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2459 48),Z6524,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3417,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z315,Z3645,Z7690,Z315⟩,⟨(R u96 Z1238 96),Z4946,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z5746,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2803,(R Z6750 u74 74),Z2803,Z2803⟩⟩,⟨⟨(R u73 Z550 73),Z3832,(R (R Z7815 u37 37) u101 101),(R u73 Z550 73)⟩,⟨(R u32 Z1430 32),Z5160,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6063,Z2205,Z2205⟩,⟨Z3074,Z7118,Z3074,Z3074⟩⟩,⟨⟨Z742,Z4167,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5314,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2342 u101 101),Z6300,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3260,(R (R Z7252 u74 74) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z1037,Z4663,Z1037,Z1037⟩,⟨Z1820,Z5545,Z1820,Z1820⟩,⟨(R u112 Z2481 112),(R (R Z6570 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,(R Z7406 u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3501,(R (R Z7467 u37 37) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨Z1095,Z4757,Z1095,Z1095⟩,⟨Z1859,Z5597,Z1859,Z1859⟩,⟨Z2645,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2645,Z2645⟩⟩,⟨⟨Z372,Z3704,Z7737,Z372⟩,⟨Z1323,Z5056,Z1323,Z1323⟩,⟨Z2084,Z5837,Z2084,Z2084⟩,⟨Z2866,(R (R Z6848 u37 37) u101 101),Z2866,Z2866⟩⟩,⟨⟨Z621,Z3870,Z621,Z621⟩,⟨(R u21 Z1483 21),Z5217,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2234,Z6154,Z2234,Z2234⟩,⟨Z3120,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3120,Z3120⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4283,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5418,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6416,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R Z7288 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3528,Z7533,(R u1 Z205 1)⟩,⟨(R u21 Z1160 21),Z4810,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5686,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2674,Z6664,Z2674,Z2674⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z3760,(R (R Z7775 u37 37) u101 101),(R u73 (R u65 Z447 65) 73)⟩,⟨Z1360,Z5083,Z1360,Z1360⟩,⟨Z2146,Z5930,Z2146,Z2146⟩,⟨Z2985,(R Z6907 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u73 Z650 73),Z3983,(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R u32 Z1521 32),Z5255,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),(R Z6208 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3167,(R Z7198 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4415,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3375,Z7328,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z289,Z3615,(R (R Z7605 u37 37) u101 101),Z289⟩,⟨(R u32 Z1209 32),Z4915,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2013,Z5724,Z2013,Z2013⟩,⟨(R Z2755 u50 50),Z6704,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z522,Z3810,(R (R (R Z7803 u37 37) u101 101) u118 118),Z522⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R Z2185 u74 74),(R Z6012 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3031,(R (R Z7013 u37 37) u101 101),Z3031,Z3031⟩⟩,⟨⟨(R Z719 u74 74),Z4095,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1559 96),Z5286,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,Z6268,Z2305,Z2305⟩,⟨Z3226,(R Z7223 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z1014,Z4575,Z1014,Z1014⟩,⟨(R Z1786 u51 51),Z5513,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2465 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3424,(R (R Z7376 u37 37) u101 101),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3654,(R Z7700 u118 118),(R Z323 u3 3)⟩,⟨(R u96 Z1245 96),Z4971,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z5751,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2810 u51 51),(R (R (R Z6756 u37 37) u74 74) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z563 u67 67),Z3848,Z7821,(R Z563 u67 67)⟩,⟨(R u96 Z1444 96),Z5178,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2210,Z6092,Z2210,Z2210⟩,⟨Z3080,(R (R Z7137 u37 37) u101 101),Z3080,Z3080⟩⟩,⟨⟨Z748,Z4183,Z748,Z748⟩,⟨(R u96 Z1602 96),Z5336,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,(R (R Z6318 u37 37) u101 101),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7260 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1041,Z4683,Z1041,Z1041⟩,⟨Z1827,Z5559,Z1827,Z1827⟩,⟨(R u112 Z2485 112),Z6580,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,Z7417,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3509,(R Z7479 u118 118),Z184⟩,⟨(R u21 Z1105 21),Z4767,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1869,Z5652,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6620 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3715,(R (R (R Z7743 u37 37) u101 101) u118 118),Z379⟩,⟨Z1335,Z5060,Z1335,Z1335⟩,⟨Z2110,Z5855,Z2110,Z2110⟩,⟨Z2891,(R (R Z6857 u37 37) u101 101),Z2891,Z2891⟩⟩,⟨⟨Z628,Z3877,Z628,Z628⟩,⟨Z1489,Z5229,Z1489,Z1489⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨(R Z3130 u57 57),(R Z7184 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4319,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5433,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,(R (R Z6420 u37 37) u101 101),Z2401,Z2401⟩,⟨Z3331,(R (R Z7299 u37 37) u101 101),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z249,Z3553,(R (R (R Z7541 u37 37) u101 101) u118 118),Z249⟩,⟨Z1168,Z4848,Z1168,Z1168⟩,⟨(R (R Z1975 u101 101) u118 118),Z5695,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6672,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨(R (R u73 Z455 73) u74 74),Z3764,(R Z7787 u118 118),(R (R u73 Z455 73) u74 74)⟩,⟨Z1372,Z5094,Z1372,Z1372⟩,⟨Z2155,Z5960,Z2155,Z2155⟩,⟨(R (R Z2994 u114 114) u121 121),Z6930,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z671,Z4023,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5260,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z6224 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R Z7204 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z967,Z4471,Z967,Z967⟩,⟨Z1723,Z5468,Z1723,Z1723⟩,⟨(R u112 Z2433 112),(R (R Z6501 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R (R Z7354 u37 37) u101 101),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3619,(R (R Z7609 u37 37) u101 101),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1216 32),Z4924,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2024 u101 101),Z5731,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2759 u50 50),Z6712,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3821,(R (R Z7807 u37 37) u101 101),(R (R Z536 u3 3) u9 9)⟩,⟨Z1411,Z5142,Z1411,Z1411⟩,⟨Z2191,Z6028,Z2191,Z2191⟩,⟨(R u115 Z3043 115),(R Z7038 u74 74),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5299,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,(R Z6276 u118 118),Z2314,Z2314⟩,⟨Z3234,(R Z7239 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1018,Z4611,Z1018,Z1018⟩,⟨(R (R Z1791 u3 3) u51 51),Z5529,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),Z6547,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7386,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z336,Z3672,(R (R (R Z7707 u37 37) u101 101) u118 118),Z336⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4991,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z5787,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,Z6780,Z2821,Z2821⟩⟩,⟨⟨Z569,Z3855,Z7838,Z569⟩,⟨(R u96 Z1451 96),Z5186,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2215,(R Z6104 u74 74),Z2215,Z2215⟩,⟨Z3099,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z765,Z4207,Z765,Z765⟩,⟨(R u96 Z1606 96),Z5357,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6344,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1050 21),Z4703,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1838,Z5563,Z1838,Z1838⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6594,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3463,Z7444,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3515,(R (R Z7493 u37 37) u101 101),(R (R Z188 u66 66) u67 67)⟩,⟨Z1138,Z4779,Z1138,Z1138⟩,⟨Z1941,Z5661,Z1941,Z1941⟩,⟨(R u115 Z2659 115),Z6632,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z392,Z3733,(R (R Z7747 u37 37) u101 101),Z392⟩,⟨Z1348,Z5065,Z1348,Z1348⟩,⟨(R (R Z2130 u97 97) u121 121),Z5865,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2959,(R (R Z6861 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z638,Z3881,Z638,Z638⟩,⟨(R Z1513 u85 85),Z5236,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2242,(R Z6175 u74 74),Z2242,Z2242⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7188 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4359,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5437,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z6427,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,Z7305,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z263,Z3560,Z7546,Z263⟩,⟨(R Z1195 u85 85),Z4875,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1984,Z5702,Z1984,Z1984⟩,⟨Z2736,(R Z6686 u118 118),Z2736,Z2736⟩⟩,⟨⟨Z478,Z3771,Z7793,Z478⟩,⟨Z1377,Z5104,Z1377,Z1377⟩,⟨Z2164,Z5978,Z2164,Z2164⟩,⟨Z2999,Z6983,Z2999,Z2999⟩⟩,⟨⟨Z679,Z4051,Z679,Z679⟩,⟨(R u32 Z1535 32),Z5264,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6240,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7209 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z989,Z4503,Z989,Z989⟩,⟨Z1749,Z5480,Z1749,Z1749⟩,⟨(R u112 Z2437 112),Z6510,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R (R Z7362 u37 37) u101 101),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z308,Z3639,Z7616,Z308⟩,⟨(R u96 Z1229 96),Z4932,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z5742,Z2028,Z2028⟩,⟨Z2795,Z6725,Z2795,Z2795⟩⟩,⟨⟨(R u73 Z542 73),Z3828,(R (R (R Z7811 u37 37) u101 101) u118 118),(R u73 Z542 73)⟩,⟨(R u32 Z1420 32),Z5146,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,Z6042,Z2201,Z2201⟩,⟨Z3052,(R (R Z7074 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z738,Z4135,Z738,Z738⟩,⟨(R u32 Z1578 32),Z5305,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z6284,Z2327,Z2327⟩,⟨Z3250,(R Z7245 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z1029,Z4631,Z1029,Z1029⟩,⟨(R u115 Z1808 115),Z5538,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2477 112),Z6560,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,Z7398,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3680,(R (R Z7711 u37 37) u101 101),(R (R Z349 u67 67) u69 69)⟩,⟨(R u73 Z1283 73),Z4999,(R u73 Z1283 73),(R u73 Z1283 73)⟩,⟨(R u112 Z2065 112),Z5810,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u115 Z2831 115),Z6807,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z591,Z3860,Z591,Z591⟩,⟨(R u96 Z1458 96),Z5197,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6118,Z2226,Z2226⟩,⟨Z3105,(R (R Z7151 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z772,Z4231,Z772,Z772⟩,⟨(R u32 Z1628 32),Z5368,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),(R (R Z6370 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1057 21),Z4723,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1845,Z5574,Z1845,Z1845⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z6601 u37 37) u101 101),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3488,(R (R Z7453 u37 37) u101 101),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35475 ok35475)
