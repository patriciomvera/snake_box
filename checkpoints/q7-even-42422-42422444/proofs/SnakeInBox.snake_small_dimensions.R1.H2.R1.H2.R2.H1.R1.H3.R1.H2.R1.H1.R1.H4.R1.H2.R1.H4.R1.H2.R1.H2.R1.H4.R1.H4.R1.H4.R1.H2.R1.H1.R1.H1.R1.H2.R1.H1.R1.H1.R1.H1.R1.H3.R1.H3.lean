import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s43208 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162407) (lf 891802890870751246) (lf 286725)) (node (lf 16174686381) (lf 1080973869248479299) (lf 9224480053213180903534) (lf 16174686381)) (node (lf 15906513101) (lf 9372062974519473537064) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 1044925284308811812) (lf 1941613) (lf 1941613))) (node (node (lf 114359947894920) (lf 3457359) (lf 8560181045397803286550) (lf 114359947894920)) (node (lf 135802505322675) (lf 9371720687753653223440) (lf 135802505322675) (lf 135802505322675)) (node (lf 12544308438262711230546) (lf 9298086853637220974644) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867061) (lf 1107993268392067105) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915351) (lf 3342711) (lf 7748524313849688014884) (lf 52228882915351)) (node (lf 12685058221) (lf 8855148809891132719132) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 8855392028460266979400) (lf 16711885001) (lf 16711885001)) (node (lf 13946306040904549089338) (lf 7231862342004387381256) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 92919941079177) (lf 927828389891694622) (lf 135255500439656) (lf 92919941079177)) (node (lf 14295834821) (lf 7822230222052832739358) (lf 14295834821) (lf 14295834821)) (node (lf 778333) (lf 90170758299660) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 1107975676205760524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205143287027277828) (lf 3359023) (lf 16375513102) (lf 9740205143287027277828)) (node (lf 1482805) (lf 963886874261880867) (lf 1482805) (lf 1482805)) (node (lf 16040730831) (lf 8855274919476792344620) (lf 16040730831) (lf 16040730831)) (node (lf 16175177901) (lf 1125991177113255974) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447000599) (lf 3391835) (lf 13153894426) (lf 47832447000599)) (node (lf 3825639465) (lf 9371864802941729341456) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 9150503894947532996662) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 1157554860700041298) (lf 16443416757) (lf 16443416757))) (node (node (lf 270365) (lf 3473789) (lf 108862791794726) (lf 270365)) (node (lf 12819325111) (lf 6862999529118679597084) (lf 12819325111) (lf 12819325111)) (node (lf 16846135515) (lf 9372026966613175435342) (lf 16846135515) (lf 16846135515)) (node (lf 68727329366077) (lf 134149546344456) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8560118009301034107016) (lf 1080956277062172707) (lf 8560181060790966075442) (lf 8560118009301034107016)) (node (lf 48933166964805) (lf 7822257243650597011486) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 141304022384652) (lf 1810649) (lf 1810649)) (node (lf 3211529) (lf 15838576652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3424567) (lf 1071972167417741326) (lf 24740957921293)) (node (lf 103915996995749) (lf 1135043453861691427) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436416017) (lf 7896044228741662457902) (lf 5436416017) (lf 5436416017)) (node (lf 69826438324271) (lf 15570575464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 3342691) (lf 1071964470836232218) (lf 1253401)) (node (lf 9150418326558640242840) (lf 6641539518842936737816) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068499) (lf 8855337977568157040698) (lf 135804653068499) (lf 135804653068499)) (node (lf 139654621749430) (lf 1157560360137310318) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 10773132750418740527108) (lf 963849490866397200) (lf 108863597101106) (lf 10773132750418740527108)) (node (lf 466993) (lf 8043699236229295472668) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 9298276037806919712880) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728991) (lf 82464848592908) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1062952877965025444) (lf 981879282807103532) (lf 8781713136357328388164) (lf 1062952877965025444)) (node (lf 128106595147973) (lf 8043744273325080887326) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908901) (lf 1157516373765963798) (lf 1908901) (lf 1908901)) (node (lf 3490065) (lf 1062957271447273484) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1216014783430656015) (lf 3342661) (lf 127553416003606) (lf 1216014783430656015)) (node (lf 30239992635415) (lf 6346391609265000529936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157712302146) (lf 9372062977818008420398) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 111225898279995991998988336) (lf 16510099574) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738724379) (lf 3408241) (lf 9224119724561060380708) (lf 50031738724379)) (node (lf 137451705688242) (lf 9150548914451132366872) (lf 137451705688242) (lf 137451705688242)) (node (lf 5973401673) (lf 8043744288718243676218) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360920) (lf 1107960283042775048) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12215238823) (lf 711654505380560924) (lf 115462009143366) (lf 12215238823)) (node (lf 1450145) (lf 6641602572536254922782) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 9127075848) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099734106334) (lf 1071939182068416524) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288719405) (lf 1116988373153112110) (lf 9003083073541012045894) (lf 3288719405)) (node (lf 8560262142083443769480) (lf 7896026211044618059816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361843598065704) (lf 270362) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3277083) (lf 1126015363751493644) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 2483101701) (lf 3309863) (lf 1107975676205760526) (lf 2483101701)) (node (lf 8855234388183685070992) (lf 1080976068271767587) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1062970472298815684) (lf 9297942734051098345516) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792478765) (lf 1071946878649925665) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147990681) (lf 3277139) (lf 8707908120375079010326) (lf 12147990681)) (node (lf 105015642742935) (lf 8855247882485865283600) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 9298239976024551850036) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407239156768820) (lf 945864778902454305) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 34636696838159) (lf 3449251) (lf 8781596025174830497828) (lf 34636696838159)) (node (lf 16980091053) (lf 6862945485923151052828) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978131) (lf 9371909869724328706120) (lf 67626206978131) (lf 67626206978131)) (node (lf 139654890217690) (lf 9224110701968642834440) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 101716168335497) (lf 1080950779503992862) (lf 135255768875116) (lf 101716168335497)) (node (lf 47834058006599) (lf 9297969747952281223198) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 270348) (lf 761945) (lf 761945)) (node (lf 3260675) (lf 882796790993436684) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869320014209028) (lf 3195187) (lf 1098976173398310926) (lf 79791760605869320014209028)) (node (lf 64325524299827) (lf 1080981565829988387) (lf 64325524299827) (lf 64325524299827)) (node (lf 16040845519) (lf 9371864818334892130348) (lf 16040845519) (lf 16040845519)) (node (lf 16980484301) (lf 17248436274) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777044239291973655) (lf 3375457) (lf 15838576666) (lf 10256777044239291973655)) (node (lf 8120639529) (lf 9372026932528314974224) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 9298086854736732602422) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 1157560358258262098) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319069) (lf 3383707) (lf 130853024677926) (lf 1319069)) (node (lf 12819292335) (lf 9371765730346996776988) (lf 12819292335) (lf 12819292335)) (node (lf 16846119123) (lf 9150548947436481200212) (lf 16846119123) (lf 16846119123)) (node (lf 114852675792886373586534460) (lf 9002812823478508863496) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 59926403915789) (lf 1144006672785104936) (lf 8707755023276515573828) (lf 59926403915789)) (node (lf 57730333745223) (lf 9150422816960100646942) (lf 57730333745223) (lf 57730333745223)) (node (lf 1777873) (lf 1318926) (lf 1777873) (lf 1777873)) (node (lf 3326217) (lf 16778215436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217674757) (lf 3375425) (lf 10066542614) (lf 42334217674757)) (node (lf 134702322573477) (lf 1144052852273938467) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948559) (lf 9371783754641110941742) (lf 16174948559) (lf 16174948559)) (node (lf 13503584176538449985582) (lf 15839010924) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10330573028833030774806) (lf 3309929) (lf 1044943972181000218) (lf 10330573028833030774806)) (node (lf 34638576115739) (lf 9150296712871999160344) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116164759) (lf 8043699252721969889338) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 74767730311176) (lf 2039929) (lf 2039929))) (node (node (lf 12148121765) (lf 1116971880478695440) (lf 130853829984306) (lf 12148121765)) (node (lf 1564861) (lf 8043744272225569259548) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 10805583884) (lf 14832853149) (lf 14832853149)) (node (lf 69826975227967) (lf 107756703039500) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11142328850567662002214) (lf 1116987273641484332) (lf 9224480030123436720196) (lf 11142328850567662002214)) (node (lf 128107668906183) (lf 9298140884738121613342) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007237) (lf 1157533965952270358) (lf 2007237) (lf 2007237)) (node (lf 3227927) (lf 1126007667169984524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9346855575561) (lf 3260743) (lf 135249997512726) (lf 9346855575561)) (node (lf 65424633159703) (lf 7526983229984559317008) (lf 65424633159703) (lf 65424633159703)) (node (lf 14363033811) (lf 8043618184630142189620) (lf 14363033811) (lf 14363033811)) (node (lf 132507192107217) (lf 16778272890) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1270064576834273307) (lf 3506545) (lf 115459727441956) (lf 1270064576834273307)) (node (lf 4094124061) (lf 6198817663272125448220) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 9298140900131284402234) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 1044909887320080392) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727649128487) (lf 837755297094647836) (lf 134153707094086) (lf 57727649128487)) (node (lf 565315) (lf 7895981169550786134046) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 1157533965012746248) (lf 6375989279) (lf 6375989279)) (node (lf 9445881518900173848766) (lf 90162369609740) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3288703017) (lf 1116991671687872547) (lf 9003056058540317540434) (lf 3288703017)) (node (lf 1794253) (lf 8855274917277769089064) (lf 1794253) (lf 1794253)) (node (lf 16712016073) (lf 141299189956634) (lf 16712016073) (lf 16712016073)) (node (lf 3473693) (lf 1126029657402867724) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 4630814725) (lf 3457321) (lf 1098969576328445966) (lf 4630814725)) (node (lf 1378131176279400482) (lf 1135019264605519907) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 52232104501263) (lf 9150395803058917769260) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722466349) (lf 11140382753) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12080873624) (lf 3424597) (lf 1044925280483049498) (lf 12080873624)) (node (lf 9076653869361651925158) (lf 9150404794865009737744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 7896044233139708969014) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028053) (lf 1157552660871446598) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550765582) (lf 3187075) (lf 9224416962136467374116) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 8043555121041219354652) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 9372081006510169096264) (lf 52232909905947) (lf 52232909905947)) (node (lf 139654822838458) (lf 9002758780282980319240) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 101716168319113) (lf 1134993975837745182) (lf 137454926381166) (lf 101716168319113)) (node (lf 1468220762757849154) (lf 7896026205547059920926) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 729121) (lf 97865192325132) (lf 729121) (lf 729121)) (node (lf 3326211) (lf 1071947978161569804) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3326259) (lf 1071964470836232206) (lf 110512261243017)) (node (lf 11363464596172608782372) (lf 1080983764853276739) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465229) (lf 9298113870836938735660) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 17248583748) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 3490145) (lf 16778215450) (lf 118208171548823)) (node (lf 12416639129) (lf 5829873772398985314328) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 9371909859828724056118) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923153974) (lf 1157560359734657128) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 319523) (lf 3506559) (lf 7231925408891845099558) (lf 319523)) (node (lf 17114325167) (lf 7822257242551085383708) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 9372062998708729348180) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180253) (lf 9076680864566774104072) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 90673421238059478307602444) (lf 837764093187670060) (lf 8560235113882099269700) (lf 90673421238059478307602444)) (node (lf 57730333745221) (lf 7600977379558972555294) (lf 57730333745221) (lf 57730333745221)) (node (lf 1712289) (lf 127554154201102) (lf 1712289) (lf 1712289)) (node (lf 3162383) (lf 1044932977064558604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9887797121270329483268) (lf 3506497) (lf 9002749780780306956310) (lf 9887797121270329483268)) (node (lf 12685058213) (lf 7822104113566684741648) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 9298077843139431333934) (lf 14027432081) (lf 14027432081)) (node (lf 140203773255855) (lf 15973228654) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393367) (lf 3178861) (lf 1071972167417741338) (lf 12416393367)) (node (lf 11585104751533025091610) (lf 7895981166252251250712) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061571270) (lf 8043708259921224646714) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 747672307484426248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10846928735012546469922) (lf 774702703288090648) (lf 108864805060676) (lf 10846928735012546469922)) (node (lf 2105535) (lf 9371927859933582409756) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 134151224172660) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 747680004065902604) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 131404458746023) (lf 837765192699297838) (lf 9076743949046417866822) (lf 131404458746023)) (node (lf 119310502109321) (lf 9298275992726942973982) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1062938032812687382) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 1071965570347876364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 44531361898505) (lf 3457353) (lf 9002812831175090257942) (lf 44531361898505)) (node (lf 101717107957927) (lf 9150296708473952649232) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 9298059832039456702516) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 1044932980890206258) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 51129237069837) (lf 3309941) (lf 134151425392676) (lf 51129237069837)) (node (lf 8389107765) (lf 6715326497336932417564) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 9372026955618059157562) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979451) (lf 82472499068936) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57728185999397) (lf 774706001822973982) (lf 129756465823826) (lf 57728185999397)) (node (lf 46734412161093) (lf 6715398556030482104350) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 1071945231127920648) (lf 17114587355) (lf 17114587355)) (node (lf 1056889) (lf 134148203429900) (lf 1056889) (lf 1056889))) (node (node (lf 7583703081) (lf 1144014369366392867) (lf 9076861049233799479378) (lf 7583703081)) (node (lf 44535388872717) (lf 9371846801737359360040) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 141303082745882) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 738672804676943886) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 40133852274697) (lf 3391789) (lf 14093533198) (lf 40133852274697)) (node (lf 102266796671155) (lf 1080977167783411779) (lf 102266796671155) (lf 102266796671155)) (node (lf 12322848423588720590862) (lf 9371765739143089799212) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13429734148749316948012) (lf 1044926383820439590) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 14228553884) (lf 3359063) (lf 1125990074983677978) (lf 14228553884)) (node (lf 9076653868811560468630) (lf 8855274904083629555728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 9371783759039157452854) (lf 14832804037) (lf 14832804037)) (node (lf 136905641074869) (lf 1157555959406379078) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122058542678175) (lf 3375485) (lf 9076870031144286797860) (lf 122058542678175)) (node (lf 8523341879) (lf 6862972507520915324956) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608357357961242) (lf 9372081008709192351820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 115457848393736) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8560118009301034123428) (lf 774711499381112872) (lf 8781532982476628590642) (lf 8560118009301034123428)) (node (lf 14362935495) (lf 9371765731446508404766) (lf 14362935495) (lf 14362935495)) (node (lf 1827033) (lf 141303082745868) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 13153894412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109962438312073) (lf 3473717) (lf 1098987168514752526) (lf 109962438312073)) (node (lf 11363716799950966136868) (lf 1135039055815114787) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 9372080991117006307372) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 14093533217) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117658348617879) (lf 3195235) (lf 1125997771565187098) (lf 117658348617879)) (node (lf 16711622837) (lf 9150287705672744402968) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 9372062982216054931510) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 1157560360003092588) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29139809902597) (lf 774698305241579536) (lf 8560235097389424853030) (lf 29139809902597)) (node (lf 516145) (lf 9150422815860589019164) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 9298239996915272777818) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 8781596009781667708936) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1062952877965025444) (lf 918828887084392492) (lf 9076743947946906239044) (lf 1062952877965025444)) (node (lf 99135754527527676485877768) (lf 9298077834343338311710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 194620672196642) (lf 134151224066062) (lf 194620672196642) (lf 194620672196642)) (node (lf 3375377) (lf 1125997771565187084) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43433863553039) (lf 3195205) (lf 97866601611286) (lf 43433863553039)) (node (lf 1499191) (lf 6862891436130552741904) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9150539919346505515054) (lf 1728595) (lf 1728595)) (node (lf 1144046262788145326) (lf 16375881844) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14563877001) (lf 3244399) (lf 91270471270436) (lf 14563877001)) (node (lf 1126004373065261234) (lf 8043618169236979400728) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076798002144061472918) (lf 8043735281518988918842) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 945830694041518088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059377319) (lf 1080947480969371672) (lf 130855037943876) (lf 100617059377319)) (node (lf 2105533) (lf 6715371534432717832222) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 725162012505718792) (lf 6376087639) (lf 6376087639)) (node (lf 140204578824415) (lf 891795194289242124) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 130854635831471) (lf 963865983540813870) (lf 9224416980828165046342) (lf 130854635831471)) (node (lf 8560262142083443769540) (lf 7822203205952626606120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 1157559254720086038) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490073) (lf 1062964968028782604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 82209907429036952849072136) (lf 3457357) (lf 8781532967083465801750) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 7600833256674315042832) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 9371864822732938641460) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464106941382832) (lf 1157562555134066738) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120958896832669) (lf 3228023) (lf 8560172045895129923620) (lf 120958896832669)) (node (lf 12685107381) (lf 7600770212876601507868) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 7896134315027861192776) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 9127018504) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 89464347826477860678582280) (lf 819741997224189982) (lf 137453047332946) (lf 89464347826477860678582280)) (node (lf 11953868501719538221060) (lf 9297942726354516951070) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967038111) (lf 1157560353292206088) (lf 14967038111) (lf 14967038111)) (node (lf 2105593) (lf 945846087204503564) (lf 2105593) (lf 2105593))) (node (node (lf 11879702673) (lf 1080966172666970147) (lf 9224444009022999085138) (lf 11879702673)) (node (lf 12249124504285802504260) (lf 9298140890235679752232) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449976939) (lf 11007172644) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 107756703137806) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 945846087204503566) (lf 548869)) (node (lf 11879653521) (lf 1117002666804314147) (lf 11879653521) (lf 11879653521)) (node (lf 14832738501) (lf 9372080988917983051816) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930667) (lf 1157552658589745188) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114361021759633) (lf 3162451) (lf 8781541974282720559126) (lf 114361021759633)) (node (lf 100617327796375) (lf 7527055287578597376016) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262711230532) (lf 8855392017465150701620) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528305913909) (lf 1157560357318737988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870927) (lf 3375481) (lf 9076689887159191650340) (lf 34636696870927)) (node (lf 12685058205) (lf 9150296715071022415900) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 9150539933640156676168) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140443) (lf 7748371176069194350600) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 128104447402149) (lf 927828389891956766) (lf 137454523727976) (lf 128104447402149)) (node (lf 14295867589) (lf 8043591150937750011934) (lf 14295867589) (lf 14295867589)) (node (lf 778329) (lf 141298250317836) (lf 778329) (lf 778329)) (node (lf 3219847) (lf 1125990074983677964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083120300036) (lf 3457327) (lf 16509747214) (lf 9740205152083120300036)) (node (lf 31339638579237) (lf 1080980466318344259) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967751) (lf 9150422824656682041388) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091597) (lf 11945787425) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 3490139) (lf 13288128538) (lf 47832447049751)) (node (lf 3825639449) (lf 9150539902853831098384) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 9371864823832450269238) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982617780) (lf 1157555960211685458) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 270361) (lf 3506557) (lf 115459861659686) (lf 270361)) (node (lf 12819325103) (lf 8043591149838238384156) (lf 12819325103) (lf 12819325103)) (node (lf 14967070931) (lf 9298276019115222040654) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 135249057988616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1417261) (lf 1080956277062393896) (lf 9003056040948131495986) (lf 1417261)) (node (lf 57729259987013) (lf 7896044219945569435678) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 17247191054) (lf 1810641) (lf 1810641)) (node (lf 3227913) (lf 15972810764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 42333143965709) (lf 3506487) (lf 1108000964973576206) (lf 42333143965709)) (node (lf 12685058227) (lf 1135043453861691459) (lf 12685058227) (lf 12685058227)) (node (lf 7583965201) (lf 8043618181331607306286) (lf 7583965201) (lf 7583965201)) (node (lf 69826438094895) (lf 15570313320) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759301641) (lf 3178857) (lf 1098986069003108378) (lf 31337759301641)) (node (lf 1531963) (lf 6862900447727854010392) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 9150485882748046737466) (lf 122609976631447) (lf 122609976631447)) (node (lf 136356019486902) (lf 1126030759531855982) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 99517413531813) (lf 1080943082922598416) (lf 115460666966066) (lf 99517413531813)) (node (lf 1056825) (lf 9371864809538799108124) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 9372063014101892137072) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 90162369511436) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1433647) (lf 1080958476085461027) (lf 9003083072441500418116) (lf 1433647)) (node (lf 110514274869385) (lf 9150548917749667250206) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007277) (lf 10066599958) (lf 2007277) (lf 2007277)) (node (lf 3522833) (lf 1071964470836232204) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9961593105864873607183) (lf 3162439) (lf 129752439291926) (lf 9961593105864873607183)) (node (lf 65424633258023) (lf 6641539514444890226704) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522266157846519874) (lf 9372080992216517935150) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 111225898279995991730552880) (lf 17248993398) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738740763) (lf 3441009) (lf 97867541135396) (lf 50031738740763)) (node (lf 1548349) (lf 9150566928849641881624) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 8855401027962940342330) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360888) (lf 738665108095483912) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1384489) (lf 711654507528044572) (lf 127556637229126) (lf 1384489)) (node (lf 2105521) (lf 6862963501421172195358) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 10805641224) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 1098960780235292684) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288719401) (lf 1135002771931029550) (lf 9076870049835984470086) (lf 3288719401)) (node (lf 8560262142083443753096) (lf 9371765736944066543656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712081641) (lf 1318938) (lf 16712081641) (lf 16712081641)) (node (lf 3293467) (lf 1062977062656868364) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 4630585349) (lf 3326247) (lf 1125990074983677966) (lf 4630585349)) (node (lf 1466419) (lf 1080976068271767619) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 7527082324569524437036) (lf 1695823) (lf 1695823)) (node (lf 59930564993069) (lf 1157559255659610148) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14295474329) (lf 3293523) (lf 9076843001849941131286) (lf 14295474329)) (node (lf 135802505322663) (lf 9150395787665754980368) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 9372026952319524274228) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675405039931916340) (lf 945864784204152902) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52228882882575) (lf 3473785) (lf 9076743930354720194596) (lf 52228882882575)) (node (lf 16980091037) (lf 8043537106642709839900) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278171) (lf 9372026963314640552008) (lf 51133398278171) (lf 51133398278171)) (node (lf 139654890217658) (lf 91268592222216) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 128105521160359) (lf 1080950779504255006) (lf 137454792163436) (lf 128105521160359)) (node (lf 12027664488512367419458) (lf 6863008537417445982238) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761937) (lf 1318924) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 891803990382395404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001391241) (lf 3227955) (lf 891820483057057806) (lf 92919001391241)) (node (lf 64324987412517) (lf 1117010363385823267) (lf 64324987412517) (lf 64324987412517)) (node (lf 131406606491847) (lf 7822347323339725979692) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484269) (lf 13153894433) (lf 16980484269) (lf 16980484269))) (node (node (lf 1252047979033067543) (lf 3408225) (lf 15972810778) (lf 1252047979033067543)) (node (lf 8120639513) (lf 9298275985030361579536) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 9150539923744552026166) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 1157554862176436328) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319065) (lf 3408255) (lf 134151559610406) (lf 1319065)) (node (lf 12819292319) (lf 7379535384781250838556) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967399051474) (lf 9150666041026793046100) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139105067245805) (lf 7748515291257270468616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 59927477723149) (lf 783720897659125804) (lf 9002902928456405270596) (lf 59927477723149)) (node (lf 48933166964745) (lf 9297996769550045495326) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105561) (lf 2105358) (lf 2105561) (lf 2105561)) (node (lf 3178765) (lf 882803388063301644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217805837) (lf 3408193) (lf 90170020102166) (lf 42334217805837)) (node (lf 16443154611) (lf 1144052852273938499) (lf 16443154611) (lf 16443154611)) (node (lf 14027448465) (lf 7600959373956556062766) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735759) (lf 15838748780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107210760) (lf 3342697) (lf 1071965570347876378) (lf 84628054252200188107210760)) (node (lf 67624193450035) (lf 9297870665461944008728) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068487) (lf 8855355991966666555450) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 675614712372756488) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98967590600869) (lf 1134986279256612880) (lf 134152364916786) (lf 98967590600869)) (node (lf 1564857) (lf 8855419025868775440412) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 10805583886) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 134148203331596) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11142328850567662002190) (lf 1135001672419213347) (lf 8560235114981610897478) (lf 11142328850567662002190)) (node (lf 119310502125705) (lf 9371927861033094037534) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007205) (lf 1157540563022135318) (lf 2007205) (lf 2007205)) (node (lf 3277079) (lf 945864778902454284) (lf 3277079) (lf 3277079)))) (node (node (node (lf 26939175854093) (lf 3293511) (lf 137449020801046) (lf 26939175854093)) (node (lf 93694038668630720082395158) (lf 7600770206279531741200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14631469267) (lf 8855274923874838855732) (lf 14631469267) (lf 14631469267)) (node (lf 132507192107185) (lf 17249026170) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1270064576834289691) (lf 3539313) (lf 127554355527716) (lf 1270064576834289691)) (node (lf 8389107771) (lf 6346391615862070296604) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 9371927876426256826426) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 1062924286097997832) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 981870486714081308) (lf 135253218738246) (lf 57727112241161)) (node (lf 581699) (lf 8043555122140730982430) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 1157540562082611208) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 213004) (lf 2105473) (lf 2105473))) (node (node (lf 3288702993) (lf 837769590745808950) (lf 9076843034835289964626) (lf 3288702993)) (node (lf 1794255) (lf 9297996775047603634216) (lf 1794255) (lf 1794255)) (node (lf 16712016041) (lf 141300398063642) (lf 16712016041) (lf 16712016041)) (node (lf 3490077) (lf 1099009158747635724) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1122313) (lf 3506473) (lf 11945787406) (lf 1122313)) (node (lf 1378133375302656034) (lf 1135019264605519939) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 61028197523471) (lf 9297969755648862617644) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 11141390374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14228357272) (lf 3473749) (lf 1071946878649925658) (lf 14228357272)) (node (lf 9076653869361651925142) (lf 9371765723749927010320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 8043618185729653817398) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028021) (lf 1062958370958917665) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 104464343359638) (lf 3219847) (lf 9003074047650059616292) (lf 104464343359638)) (node (lf 8523341883) (lf 9297933718055750565916) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 9371900864724097204300) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 97865662087176) (lf 2072701) (lf 2072701))) (node (node (lf 128104447385737) (lf 1134993975838007326) (lf 135256305746036) (lf 128104447385737)) (node (lf 118211393167559) (lf 8043600158137004769310) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 141300398063628) (lf 1056849) (lf 1056849)) (node (lf 3350935) (lf 1098969576328445964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92369178460297) (lf 3375413) (lf 1098986069003108366) (lf 92369178460297)) (node (lf 11363716799950966136882) (lf 1144034160575987779) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 9298140892434703007788) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 13288128545) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782161559) (lf 3514795) (lf 882803388063301658) (lf 118209782161559)) (node (lf 16711622839) (lf 6862891440528599253016) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 9150666024534118629430) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 1126027460996972648) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 417827) (lf 3539327) (lf 7748515307749944885286) (lf 417827)) (node (lf 17114325151) (lf 7896044218846057807900) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 9372081013107238862932) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 8781541966586139164680) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 130304007577765) (lf 900814488306286627) (lf 8707809066472044118084) (lf 130304007577765)) (node (lf 57729259970569) (lf 7822338308443889827870) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 141302814277646) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211535) (lf 1062947375842476044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9887797121271134789636) (lf 3522881) (lf 9076536757075279380502) (lf 9887797121271134789636)) (node (lf 16443220149) (lf 7895891089861657165840) (lf 16443220149) (lf 16443220149)) (node (lf 16174948553) (lf 9150512897748741242926) (lf 16174948553) (lf 16174948553)) (node (lf 139654084813006) (lf 15972966510) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 14563877015) (lf 3244397) (lf 1098993765584617498) (lf 14563877015)) (node (lf 138001394393267) (lf 7895990173451506008088) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191327264458147414166) (lf 8855364999165921312826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 9126903816) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1324083581899038754) (lf 783709902542848024) (lf 115461874925636) (lf 1324083581899038754)) (node (lf 1548473) (lf 9372026939125384740892) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 137449759055994) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711701987074490430) (lf 10066509836) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 104465417232550) (lf 900815587818102830) (lf 8707908146763358076998) (lf 104465417232550)) (node (lf 128106595131529) (lf 9372062969021915398174) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 1157554856673509398) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408153) (lf 1098987168514752524) (lf 3408153) (lf 3408153)))) (node (node (node (lf 44531361882121) (lf 3490121) (lf 7305793441184017317910) (lf 44531361882121)) (node (lf 101717107957911) (lf 9297870661063897497616) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610195) (lf 7822338320538517733428) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445818464107210014928) (lf 1157552659529269298) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10478164998020239958042) (lf 3342709) (lf 135250937036836) (lf 10478164998020239958042)) (node (lf 4094009373) (lf 6862900449926877265948) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 9298276008120105762874) (lf 14564384981) (lf 14564384981)) (node (lf 68727732002875) (lf 7231799291609604079624) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 57727112224777) (lf 783713201077731358) (lf 130855977467986) (lf 57727112224777)) (node (lf 46734143692805) (lf 6862972508620426952734) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070879) (lf 1098966828892192776) (lf 14967070879) (lf 14967070879)) (node (lf 1056881) (lf 135247849275404) (lf 1056881) (lf 1056881))) (node (node (lf 7583703057) (lf 1144014369366499382) (lf 9224435001823744327762) (lf 7583703057)) (node (lf 51132458639373) (lf 9371864816135868874792) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789159081) (lf 141303619682330) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522847) (lf 10066509838) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 40134926016521) (lf 3457325) (lf 15570108430) (lf 40134926016521)) (node (lf 12215287987) (lf 1117005965339246659) (lf 12215287987) (lf 12215287987)) (node (lf 12322920488879407095822) (lf 7527109346167288709164) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 13429788191944845393964) (lf 1157552658723962918) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 3424599) (lf 11140382746) (lf 1237015)) (node (lf 3825655861) (lf 9150422809263519252496) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 7822320307239519846454) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 1157560357452955718) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581619609750) (lf 3391869) (lf 9224480012531250675748) (lf 999903581619609750)) (node (lf 4228243487) (lf 7527055294175667142684) (lf 4228243487) (lf 4228243487)) (node (lf 12765696389844770185242) (lf 9150539936938691559502) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732019293) (lf 127552476479496) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8560081976655523119240) (lf 783718698635870248) (lf 9076680887656518287410) (lf 8560081976655523119240)) (node (lf 14362984647) (lf 7379535385880762466334) (lf 14362984647) (lf 14362984647)) (node (lf 1827025) (lf 134148203487244) (lf 1827025) (lf 1827025)) (node (lf 3514795) (lf 13288128524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 3506485) (lf 1126008766681628686) (lf 900812294652559497)) (node (lf 101716973740197) (lf 1135039055815114819) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 6863008546213539004462) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 14094180434) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117659959230615) (lf 3228003) (lf 891820483057057818) (lf 117659959230615)) (node (lf 12416524441) (lf 6198817661073102192664) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 9372080996614564446262) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 1126029657402867745) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10773132750418941878306) (lf 783705504496336912) (lf 8707809049979369701414) (lf 10773132750418941878306)) (node (lf 1056831) (lf 9297996768450533867548) (lf 1056831) (lf 1056831)) (node (lf 6241820701) (lf 9372026973210245202010) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 9076743914961557405704) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 129754184655012) (lf 927836086473351212) (lf 8781695121958818873412) (lf 129754184655012)) (node (lf 99135754527527676485861384) (lf 8043708244528061857822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941737) (lf 141303619682318) (lf 1941737) (lf 1941737)) (node (lf 3408145) (lf 891820483057057804) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43433863667727) (lf 3227973) (lf 107762206408726) (lf 43433863667727)) (node (lf 31339772796967) (lf 7600761199080276983824) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 9150666020136072118318) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654017433774) (lf 16375619700) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7231871364596804927524) (lf 7969822190145161576584)) (node (lf 1126004373065261234) (lf 8855274908481676066840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076798001593970114710) (lf 8855392020763685584954) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955257345633878072) (lf 1044909887320064008) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100067236446375) (lf 1116976278524944408) (lf 134153572876356) (lf 100067236446375)) (node (lf 1515697) (lf 6862945487022662680606) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 1157507576733286408) (lf 6376087631) (lf 6376087631)) (node (lf 140204578824383) (lf 945838390622994444) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1071961176731410598) (lf 981880382318731310) (lf 8781713137456840015942) (lf 1071961176731410598)) (node (lf 7969930299079227113608) (lf 9150368779262130241576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098120) (lf 1157560354231730198) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522841) (lf 1071972167417741324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 82209907429036952849055752) (lf 3490125) (lf 9002893895968383074326) (lf 82209907429036952849055752)) (node (lf 135802102669463) (lf 7822194185559232315408) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 7822347327737772490804) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818463007429755056) (lf 1157533969039278148) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302559) (lf 3252619) (lf 8781532974780047196196) (lf 1302559)) (node (lf 12685107373) (lf 7822131141761518780444) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 8855365006862502707272) (lf 14564368585) (lf 14564368585)) (node (lf 67627146502203) (lf 882780298318921736) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 89464347826477860678565896) (lf 837756396606275614) (lf 129757942218856) (lf 89464347826477860678565896)) (node (lf 11953868503918561476612) (lf 9371729702649489375262) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114587343) (lf 1125988426656464904) (lf 17114587343) (lf 17114587343)) (node (lf 2105585) (lf 1044925280483049484) (lf 2105585) (lf 2105585))) (node (node (lf 16174686383) (lf 1080966172667043898) (lf 9224444021117626990696) (lf 16174686383)) (node (lf 12249124504285802504204) (lf 9371927866530652176424) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8255283307) (lf 11006910500) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 747687700647411726) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 141841429446660) (lf 3227943) (lf 1062939679260966926) (lf 141841429446660)) (node (lf 16174686377) (lf 1117002666804314179) (lf 16174686377) (lf 16174686377)) (node (lf 15906480325) (lf 7527055302971760164908) (lf 15906480325) (lf 15906480325)) (node (lf 62129722712109) (lf 1062939679260966945) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 936845490254913672) (lf 3195219) (lf 8707809041183276679190) (lf 936845490254913672)) (node (lf 135801968418983) (lf 9371729694952907980816) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530437) (lf 9298113875234985246772) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 1126007669787672644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882915343) (lf 3408249) (lf 9224263839749136498724) (lf 52228882915343)) (node (lf 16980091061) (lf 9297870667660967264284) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 9371900862525073948744) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 8707601867903835865096) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97318121824393) (lf 954849988058832926) (lf 130857722298476) (lf 97318121824393)) (node (lf 116561924391109) (lf 8855247890182446678046) (lf 116561924391109) (lf 116561924391109)) (node (lf 778321) (lf 91262015512588) (lf 778321) (lf 778321)) (node (lf 3227907) (lf 11140382732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170948) (lf 3506479) (lf 16778215438) (lf 9740205152083657170948)) (node (lf 64325255864371) (lf 1117009263874179107) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966972615) (lf 9297996777246626889772) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091565) (lf 11946696754) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252030385236410391) (lf 3539291) (lf 14093533210) (lf 1252030385236410391)) (node (lf 8120639541) (lf 9298113855443775946768) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 8855364996966898057270) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 1157559258746617938) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 3539325) (lf 127554489745446) (lf 270353)) (node (lf 12819325087) (lf 6863008536317934354460) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 9372062995410194464846) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 137448081276936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33538124849165) (lf 1116985074618007587) (lf 7748524331441874059332) (lf 33538124849165)) (node (lf 40136939708425) (lf 8043618172535514284062) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 141298384551950) (lf 2105565) (lf 2105565)) (node (lf 3260681) (lf 16375513100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 42334217707533) (lf 3506491) (lf 1126015363751493646) (lf 42334217707533)) (node (lf 134702859460787) (lf 1144050653250650147) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448525) (lf 8855274920576303972398) (lf 14027448525) (lf 14027448525)) (node (lf 13503584177088541573166) (lf 17248878696) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10330428900450345598984) (lf 3211625) (lf 1107993268392067098) (lf 10330428900450345598984)) (node (lf 33539064487963) (lf 7822131139562495524888) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116164807) (lf 9298059835337991585850) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 1157560360539963508) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 11611218085) (lf 1080943082922860560) (lf 127555295051826) (lf 11611218085)) (node (lf 401441) (lf 8043708243428550230044) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 9372081028500401651824) (lf 14832853197) (lf 14832853197)) (node (lf 69827243663423) (lf 114700) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 26941189316623) (lf 1080958476085649452) (lf 9076870048736472842308) (lf 26941189316623)) (node (lf 128107132035271) (lf 8855419026968287068190) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941701) (lf 10805755926) (lf 1941701) (lf 1941701)) (node (lf 3162391) (lf 1098986069003108364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1216014783430770703) (lf 3211591) (lf 130851950936086) (lf 1216014783430770703)) (node (lf 65424633258007) (lf 6715326490739862650896) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 9297978767246163886132) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279994892218925104) (lf 16778215457) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270046982769180699) (lf 3457393) (lf 107763145932836) (lf 1270046982769180699)) (node (lf 4094124085) (lf 9372026936926361485336) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 8855419042361449857082) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 9126920200) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 22542605918217) (lf 774704902311346204) (lf 129755660517446) (lf 22542605918217)) (node (lf 2105505) (lf 7527046288075924013086) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 17248092168) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 1107967979624251404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288719377) (lf 1144009971319988270) (lf 9224444002425929318470) (lf 3288719377)) (node (lf 14698537165) (lf 7379535391378320605224) (lf 14698537165) (lf 14698537165)) (node (lf 16175145161) (lf 1056794) (lf 16175145161) (lf 16175145161)) (node (lf 3391773) (lf 1099008059235991564) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 2483134469) (lf 3408169) (lf 11140382734) (lf 2483134469)) (node (lf 32439284441139) (lf 1117004865827602467) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523106831) (lf 7600869300864496861228) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930637) (lf 1157560355171254308) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670937) (lf 3342675) (lf 9003083047152732979222) (lf 14295670937)) (node (lf 135801968320663) (lf 9297969740255699828752) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804051) (lf 9298276004821570879540) (lf 14832804051) (lf 14832804051)) (node (lf 1675407238955171892) (lf 945864782056669254) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52231030431767) (lf 3506553) (lf 9224317882944665042980) (lf 52231030431767)) (node (lf 4228341815) (lf 6862963500321660567580) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 9298276015816687157320) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663316666) (lf 7231871349203642138632) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128104447402121) (lf 1116979577059827742) (lf 134156391448686) (lf 128104447402121)) (node (lf 1468216364308684866) (lf 7527091324072197799966) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729169) (lf 2105356) (lf 729169) (lf 729169)) (node (lf 3293443) (lf 945847186716147724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3277107) (lf 945863679390810126) (lf 110511187435657)) (node (lf 64325255864357) (lf 1135024762163740707) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065200838) (lf 8855392013067104190508) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 139104127393965) (lf 13154656324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1252047979033116695) (lf 3440993) (lf 16375513114) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9372062961325334003728) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 9298113876334496874550) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 1157555961688080488) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319057) (lf 3441023) (lf 135251071254566) (lf 1319057)) (node (lf 17114325175) (lf 7527109337371195686940) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 9298239993616737894484) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 8560172030501967134728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11068532865974057410596) (lf 810742495423397932) (lf 9076689904751377694788) (lf 11068532865974057410596)) (node (lf 57729259986953) (lf 9371783745845017919518) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 107762944606222) (lf 1777825) (lf 1777825)) (node (lf 3244301) (lf 891810587452260364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887652997286160605188) (lf 3440961) (lf 7305649325995941199894) (lf 9887652997286160605188)) (node (lf 12416622757) (lf 5756068777307456864272) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 8855337970971087274030) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735727) (lf 17248911468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330573028833030774792) (lf 3457387) (lf 1098987168514752538) (lf 10330573028833030774792)) (node (lf 67624193450011) (lf 6715371531134182948888) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976533143) (lf 9150503897146556252218) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393817) (lf 74768535617544) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1368103) (lf 1143993478645571600) (lf 135251876560946) (lf 1368103)) (node (lf 1564849) (lf 9150566931048665137180) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 141302814277665) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747966) (lf 135247849177100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 91277957943850287122137102) (lf 1135001672419401772) (lf 8707809067571555745862) (lf 91277957943850287122137102)) (node (lf 128106595147913) (lf 9298239963929923944478) (lf 128106595147913) (lf 128106595147913)) (node (lf 1613989) (lf 1044923634303172630) (lf 1613989) (lf 1613989)) (node (lf 3293463) (lf 1044943972181000204) (lf 3293463) (lf 3293463)))) (node (node (node (lf 44531361898509) (lf 3342663) (lf 7305712376390724501526) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 7895918111459421437968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14631485651) (lf 9297996781644673400884) (lf 14631485651) (lf 14631485651)) (node (lf 132507192074449) (lf 1157532868319674418) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 3178869) (lf 129753378816036) (lf 1286173)) (node (lf 4094074925) (lf 6420178592157042720796) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 9150666026733141884986) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979499) (lf 1098953083653832712) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 26940786647049) (lf 1116978477548199964) (lf 137452242026566) (lf 26940786647049)) (node (lf 680003) (lf 9150359766565317345310) (lf 680003) (lf 680003)) (node (lf 14967070935) (lf 1157552656710696968) (lf 14967070935) (lf 14967070935)) (node (lf 1056895) (lf 107756703137804) (lf 1056895) (lf 1056895))) (node (node (lf 7583703085) (lf 963870381587218467) (lf 9224416987425234813010) (lf 7583703085)) (node (lf 14631420108) (lf 9371783751342576058408) (lf 14631420108) (lf 14631420108)) (node (lf 15638012073) (lf 141300532297754) (lf 15638012073) (lf 15638012073)) (node (lf 3359007) (lf 1108016358136594444) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13745036271621) (lf 3522857) (lf 13153894414) (lf 13745036271621)) (node (lf 1378133375436873762) (lf 1144026463994478659) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 61029271330831) (lf 7600878308063751618604) (lf 61029271330831) (lf 61029271330831)) (node (lf 13429788193594314408012) (lf 11141128230) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 116560313417880) (lf 3490133) (lf 1098968476816801818) (lf 116560313417880)) (node (lf 9076626847213796245654) (lf 7600896307069098344464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368581) (lf 8855274924974350483510) (lf 14564368581) (lf 14564368581)) (node (lf 16712114389) (lf 1062958374515998790) (lf 16712114389) (lf 16712114389))) (node (node (lf 122056529404054) (lf 3244411) (lf 9224434976534976888868) (lf 122056529404054)) (node (lf 4228309039) (lf 9371720694350722990108) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694811) (lf 9372026965513663807564) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 107761266884616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128104984289417) (lf 1144001175226703902) (lf 137455329034356) (lf 128104984289417)) (node (lf 117661570236615) (lf 9150404802561591132190) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 141301337702412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3416479) (lf 1107976775717404684) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109961364504713) (lf 3391797) (lf 1126007667169984526) (lf 109961364504713)) (node (lf 11363716797751741530148) (lf 1117024657037197347) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7583965263) (lf 9372026947921477763116) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929871) (lf 13288611910) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 118209782210711) (lf 3539297) (lf 891810587452260378) (lf 118209782210711)) (node (lf 12416622761) (lf 7895909108658213191704) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 9372026953419035902006) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 1157562558757945448) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1351717) (lf 711647910458277904) (lf 9076680881059448520742) (lf 1351717)) (node (lf 516157) (lf 8043618171436002656284) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 9372026971011221946454) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 8560235080896750436360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304812884133) (lf 900814488306475052) (lf 8781596042767016542276) (lf 130304812884133)) (node (lf 99135754527527676485877828) (lf 8043699237328807100446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876611) (lf 129753177489422) (lf 876611) (lf 876611)) (node (lf 3244303) (lf 1098976173398310924) (lf 3244303) (lf 3244303)))) (node (node (node (lf 25840603766799) (lf 3547567) (lf 9224110709665224228886) (lf 25840603766799)) (node (lf 16443154597) (lf 5829873768000938803216) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 9298086850338686091310) (lf 14027399313) (lf 14027399313)) (node (lf 139654084812974) (lf 17248927854) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 119307280507017) (lf 3309933) (lf 1126015363751493658) (lf 119307280507017)) (node (lf 138001528610995) (lf 9371729699350954491928) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002144061571222) (lf 9150512904345811009594) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 801715503818178568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1324087979945549858) (lf 819738698689306648) (lf 127556503011396) (lf 1324087979945549858)) (node (lf 1548465) (lf 9372062967922403770396) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 141296371073032) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889967) (lf 801723200399654924) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1071961176731410598) (lf 918829986596020270) (lf 8781695123058330501190) (lf 1071961176731410598)) (node (lf 128107132035209) (lf 9372080983420424912926) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 1071945232067444758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 1107994367903711244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 44533509398537) (lf 3375437) (lf 7748515298953851863062) (lf 44533509398537)) (node (lf 135802102669491) (lf 6420241635954756255760) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995625029) (lf 9150503893848021368884) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445818464107210014896) (lf 1157554858552557618) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10478164998020239958028) (lf 3162487) (lf 137449960325156) (lf 10478164998020239958028)) (node (lf 8389107757) (lf 7379409283991684235292) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 9372062984415078187066) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 8781325793804024987656) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57728185999369) (lf 810734797835231262) (lf 134154512400466) (lf 57728185999369)) (node (lf 11953868503918762827842) (lf 7895990176750040891422) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967038159) (lf 1157559253780561928) (lf 14967038159) (lf 14967038159)) (node (lf 2105599) (lf 11006148620) (lf 2105599) (lf 2105599))) (node (node (lf 11879702701) (lf 963872580610506787) (lf 9003083080138081812562) (lf 11879702701)) (node (lf 59928551661581) (lf 9150539916047970631720) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 747687708901818404) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178789) (lf 90162369609742) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 40134926082057) (lf 3506477) (lf 15838576654) (lf 40134926082057)) (node (lf 12483723443) (lf 1135020364117164099) (lf 12483723443) (lf 12483723443)) (node (lf 100949364644900102929432590) (lf 7600896322462261133356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 1157554857747251238) (lf 16980517101) (lf 16980517101))) (node (node (lf 30238650343447) (lf 3539287) (lf 801731996492808218) (lf 30238650343447)) (node (lf 3825655833) (lf 8043681215233716191248) (lf 3825655833) (lf 3825655833)) (node (lf 16443416773) (lf 9150485880549023481910) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 1157562556476244038) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 3416479) (lf 97867675353126) (lf 1318945)) (node (lf 8523341871) (lf 7600842270470639566876) (lf 8523341871) (lf 8523341871)) (node (lf 14832853203) (lf 9298113889528636407886) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019261) (lf 129751499767816) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8560118005452542083208) (lf 900812289283219496) (lf 9224254840246463135794) (lf 8560118005452542083208)) (node (lf 1646665) (lf 7527109338470707314718) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 134151224066060) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 14093533196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3522869) (lf 1044950569250865166) (lf 900812294652559497)) (node (lf 12416622771) (lf 1144046255204073507) (lf 12416622771) (lf 12416622771)) (node (lf 5436448785) (lf 9371765740242601426990) (lf 5436448785) (lf 5436448785)) (node (lf 62129856700463) (lf 17248698450) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419859607) (lf 3260771) (lf 945863679390810138) (lf 963870386419859607)) (node (lf 16711622825) (lf 6346391613663047041048) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 7527172404258653405242) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 1126029660020228204) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10773096719422698307588) (lf 810727102260609040) (lf 8781596026274342125606) (lf 10773096719422698307588)) (node (lf 499769) (lf 9371783744745506291740) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 9298276025712291807322) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 9224317867551502254088) (lf 2089087) (lf 2089087))) (node (node (lf 129754989985965) (lf 954857684640227372) (lf 9076843027138708570180) (lf 129754989985965)) (node (lf 114912455614661) (lf 9298086841542593069086) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007273) (lf 135250735710222) (lf 2007273) (lf 2007273)) (node (lf 3440913) (lf 945863679390810124) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1215997190170869775) (lf 3260741) (lf 108861718052886) (lf 1215997190170869775)) (node (lf 31339772796951) (lf 8043483056850111528976) (lf 31339772796951) (lf 31339772796951)) (node (lf 12470404365078758056002) (lf 9298239972726016966702) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1974385) (lf 17248977012) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3309935) (lf 7305658340891777351716) (lf 32437673631771)) (node (lf 137451705696443) (lf 7896161310237346398232) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 9150539925943575281722) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 1062924286097981448) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11678318759) (lf 1116976278525206552) (lf 135253084520516) (lf 11678318759)) (node (lf 1515681) (lf 7895963155152276619294) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 141296371187720) (lf 8523604059) (lf 8523604059)) (node (lf 140204310388959) (lf 1044917583901540364) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 130854635823270) (lf 1080959575597277230) (lf 9003074066341757288518) (lf 130854635823270)) (node (lf 8560226109437932765320) (lf 8855247895680004816936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098088) (lf 1125988427595989014) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195163) (lf 1098993765584617484) (lf 3195163) (lf 3195163)))) (node (node (node (lf 114910844559497) (lf 3359055) (lf 9076680872263355498518) (lf 114910844559497)) (node (lf 105015642841255) (lf 9150359758868735950864) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045637) (lf 8855364995867386429492) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 1157552660737228868) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 3277175) (lf 9076680879959936892964) (lf 17044242358287)) (node (lf 12685107357) (lf 7895918118056491204636) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 9371873840927309676616) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445885018) (lf 6125057697579801018376) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 97318121824421) (lf 900806791724818462) (lf 130857453863016) (lf 97318121824421)) (node (lf 117111747322053) (lf 6862999530218191224862) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 141297310679052) (lf 14966972575) (lf 14966972575)) (node (lf 3162371) (lf 1071946878649925644) (lf 3162371) (lf 3162371))) (node (node (lf 11879686313) (lf 1116994970222805027) (lf 9224444023316650246252) (lf 11879686313)) (node (lf 100344827939109294114897932) (lf 9150666016837537234984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255299691) (lf 17248321572) (lf 8255299691) (lf 8255299691)) (node (lf 3309861) (lf 11006148622) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 872488965) (lf 3260711) (lf 1098968476816801806) (lf 872488965)) (node (lf 16174686353) (lf 1144024264971190339) (lf 16174686353) (lf 16174686353)) (node (lf 15906611405) (lf 8855220876281263800364) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478797) (lf 1157554857613033508) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936845490254913672) (lf 3227987) (lf 8781596017478249103382) (lf 936845490254913672)) (node (lf 135801968418967) (lf 7822230214356251344912) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368595) (lf 9150666023434607001652) (lf 14564368595) (lf 14564368595)) (node (lf 1675407239156768852) (lf 1157562556342026308) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 52231030431771) (lf 3424633) (lf 8560235096289913225252) (lf 52231030431771)) (node (lf 12684992669) (lf 9371657643955939688476) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 9150548940839411433544) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 8781388844198808289288) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104984289447) (lf 981871586225709086) (lf 134156257230956) (lf 128104984289447)) (node (lf 1630279) (lf 9150395795362336374814) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 91268122460172) (lf 778273) (lf 778273)) (node (lf 3252619) (lf 801731996492808204) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083657228297) (lf 3162419) (lf 891810587452260366) (lf 9740205152083657228297)) (node (lf 33538661834789) (lf 1144030862041055299) (lf 33538661834789) (lf 33538661834789)) (node (lf 16040714439) (lf 9371846803936382615596) (lf 16040714439) (lf 16040714439)) (node (lf 132507057627309) (lf 11946434610) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047977422454807) (lf 3318163) (lf 15570108442) (lf 1252047977422454807)) (node (lf 3825541145) (lf 9150666003643397701648) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 9150512902146787754038) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 1108000967859552338) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319071) (lf 3359103) (lf 129753513033766) (lf 1319071)) (node (lf 17114325179) (lf 8043600157037493141532) (lf 17114325179) (lf 17114325179)) (node (lf 16846151899) (lf 9372081009808703979598) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672121417788) (lf 8707664918298619166728) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 59927477723173) (lf 1116985074618228776) (lf 8560181070686570725444) (lf 59927477723173)) (node (lf 57729796874311) (lf 8855274911780210950174) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810593) (lf 270350) (lf 1810593) (lf 1810593)) (node (lf 3293449) (lf 16509747212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 24740957888517) (lf 3350935) (lf 1126029657402867726) (lf 24740957888517)) (node (lf 12148170917) (lf 1144050653250650179) (lf 12148170917) (lf 12148170917)) (node (lf 14027448521) (lf 9297996778346138517550) (lf 14027448521) (lf 14027448521)) (node (lf 13503521126143666798638) (lf 15838576673) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10330573015638421454856) (lf 3260777) (lf 1126007667169984538) (lf 10330573015638421454856)) (node (lf 67624059232283) (lf 8043492068447412797464) (lf 67624059232283) (lf 67624059232283)) (node (lf 118211661586583) (lf 9371846811632964010042) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654554370230) (lf 1126035157578367094) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 12148088997) (lf 1116971880478433296) (lf 129754318340146) (lf 12148088997)) (node (lf 96718788214909369626001440) (lf 8043735265026314502172) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 9372081032898448162936) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227999) (lf 97859890429964) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 61026049777679) (lf 1116987273641295907) (lf 9224471022924181962820) (lf 61026049777679)) (node (lf 114912455614601) (lf 9150566932148176764958) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941669) (lf 17248206870) (lf 1941669) (lf 1941669)) (node (lf 3211543) (lf 1107993268392067084) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187857) (lf 3227975) (lf 134150485868566) (lf 1187857)) (node (lf 65425170161687) (lf 6862900443329807499280) (lf 65425170161687) (lf 65425170161687)) (node (lf 119861130461395) (lf 9371765743541136310324) (lf 119861130461395) (lf 119861130461395)) (node (lf 132507192107241) (lf 16778535034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1270064574955225115) (lf 3482023) (lf 108862657576996) (lf 1270064574955225115)) (node (lf 4094124077) (lf 9372080980121890029592) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 9150566947541339553850) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302006923448) (lf 945830694041534472) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112241189) (lf 783712101566103580) (lf 130855172161606) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 7822194193255813709854) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 1157532865501102088) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099197104318) (lf 1125982378402168844) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7583703087) (lf 963869282075574307) (lf 8781695129655400267858) (lf 7583703087)) (node (lf 1695949) (lf 8043618178033072422952) (lf 1695949) (lf 1695949)) (node (lf 16175145129) (lf 2105370) (lf 16175145129) (lf 16175145129)) (node (lf 3440925) (lf 1108015258624950284) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4630618117) (lf 3424553) (lf 945847186716147726) (lf 4630618117)) (node (lf 11289668611578937106466) (lf 1117004865827602499) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 61029271330887) (lf 7822230229749414133804) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727060930605) (lf 1157562554194542628) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670941) (lf 3391829) (lf 11006148634) (lf 14295670941)) (node (lf 7010591510958326464662) (lf 7600878292670588829712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 9372080995515052818484) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980582645) (lf 1157540566243360838) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550798358) (lf 3539321) (lf 8781695104366632828964) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 7527046286976412385308) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195859) (lf 9372062992111659581512) (lf 67626341195859) (lf 67626341195859)) (node (lf 138555311210682) (lf 7748380183268449107976) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 97318121808009) (lf 1116979577060089886) (lf 135255903092846) (lf 97318121808009)) (node (lf 1468220762355195970) (lf 7822239229252087496734) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 97859890585612) (lf 1056857) (lf 1056857)) (node (lf 3318163) (lf 1062940778772611084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3309875) (lf 1044942872669356046) (lf 110512261177481)) (node (lf 64325524299813) (lf 1144031961552699427) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 9150539918246993887276) (lf 1712209) (lf 1712209)) (node (lf 1135039063399170220) (lf 13154394180) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 100615985504407) (lf 3473761) (lf 16509747226) (lf 100615985504407)) (node (lf 12416639145) (lf 9372080975723843518480) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 9371900852629469298742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537923154006) (lf 1157559260223012968) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 303139) (lf 3473791) (lf 137450094542886) (lf 303139)) (node (lf 12819226783) (lf 7600896313666168111132) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 9372026969911710318676) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 9002893888271801679880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11068532865974057410572) (lf 819749694678155308) (lf 9224263857341322543172) (lf 11068532865974057410572)) (node (lf 57729796874309) (lf 8043681222930297585694) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105553) (lf 108862456250382) (lf 2105553) (lf 2105553)) (node (lf 3293453) (lf 945853783786012684) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887797112474236461060) (lf 3473729) (lf 8781388851895389683734) (lf 9887797112474236461060)) (node (lf 16443187381) (lf 5829855753602429288464) (lf 16443187381) (lf 16443187381)) (node (lf 16174948557) (lf 9371846805035894243374) (lf 16174948557) (lf 16174948557)) (node (lf 132507191861423) (lf 15972810785) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893321) (lf 3506539) (lf 1107994367903711258) (lf 10268893321)) (node (lf 67623924949019) (lf 7895963151853741735960) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116066455) (lf 9298077849736501100602) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 738665108095467528) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30239724216359) (lf 711652306357305368) (lf 137450899849266) (lf 30239724216359)) (node (lf 1564833) (lf 9298140883638609985564) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 141303082745889) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 738672804676943884) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 131403519221927) (lf 1144008871808360492) (lf 9002956972751445442630) (lf 131403519221927)) (node (lf 114912455598217) (lf 9372026940224896368670) (lf 114912455598217) (lf 114912455598217)) (node (lf 1099008067021340836) (lf 1157552657650221078) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3326231) (lf 1062958370958917644) (lf 3326231) (lf 3326231)))) (node (node (node (lf 26939175854089) (lf 3424585) (lf 8560090973405255712790) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 8043492064049366286352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 8855337974269622157364) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1157540564901183538) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 33537051025421) (lf 3277173) (lf 130852890460196) (lf 33537051025421)) (node (lf 4094074909) (lf 6641539521041959993372) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 9298239979323086733370) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979483) (lf 6051207670890045292552) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727649128485) (lf 774706000279396382) (lf 127557442535506) (lf 57727649128485)) (node (lf 1613893) (lf 9297933719155262193694) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1157554855733985288) (lf 14967070927) (lf 14967070927)) (node (lf 1056893) (lf 115454224056332) (lf 1056893) (lf 1056893))) (node (node (lf 3288670225) (lf 1116992771199516707) (lf 9003074072938827055186) (lf 3288670225)) (node (lf 1679437) (lf 7822320299542938452008) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 141302814277658) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 1108019656671526924) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 22541666230281) (lf 3375405) (lf 13288128526) (lf 22541666230281)) (node (lf 102816619602099) (lf 981897974504865859) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322920488879407095878) (lf 9150404810258172526636) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 13429788193594314407980) (lf 17248337958) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14228553880) (lf 3539285) (lf 1107975676205760538) (lf 14228553880)) (node (lf 9076653869361651826838) (lf 8043618164838932889616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449557) (lf 9150422830154240180278) (lf 16443449557) (lf 16443449557)) (node (lf 16712114357) (lf 1157554859894734918) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581619609750) (lf 3277179) (lf 9003083054849314373668) (lf 999903581619609750)) (node (lf 4228309023) (lf 6715398554930970476572) (lf 4228309023) (lf 4228309023)) (node (lf 12765696389844770185298) (lf 9372062994310682837068) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727732084829) (lf 108860778528776) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6789194545579406164104) (lf 1144001175226966046) (lf 137455463252086) (lf 6789194545579406164104)) (node (lf 13826064583) (lf 9297978755151535980574) (lf 13826064583) (lf 13826064583)) (node (lf 1827037) (lf 141302814277644) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 11945787404) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109962438246537) (lf 3424565) (lf 1071965570347876366) (lf 109962438246537)) (node (lf 11363716799950764785700) (lf 1117024657037197379) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5436465169) (lf 9298276000423524368428) (lf 5436465169) (lf 5436465169)) (node (lf 62129856929839) (lf 17248600134) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100066162573463) (lf 3162467) (lf 1071954575231434778) (lf 100066162573463)) (node (lf 12416622745) (lf 8043483061248158040088) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 9298276005921082507318) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672215) (lf 1157559260491448428) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 756683906732064784) (lf 9002902911963730853926) (lf 29140078370853)) (node (lf 516153) (lf 8855274910680699322396) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 9372081014206750490710) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 8707809033486695284744) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103365905588388) (lf 918828887084204067) (lf 9002956971651933814852) (lf 103365905588388)) (node (lf 99135164195684672269221896) (lf 9150503881753393463326) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 876579) (lf 141303216979982) (lf 876579) (lf 876579)) (node (lf 3293455) (lf 1107983372787269644) (lf 3293455) (lf 3293455)))) (node (node (node (lf 43432789811215) (lf 3178821) (lf 91269531746326) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 6420169578360718196752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948497) (lf 9371873826633658515502) (lf 16174948497) (lf 16174948497)) (node (lf 131957436039342) (lf 16375513121) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12416393353) (lf 3211631) (lf 1126030756914511898) (lf 12416393353)) (node (lf 104466222637234) (lf 9371765728147973521432) (lf 104466222637234) (lf 104466222637234)) (node (lf 9076770979996205891734) (lf 9371873833230728282170) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950812216) (lf 882780298318807048) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1324087980348203042) (lf 1080947480969109528) (lf 129755526299716) (lf 1324087980348203042)) (node (lf 1548449) (lf 9372080982320913285148) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 88519812956168) (lf 1826911) (lf 1826911)) (node (lf 140204578889951) (lf 882787994900283404) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130853696299174) (lf 927837185984978990) (lf 9003056051943247773766) (lf 130853696299174)) (node (lf 128107668906121) (lf 9371720700947792756776) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 1098966829831716886) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473689) (lf 1044950569250865164) (lf 3473689) (lf 3473689)))) (node (node (node (lf 82209907429036952849072140) (lf 3391821) (lf 8560172038198548529174) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 6862963493724590800912) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045651) (lf 9298077846437966217268) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445818464107209818288) (lf 1157559256599134258) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832607389) (lf 3211639) (lf 7305793448880598712356) (lf 14832607389)) (node (lf 8389107741) (lf 7526983236581629083676) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 9371864833728054919240) (lf 16711885015) (lf 16711885015)) (node (lf 69827243630651) (lf 738665108095582216) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 89462576903014139050622984) (lf 810734798842003486) (lf 135254024044626) (lf 89462576903014139050622984)) (node (lf 11953832472922519257092) (lf 8043564129339985739806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587351) (lf 1107974028146950152) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 882795691481792524) (lf 2105597) (lf 2105597))) (node (node (lf 11879702697) (lf 981886979388497978) (lf 9076870056433054236754) (lf 11879702697)) (node (lf 59929625468941) (lf 9371900844932887904296) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664621220008) (lf 11006148641) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195173) (lf 213006) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 9740061028098951421956) (lf 3522861) (lf 15972810766) (lf 9740061028098951421956)) (node (lf 12483739827) (lf 1144027563506122819) (lf 12483739827) (lf 12483739827)) (node (lf 14027448519) (lf 8043618180232095678508) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 1157559255793827878) (lf 16175177933) (lf 16175177933))) (node (node (lf 47830836387863) (lf 3359067) (lf 11945787418) (lf 47830836387863)) (node (lf 8120639543) (lf 7600977371862391160848) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 9371846809433940754486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 1157552661676752978) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270367) (lf 3441021) (lf 107763280150566) (lf 270367)) (node (lf 8523341855) (lf 8043564128240474112028) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139091) (lf 9150666037728258162766) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 130851011411976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8560118009301034123400) (lf 918826688061136936) (lf 7748524321546269409330) (lf 8560118009301034123400)) (node (lf 44535120453701) (lf 7600896314765679738910) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 141303619682316) (lf 1826977) (lf 1826977)) (node (lf 3178761) (lf 15570108428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740152582149) (lf 3359031) (lf 1062964968028782606) (lf 24740152582149)) (node (lf 134702591025331) (lf 1144046255204073539) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 7600896323561772761134) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324303) (lf 15570108449) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117659959279767) (lf 3309923) (lf 1044942872669356058) (lf 117659959279767)) (node (lf 16711622809) (lf 6420178589958019465240) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 8043681238323460374586) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654621749462) (lf 1157562559026380908) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10773132748219717271556) (lf 954842291477438480) (lf 107764085456946) (lf 10773132748219717271556)) (node (lf 499761) (lf 8043681221830785957916) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 9372063002007264231514) (lf 6241755165) (lf 6241755165)) (node (lf 69827243729007) (lf 9076861008551869251592) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 129754989961380) (lf 963864884028997667) (lf 9224416979728653418564) (lf 129754989961380)) (node (lf 119310502125765) (lf 8043735266125826129950) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908933) (lf 137449758998542) (lf 1908933) (lf 1908933)) (node (lf 3457297) (lf 1044942872669356044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1216014782356914191) (lf 3293509) (lf 115458787917846) (lf 1216014782356914191)) (node (lf 31339772698647) (lf 9371648630159615164432) (lf 31339772698647) (lf 31339772698647)) (node (lf 1522263958689046594) (lf 9298276001523035996206) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 62129856946281) (lf 16509747233) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029859676187) (lf 3375473) (lf 8781397866791225835556) (lf 50029859676187)) (node (lf 137451571470514) (lf 9150539907251877609496) (lf 137451571470514) (lf 137451571470514)) (node (lf 5973401685) (lf 9298113878533520130106) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456441) (lf 1098953083653816328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12215189671) (lf 1143997876691820568) (lf 137452107808836) (lf 12215189671)) (node (lf 2105529) (lf 8043537107742221467678) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 747686057956655112) (lf 6376087583) (lf 6376087583)) (node (lf 140204310388927) (lf 1062931982679457804) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1450033) (lf 1116988373152940067) (lf 9224434995226674561094) (lf 1450033)) (node (lf 8560262138234951729288) (lf 9371756729744811786280) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551554600) (lf 141298384551962) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3244315) (lf 1108000964973576204) (lf 3244315) (lf 3244315)))) (node (node (node (lf 96767761850504) (lf 3408207) (lf 9224254824853300346902) (lf 96767761850504)) (node (lf 105015642841239) (lf 9297933711458680799248) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 9150512901047276126260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 1157554859760517188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870935) (lf 3309943) (lf 9224254832549881741348) (lf 34636696870935)) (node (lf 16980091067) (lf 8043492070646436053020) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 7896161336625625464904) (lf 14564368537) (lf 14564368537)) (node (lf 13946297033705294348346) (lf 90169080578056) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 101716168335525) (lf 918821190502998046) (lf 134155988795496) (lf 101716168335525)) (node (lf 13758963909) (lf 7527082316872943042590) (lf 13758963909) (lf 13758963909)) (node (lf 17114587295) (lf 17247191052) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 1098968476816801804) (lf 3187075) (lf 3187075))) (node (node (lf 11879686289) (lf 1144016568389754938) (lf 9076897093423981297774) (lf 11879686289)) (node (lf 14027432133) (lf 9372026945722454507560) (lf 14027432133) (lf 14027432133)) (node (lf 1630370142700273771) (lf 1157522971775352868) (lf 1630370142700273771) (lf 1630370142700273771)) (node (lf 3326245) (lf 882795691481792526) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p43208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec65a9313265a238c3cb89070faa353c3bc8cb90eee32ec3b586db0db21a046588c6701964c72996d23b0eea1dec65a876b0b5e1694332843b26571024651531383e207cc5f1802f152532c604d86a524761dd42d5859d1d560f3474b84d9095a32c291dc7750ef232e43bb8cbb0ed60d7c1ac83510c0248ec2e385bb0b861b046a68eb11d5e1b3c33f86810d9a32bc633808f04ae0234594821f15ae150417b9313019a1f4c3ca891b0e4e4ca637582dca6271dd43bb8cbb0ef232e42dd923b0b863abc33f8caf0d02319c2e285ab011a2b5c2e385af06c60d7c0099312a64f07cc2218664a64b0bc4394532385ee150436d87292643241498fc91d12354c760468ad6a63712049688904a6331ff498bc8a710bd48ee3ba877b196a1de465c85d3193e17545f185d10c021dac2d785ab06c60d7c1a885c50b8e0f8c0cc8013005e00c40b08a9315ae04940f98443055613c406687d50f2e238c91d8660906f20dc484891e8fb71e743ed485790ae244447a53158d023972989c3e30342327c00e8be2a6230ddc987c5b910ae4c3648888b6a617118c444c0051112236c3c4530990021e7e488879ea4c3200c0ab480b901649841c75307898e0e6a982c7750af616ca981c54901f14c061928118a5ff17c43744b13a5fe0bac1738b12a5ff2c3417a8b3aa5fb4b7c42652f1889a4bc296ed2dd01e94b8e2ce877525c54bee1a8859d02314b4e2ca92d309054be62ca874f124e22a2977c1290a924bba97bc83504714bd609482fd06420d9a979c1f503794bc61be83daa5df15bc2d9467b8ef6114c33d52ed84ca09a47c352eb8ef619ea974c84b068d191e32f8646a5cf17340d052cfa59e0d1a972c14303414b8e32a842ca5c31e7445a523b8c6207623e3d23b0f8d4b7e3cb8906a5bb16543f2891d11554b6e42592d9923a206296bc161032d4b1618692c4a5ab04a42a980f8a5a722ac968c91d111d22c63cd88b10b29442e88184a9221521ee459887aa59f2124493c929124d4b363ee92cb92261f1a962c2e5053608341a392c504614b2648e8834a58f08e41a392c5906a247442552c38a021b9a960c0eb257f221c3efc8fb0fbd4af6167913ea577171c0de52b989d2120a95bc49d04ad4ad616a827d043d4ace2fa86e895972b2c3408ac8a563360c6c08366a55f03d411c87e7255b242441b52ab82860c0412b52a9860207f41b34113824e044a953c44d254b0df41f152a38aa21cea55dc12702562aea950ce131c2e0d9a94fc32105ad4a76048929d0131483690687c6a53b13fc94b529b848e024294cc12b0a06036a94bc12b01b54a5619182dca527049c1928112a5230194947d28910cd4a36032928b900a4a2647d87b4a50f12448b05285898a11b2941c7550d8d1d4e3b68752a5031dbc2a0834701ea212c93fc91d0fc949f63b9866324f70d1c47288e7109d185e3b787730c2d49e6248846aa4ef221c93ac8fb122922664948898a4e7237c43ec92910f949c6445868d0f1e23c2468c91111a149be4018152917322e42dc4c51900e1f2e46d87ca97fb1ddc5fe8c50a4db071c6d54461829a1dec3ba836306a211840e98654a4d749741c6486b914e21aa3c2c785000949a69158800a4cf301c3ef5265800a1e363c7878c8f271e4c405526390160e44930c79310d91e0e3c1836b10ca0e42912c36d24491ece48987b2a4bf131c05f5235826248d40ab525d90d6229c404525b8ef61de42eb85d9196548c61b69230a4b31dec3ba8652a463129c912c39108c6483e432920d92262212230c7770eea11843844bf786f62f6e42b877f0efb1df40024bd98022050245ec13124611ffe2fc85b888c314a45ed84611ca91e2e3c987fe88c338f42d285070b56489424f84610b8e1e2a230c14d06a20d8c0ea85070eea0d7c45e85bb03323974718920f08f211845fb864117b122f6283878ba41a11861b681310b7222f43c5888908c2494672e84791c61489628381310b7a170c2e5920d1c6237f4907801106da1de43bb85b9116e22f43bf878b0fea222409f846117bb088423786a297b714a471e85070eee1dd438585bf1c8a1714726835906a20b5c0a6836303aa16fc1af85cd033217142e481310ef61de43ba8e551cba483c906865f17b61b2c9288e63244a2f7292bc36d08c149569118882a43b001490e8140a47b04c491e5253914e222a928c36d0d064932925d24b0b71493e1b68685249b16e4230924b917a492646d8888900716e440189131171491e3bb877506b20d44922c2d70e15490e1b68463042a490644588a7105d48fe25086bea47b071c0ab523b922620a291cc16702a948de0988263181316e46048214a46b200c3c18829042948ce9098828a463098c10a522f917a16e2916c827245724443fa5229a44e30242dc52278456084a3d5c9110f55302645e882d91b620b2603c8fb0f092ff63bd87771812301a5edc77b0ef21dd46008bfd0c762f6a912c2170d81488e4888856a4431de43ba84c50d7d30263bd87770c22184c62e4c0798121834603521f800a48763fa89110ef9486e45c9219922621923c3c787117722ec2dc5217898e11b290ac8fb1175484e4898802a42304c470b520f9c8a059c6fe520d8bf23932905c13102ad083e099820ea41304cc108445d86da1172903c36306be05640cc52058b5e16ac901c39307b1) (q (ReplayFast.packedGroup 6 0x12963ce88a488771de43ba836507d234fc97d80df17a5103e2d2836506b203e21c5c9290fd90bd620282338eee1dec317836306b2171c0db421182921dec3bc87770eea1dac2d785ab0cfa172411986a3044209541258c670b8616f45948e7f1a9e381c75583690022084474b83d9074634146878d0b1a2214dc274843b0baa04fc3fa877f10c60bd45498c2685eb07b417a87291236247c3ca87971156238444885950cc2120420784a50715084659485c304661ddc3bc86a3049608442349221098e20da594c5c304661ddc3bc8bde8f1f033459480f48423170c11987770ef21a8c125825518ce08842e48d6f0eea39fc7508e7506d2374c35f86c109420964108882f0f1e222c23185070e1237c475f4dd39cea3ae441b80cf1a2612846e9825904221ad46ffc82911ef244c47b4dd386ca4bec05b4d1386ca4bec05c4bdf8d46095468981488467170c11985c91ade052491d8bde9a130b3c6044c67825e04cc6ff4bdf9cfe124c23785cb0d42381c0088ea106d216941b2835917be033c07c8090980316bc1b28363010600d25efce7502661de43ba88370d7e2f5e25088579112117a3c4c789000920de6e98e7506be0d441498eb904ca0432119cd090466124c23785c9029216ac2ce85cb0496086c14185c31526096414284d5195e3ae41cc8e7f1d42381c6e9839d06d2004425586b510ae0de2119c67d02921de43bb87750ed60d8c1af8c670416172c12585c3152616f465781991d56387470381671802300c5ef8bd70a7a0bb41528729106e08ca633cd09262a172c633931d8ef21dd43604c678292170c6898c66a62b1de43ba835f06a20a3c14884cf0d7d34262e485af0b5634242de83d8a5ef033c05d4d098b9605242e485c309261dec3bc87750b5616741b1835f0b7a4bdc6578e7f1d2e3aac1d18d0b1a1e34242ea86bf0d822fc4269828d03314bde2e18a929973241c1d98cb89a1316742d584d10eea4bdc6848e971d42129c75c52f78ef61ddc3ba8d110c1a342a6b7c5bd1add344e5498caf8ef61ddc3ba8caf1a2635126f8c5151be14ade097921f027d319e73a8eb906be0d446334eb7810e2aa26b7c1490b863adc6b7923b8eee1dd42e5923b0c1a1844957ca93187148ee3bd87770eea35145498cae9adf16bc2d583e30ef61de43ba8d6f1d56350c68585d917fd3ade1b1835f1d6d486e3068e4c9d6f172c0d04d6f8b5e16ac1f187790eea3aac73f8d6f0766343c2ea8bf09ad3006c6b64d1789a61afa68ac7790eee1dd46a386ab1a6d344e3088c3899ef1ddc3ba877b1a8a16bc1b2836306b2021c0e08aaf187201143088d98995f1dec3ba8cae99730e947484cb58ef61de42fb87751a862b945ff8d0b0bb200746b64caf8c1a184c61a4ca386be0d6495b4c7986f64c6409f47c38f3a1f0a614c1651c3527ce00b8d6c829327cc6148149152530a60a487750eee34643bd8d151852183c7264c1987162fce90d85b89687048495749f382920d8c1ac81bd13e52a8627880cc93e727cc3ba877b1a2a05243bb8d191852183c2e58eb693e71dd43bc8d170ef6345460c85d319ee17545f98c9f154205243bb8d190d0219fc63c8d13028630a44f98b42993f16bc1b28363005e021a60cc5c11831319e70e829104c6043260cc35902920d8c3ba877b1a2a1ddc68c8eab0c1e06f46144be3916e16e20a4c7770ef618bc1b18359036e1ddc5f1877b029218ba5f1c7770eea1de468b8d1918f2170c98a4b43811e2d0a594c7e5123a1f4a56bc79911c92a4e1b18359037127ce30780411b31241e6b48d67074635b2471c8e710e104363ba877b196a241c64f843f0ef232e42e9877719762f8c60c860f0ed607b433288e50f3222bc42788e30f2e1f54549923b1d6e1a046338ca315ae0aac09189f309da023c064810d1651328e4f987750ef632d43bc8cb9120e327c2e984ed24761ddc65d876b06c60d646578ca3011a319c17882a50db624140e08795026a4bda651c9f30eea1de465c8777194632ea657ca9313e61dd43bd8cb50ef232e491d8777197630643078eb719471a046574a938b7a1dd43bd8cb50ef232e44838c9f0ba648ec3bb8cbb0b5e1694755860d19462a4c2044caf811a319a549c49d13e71dd43bd8cb50ef232e44838c9f0ba61ddc65d8caf0cfe27cc2df85c91d5d27ce3ba8caf0b4a16bc91d87750eee32ec3bd8cb5120e327c995860d06e239fa483c77513e6328c48380130b5e0d941b18087263a2a4a998c36f08114cb61be840897c748ec1b183590379241e3ba877919721dec65a85af0b560d8c1af89070ba217545f1932d25ce0f8a996c7750ef632d43bc8cb9120e17545f1802f152627cc651931d8eea1dec65a87771976183491d836306b2366402281bd18314c4e03d8b998f7a1e5c3ea80cc821b026c3bb877519761dac2ce836506a2150417b8595068e043408b8b989963050c0e049078eea1ddc65d877b196a241c3068ca313e748ec2d785a506fe1022483d23b0eea1de465c877b196a1ddc65d876b1ade3aac1e99313265a238c3cb8907263a27cc657867f09d21b6a4f9c7750ef232e491d8d6f263a3aac1e683d30ef632d4989932d11c61e5c4078e7f1d2e0e744f9846f1962138c2788ad700622f8c0bd8011071e0de4997d22310c54c7615482ab17c600c456b4cb1a47635bc75583d30eea) (ReplayFast.packedGroup 6 0x1dd43bd83510b3a00f404d8365022e2f3c06f87771a8a0bdc2a081210ed616bc2d2879a821b1ddc3ba877b1a8a0bdc2a081210ed616bc2d287ef021a2b943cdcd6f01e637cc3f582110f36248c39485c91ab904363f787750ef60d442ce803d01360d9408b8bcf0eee35143bc8d430b4a027c04e8d35021a212c41a8d2f08ca1c2c2954835855613c417b854102421de43bb876b06be0d44237867f1be603cc351824b0fca20d4149484b807a1dd43bd83510b3a026c1b28117179e027404f87791a8613c43f785070eee351417b8541024228f4161884b1a5e19fc6f980f30d46092c3f38de90f2e490c447c89109011fbe3ba877b06a2167401e809b06ca045c5e7835902020374678888f1a5e4ca43f7488f8eea1dec1a8859d007a026c1b28117179e0374678884b15ca03f46b783e9042236ea425c7750ef60d442ce803d01360d9408b8bcf0eee35143bc8d430ed616ac2d284f10556027c04e8d35021a119426a852b0d4a1bac425867d0d02127c64585cd042e328a425c2f70a821c9499086d6906b1e5435289050dad1fbe3bb87750ef6351417b854102421de46a1876b0b5e0d941b1867f09d21c9448d891f12461e543cb879b0fa622ac44887eb0b2a120c5aa83f102920f94690843708662aa46858087193e00b40098bff15ca0aa4066406b8b86102201ec7750ef60d8c1ac803d00d606dc61a406b8eee1dd43bd8d450a82048403587950fca2d542d7836506c601043f7403d8b8e00f40358795111e1ddc3ba877b1a8a15043bc8d430b5e169441a840906de0df4697867f257120d63ba877b0eee3514035879502921f942a0812106c60d645aa804b037a30d201ec06b0f2a246c44787770eea1dec6a282f70a821de46a1876b0b5e169468584ed007a34bc33f87290c021734204814900df0dc4241403d80de04d40358795106a1f943bb87750ef6351417b854102421de46a185af06ca0d8c5aa8071191600f43f7c083155100f63bd877500ce010401e8c3480e31a041528238807b050c046803c80df01ac3ca87e50eee1dd43bd8d450a8204843bc8d430b5e0d941b18087155201bc69780710d02322c5aa8041186a050c3f7808d19691fbe3ba877b0b5e0d8c1b2808715521ddc6a28541024201ac3ca87e516aa010c0a4806f1a5e16ac2e092a480e31dec3ba806b0f2a01bc697891b0fca1ddc6a282f70a821dac39287290c021bac3ba877b0b5e0d8c1b2808715521ddc6a282f70a8204842d2859d16aa03cc021814908121274248852b1d4a145469d406f8eea1dec2d7836306ca021c554891b111e1f943bb8d4505ee150409087791a861dac2d2867f09d21ca43008b550906010c1b78409029101b609080f480d71dd43bd81210ef2350c3e9806b15ca13c415580c880d701ac6b78d6880d71dd43bd85af06ca0d8c0358aa9019e021a035c7750ef21dec6a188a51a6a138c45587ef0eee35142a081210ed601ac19b829f021a02bc0678bcf0aca1654088807100da3552035c9050eea1dec0358c8b0ef2350c4528d3509c601bc42587771a8a0bdc090876b06b20d441a38d6f0dae1aac08680af179e0c44678821705ad01be3bd8775068207bc0f58bff186a1dd43bc877b1a861dac6b780cf00de1b6a452c7750ef601ac645890510961ddc6a282f702421de46a1876b0b5e0d941b180b101662f3c086829f062e0d1c6b780cf011a021c6978aa909d207bc0f586db17fe30d4037c5d1114901ae42587ef0fa61ddc3ba877b1a8a0bdc09087791a861dac2d7836506c61a04152923b15ca37642c184e309da34d46858d69016202cc5e7810d062e0d1c0418aa900de1dec3ba85ab06be0ce40f7806b17fe04440188bcf01624a5a037c7750ef61de46a18dd909da342c2718d350b061f4c91d8ae5054a212c3f787771a8a0bdc090876b1afa02c40598bcf021a0c5c1a3811103de01bc5ff80311aa937663ba87790ef6350c15287771a8a1a043b589050db61f4c91d8ae525b61ddc3ba877b1a8a1de46a1868125ca35a66ec8d6904214b963ba877b0b5e0d941b180cf010e2aa40218d6902914b6e2e887750ef21dec6a182a50eee351434082f70a820d8c1af8d7d1686033c09a8d55034205cc5ff523b854a048427880c89d7f1de43ba82850d8137ae4568dea9d731f5c408c8e710211e3e091878e9d430d1c065884d1ceb24243ea4e1d909a0d1a703d2db068d37c697e83469033206448e87ba9bdb1dec3ba85af25c619626f5c53d0b29374e09193129b471f5448487bc912b1e6c44a4d6f8eee1dd43bd8d450ef2350c33f86811a5e0234645483f925220fa6b4c77b0eea16bc2d2836506c60d641f483e71a76020c07c92fb1a422aa45a98bcf00ae037c6d14d5d8c0210226a7c2ab0dae03344868cb991661f62613ce311c6e0e8c7224bdf8bae35a25e9c0b3252d2d5617b80f496531a0499249079972241c73d83ad1cf908ce119867f155b170c72e49f38f36048c3ec80cc914b0d8c1af92e48fdb17544f9423384661fb241bc38b11511fb623787bf8b4a0d941ac80f901251e762ca877f8faa2424456443b88de024a119c7790eea0bd4119840f16aa10ec5e9877f0b3a0d941a880cf022d10ee3bc87750b5e0d941b1843b07ce368c692808300ae2ab23ccc7990f7d1dfe3bc87750b5616bc1ed8d0f087637ac6f683a51ab9))) (q (ReplayFast.packedGroup 6 0xac1c383b910de2424456876b06ca16741a880cf011a022408d8dcf1a662d5c5ea810b0a761652084c6d3007a1ddc3ba87791a8e34442e981a71ada0aa46a682111d5e380c21f84ed00560e1c1dc887111ce1f5c43988b310a21dac1b285af0b3a0d8c1a882a5045e033457380cf0236373c5ea810901060d1c0f98aae834f1de43bd802b0b761ddc3ba8397073217dc01e8d11087e351c27683870ba60ee443888e70fae21cc45988e910a2243410883650b5616741af83510faa046c5ea811f102a13140d38d7501b635e457386cf0199069e3bb87750b3a0d441b2811b17aa047c15487791a8e00f43b5835f031a2a4c14b8c39197607b414f83170cca0d1c0d581a71b05205615487770eea1de46a3803d0ed616ac2ce84d50d4a1b641a08665152632bc1f38d188fab00ac2df8399098e1f040678c008da71ddc3ba8d11055200ac10883650b5e16ac2d2836306be004c0428aaf00d2006400d8ae71806036c0d08399098e16fc24f8d331b26367c23c8d9485531ddc3ba87791a8e00f41b285af06c60aa40428aaf0da61f5468885c10ba62a046d947d58b5e0aa42d585c10b9a0f8a3e0cd67042235d43bb87750b5616946b5849f08f234ca369cd65055304d43bb87750ef2351c01e8013155207c4369802f005a300c57385d505522c1c09184f11d720332369caa900560f0c5a881f1002608443bb87750ef2351c01e876b06c60d445578125102a1754601803103022b9c3698e1f055613c40668dd31b761f6420788b311d21f0433046d38eea1ddc55487791a8e00f440a85d5180600c45738181155e049401583c316a207c4009876b06c60d4436a86d3019a374c3ec87d51166242447487bd00f2103c330863103b6318c0e38e16881f1ddc3ba85af0b4a1804207840916ae010c68c48158eea1ddc557812515522d440f88013026a1de46a3803d0ed62b94318866311ca23ac47388550fae20545838c0300622b9c1558aa0960f0aa40bd4ae580562aa41e6836306a21efc0c081d902b91efe7568db30eee1dd41b183510f7e386a554c01300560e1c3bb87750ef2351c01e876b06c60d44688843f0ba613b41dc8873116623a42e08db3193e2abc01b81f30302198c70d87c18c621efe0e38bec80571efc3ba87770b5e0d8c1b2802b010a2abc3e085bf15512a060348d968f8317343dfc7750eee16bc1b183650056021455785ab07b61efc68885c1120d1efe2d787770eea169455485bb081233dc68c402b8eee1dd43bc8d47007a004c01585d30baa344460181f1006200bc5738aaf055613c42218dd30eea1ddc01e87791a8e00ac2e98d110baa300c0178aaf006216bc2d585d107b207c400987bf03022ffc318803d08861ddc3ba87791a8e2b9c27882ab02461dac06687d9116623a4330840f16ae2a040218c391a32050c1be80968f7f00f43ba87770ef2351c01585d31a221754601802f155e00c42d785ab0ba20f643df87770eea0d8c1ac837d1a3201140db8c3880571ddc3ba87791a8e00ac583802b03e22b941e98b510eea1ddc64f8aaf024a004c64588b30f8201e403d8b1511d6215440a87d90ef2351c6518c0300622a845734b15807a1ddc3ba876b0b5e16943318665196a180458a8e7a99471ddc3ba85af0b4a0d8c1ac817b026a16ec20481c11a32011461c4c8b8eea1ddc64f8aaf00562b945a881f100261de46a3803d0ed6204c47486630c622ffc0a6818d18060aa40bc4b518eee1dd401e83650b5e0d8c5a84ae5805607c401e87770eea1dac1b285af06c636cc7488cb515ca198c5a8c44301062aba572c0130eee1dd447288e715ca2b9c0678c8a95cb1f5c4858d4d1d221ddc3ba87791a8e1dac2d5859d055613c436c80cb0d4a12b404d8b5083e300f43bb877503e207cc601802f155d00ae3bb87750056328c5724cb58eee1dd42d7859d0c62104c2168d2697ff16bc2ce836306a22ffa651c0c1180100ae0158c00993f16bc1b18365010500ae3bb87750b3a0d441b2811b17aa1dec3bc8c8b0bee06340158aaf1b561ddc3ba836306a201540e98c6299171ddc3ba859d06a20d9408d8bd51b66373c61ac0fd1bdd2ffe21681db17bd2fb60ed8c6297bf1ddc3ba8d27007a318c31e87770eea349c3bd8c630cb201646db4bcf91d22d5645987c096a707cc221807696a3136469b4b3d8ef21dd435f47ed955e1fb46014b1587ea102468c4b0785520aac601888f80622b9a108c88f04212b960678ae68d8b32ec36288a4955300f43bb87750b5e16ac1b1835f03420f846018bdf1a21297e2a08b5514be1ca2540c03d0eee1dd4307804116ad22963bb87751a2a229469b4a5f92461fae45987ea92370f0c01c48a58142376a447c5af0b4a01aa3cbc79716a22cf40718b068f2f1e5c5d680df19d501ae2e4806a9097092c10e48359bce39ac1678e288f2b1dec3bb81490c5e32bc3ca47efa4f619923f2c3c3006d1e6e01e87790eea33d42ea8bec8f2f038406e8bca8f2b1dd41b183591b3206f43ca8a5f00962a023cac043008a2c52086c3c3006900f61ac85a506ca1dd43bd803d01f22d4a039c91f0f2e223a01ec03d01361dec3ba859d06ca0d4408b8bcf021a34ec06f855f1afe1e6c57287750ef21dec6a182ab09e21ddc6a282f70a8204843b585af06ca0d8c07987e50f2a1f4c45580cd0b2a004c0398eb68f37) (q (ReplayFast.packedGroup 6 0x1daa689c2fb25e50aa617882a896a704945a94d118ee64c9a685c4fb25e13426094930299fb049c9804cfb8eee4a8a67bc2b525550206096808080ff04b403f4085825a0212041c12d010503e609480f8822f049c08b46798ef619e233bc77b0ced19d63bd86748ce71dec339473b8eee1cea374c7790dd11da63ba87688dcf1de437346e58ef21b92371c7790dc51b863bc86e0822b049c08a4119824e04623b3c7750ecd1d963ba87648ec71dd43b147618eea1d8239cc7770e711cde3bb87368e6b1ddc39a47338eee1cca67ac39d0bb533ae0bc884d868e2134407c909101d335e32e840b0cad214e1a3859525c2214a424c849068d32ee1a3885510a532d60989238995f17e48c548d98b72485446c41dd838e44820ebc1d7069a0772324c5fd0c91327e1b58c9e904324a44104ca3a4321fda64fc13101b5323e64786c08c6b18fc31a803c991f0a3468b4c098266490a445c1330ef21dd436082590b7222fc60488a7111e222a645c36b026217f46478c8b0721323e2fe836b02622fca48ac5fd0e7e2452645c81524c131e638a8eae827704cc09d4c63a43220a209dc22b02751ede45387b687b71dec3bc85af0b560d8c1af819707b617da629c2470496173a625c4ad07212e565ca8057152130e636586b2986b1ddc3ba85290e1130ce1b583910d6621a447ec8db11f92f660978bd8922f236c48b4bfb97f63b02536c05900b629b2614c2592469301e6008e6298073a4475884a71d3d300671e84a71c6d2ffe38a802a97f73a642538ea2842b04cc10a438d86d60e325f6c36b06d239ea3fac1410b724c343fa4bdf825e31e25eac7790eea00f469f85d517f52e663bd8777007a34e43788ce496af17e49174b5195ce219a59ec36b24c6482a3f6c77b0eea1fb258ac36b24d6482a573c8fb11b12b969098858922b1c043c3c78712292abe0998c0882af055c3c6c0050f1a2022550c1331a112a7e2dc80050f1a22fa541ca8315423a6a541ca9f15052aa66928c530c76347a550ce8f0956372254fc4a7095a372a549c283017d2a0e75484a91bb52a0640a877b0eea334c31d8cd694930dac1c88865800a2194489878091cb1bcc37b802a91af492c231488b9116118a460c80302a9192639f8648916f244c46b48a5918216e2447c6f90dea00aa438c7770292333c3778cc890bf1bbc6124837983e1bc461948158c8618f401e480b95062a7c02d8a688fff04c493747f380ae01645bb47ed989633f431d8cfa8f6b03f40328005180e1ed23ecc121054e03323eac01903d601046e947c183fe020a3dfc5710ed1035e06b809687bf09fc10f8325016d0f761ee85a907bd1dfe22685450b65198e3b98662823704ac058811a8ed7115404146d38d3e153439b46c58eee0ae434986e48a330bdc39344a589ea15d422385b2887f165441b8110881f043c28c84a50fe503d609280430a7e03d21b2c12105e6010407a408786ae0d54228808685531dbc29c86850e510846002926701c906ae249846a834f0aac27881098b2a1dfc06440db90160552044c125055613c45cc8078805736ac1b2859d06a20464015808902120f341b287750eee16bc1b18085155e0d445ea805518c6074c3bb877517aa022401585af06c60d9408483cd010a2abc02b8d2707260aa41e0835f0b56069c06d80bf00aa318c10885a506b20a0c0ac82571806323c2dd81ab093e07c61f5846c83570aa43ba877704221de46a38d330d06382c09b92ae834f1dd43bb85af06c60d94015808902120f340428aaf07820aa410885ab0b4a16741af835906a22b9c0d387c1093e005c04b8c0304ae065c75f81ab023613545ea88a500aa32ec0ac8c6283570aa41af83630056022408483cd0eea1ddc57385af06ca021455783c1034e1f0400b8c03032e08441ac85a50b56127c04b82570b3a0d441418119016d069e3bb877515ce00ac1b2859d06a2069c26381190171069e3ba87770b5e0d8c1b2802b011204241e68085155e16741af835102362f5402a805718c6349c1c98d37167a027c4528d5b1976005c14b81591805042604482a900561ddc3ba87791a8e00f41b2859d06c60d7c1a881090baa300c0d0802f00622abc57381a702362f5402a805718c6349c90383930d89069e01e82a906c60d7c0d0802b07861dd43bb802f155e07c45a880130ef2351c0188ae709e20aac6e9840f0ed6049406687d9116623a4330863103320d44085920717be0e4c689410b83b20582084c08905521ddc3ba83650b560d8c1af8e0302122b9c0858d6d01b606840d38c29180504263bb87750ef2351c2788108834f0aa40d382111d5e1ddc3ba87791a8e0d8c1af8ebf05063ac40af86cd0342042444741a784223abc70187770eea0d7c1ac82571ce608ac647410b8eee1dd41b2859d06a2033c08d8dcf186a2f52084c10b00262d44084410b85521ddc3ba87791a8e00f41b285af06c60d7c04281a10fd904263bb87750ef2351c15582a91c0635341ce802b1492292c01e876b1ada03340f883c30fb239f44598011102623a433286630c621efc3ff814d117e22dc0bc88a71222217c3fa83770c2204f2044c02b070e1ddc3ba87791a8e00f4688843f0ba613b436983b910e2239c3eb81a71a9a022457382ab019902263ba87770212323c01e87791a8e34442e986d3034e35346b6843f09da) (ReplayFast.packedGroup 6 0x54a9d0c47908b94e7e98f8850a61b04cc2dc4aa9a61a178240ac8150ef61de43ba8aa8a73b1e4c9054c5d8c7231729c9c6cb0d613abe74f84791d5d30fe61f877b0eea4e4c624539b84c22aba9ccd31706ed4e5e008813ca4db0d8c1af835906a249b495053959cd61cfc73153938c7231129c8c6330b714e3e9209256a71b1fdc9098154a7171e340aa5389a45634929c3cad7125d4e160c0815ca7071ef462dce75019927ce4f98346902b20543bd87790eea316c31c8c609d0f3a7474383a31d691fb672a85ab0b5e0f643f64c4f8b764e0c2d585af05ea0f649be8e550fdb309c3f64c4d920e39543f6c77b0eea1fb440a8c4d0c72313a9c1c59d0b5e4df4216538186ee4dfe997838ca6fb1dec3ba86548e8b07cc22182f70a82048449188e90e4e1ca433086650daa1d141a3537b8ca21da29bcc2b30dcd4dde09288ab11521e6473a8079068203329bac0830102080c01c537381f20c0c04b53718a9e0bf407c536f83f619da9b6c1d703b207dc0af536b865e04629b4c4fb09e60e5293dc65f24f618629b3c8650719177636585dca6cb166c26a5363894e0e42631cc6324114d861568292a6bf030401c4dcf86520a4a6e6cdcf1b9a0d9a9aec72526b74c7c97453598956117a931c25924c54d5e12c815ea6ab098c0aa535384d205529a8c4a110e711bc234484590e621129a7c24704394d362be8118a697099410a4301860207d41b353498e221c2c2a392daa4e710749398662a68f1b2c2f0534588f21a329a1c26324114d063658688a67f113c9754241848235fa99ec2010ced4cee359933991fa201a99bc4f909a14cd632e85dea667058c12c8154a6571c842998852a653033c01a52278956489a993c4a7071d4c962248396a59f4b3c3a8532389420e5298ac4a107354c4e22f930d873a4c0e2508398a60312841c84efd80163bf297fc49108d14bf612c821aa5f720b43c452f18846413290fd21f02794b96387870b065a1efa970c7110e120bfc39d52dd8a5e0dea96dc3050e754b0e15986e4a573108c959c3c5072d0a661bb931902790a5614c834b05294abe0b58154a557123423552a991c622aa951c6a10b9d149628f85250b654a06387873b06921da293dc8d117c549be5ed8376a4d721ac1c85267831609dc0af526384424822930c00b0f09492e2248676a48721ac1c7523b8cbe177a91cc1cf030e0572916c2651c51489e13480aca42b0aac429504d877a0e5a760c3c1072d350e0b28d429d7300249324eb784d2482a758d24908c53ab63f883469d4b0f041cc4bf397e60e3a74cc22b028139ee27b86e49ce700440048f0c9c5308ac9044e178d6617640aa4df387460e3a6f7c6b30d5e37a63b6831916521d426edc0cf007137661d6838e9b9709646e4c16302bd36ee0c0814a9b6f1b2c3454929925216e26d9c38f1b3f483c22f4d998156365e3e587889b2b49946c9c82f2411360e237845e9aff0b4c10e4d7d855e0a4a6bcc8ab11c60ee26bac505012d35be3ac86529adb073c0be815c9ad708840a54d6988f20dd26b3c06900a1359611082129ab70e741c74d55874a0e3a6a7c4a7095641326a6c449040a4baa6a3c163027935160b98d43801204f269fc4a108160e6a66bc1c319ad34ee22f9241241134e61ce840b072d34de0e1865d0cad34d603480070f0a1eb40284d33a45a0502697c28302c1349e141821e9a4b003409e4d219172347e47b86b29a3311e422f4b43819e024a594c8b11261297e41187909253494c22f491da4320e3a489c45f24aa0dea488c5d70c31242633088fb95ae22aa477c6b508c61cf428387108feb04bc3fa440f823e103a476c12125b91f5622087d4834f048c0d348e78242297a46dc2ef1685234e3b79322919f1dc46a748cd82424a02119c23300551f6627587d880e30bc403845198ede1462459c7711651229e3bc92fe91470ad495448558ef24aca1bac36906e90dee1b4837a8db71dc436d46d98ee21b62079c12101e51d3e3b6874e8ea31db43a8474b8eda1d2a3a6c76d0e990de61b4837886ef0da41bb46d78ee21b5a391c76f0e4504f6097813c871f0dac1c74141825e050209fc12f027d01ee092807a80ef049403b46658ee61992066c1230199031e09180c68193048c06440c582460312065c12301951c963b787248e531dbc39447278ede1c9a330c7730cc120f642a883c903f215440f48739166228a423c8b310e51fc645987f0800b211c0024831908e20c23e7c8470f9d1ea642387a88fc7229c3f147cd914e1f323d7c8a70f5d1e9e45387a6915b239c456488191ce220243cc8e710f1208e47388229037239c40d489b9212226a448c909112121be484886e9083242442048a1923a228243bc91d10ed227e494889e918b236c47747e191b61f82461c8fb11a51eb647d87ac917f244c46247a192261e8245ac91111d922be48888c28bff233c2ff48ad919a17fa2dcc8bf0b71165645a8594915722bc2ca48a9915a1652428c8ab0b29213e4548594868f21441a34791909e0d1a002c79100091e063c0800488bf0db422f446386da118a087c11f021d01e609280789a2f04cc91342138266084a0aac13102a90546098815082a704c40a9439186d60e42088c11f022132be2fe8cae823715e408d47bf8eea1efa369c7770da534563bc92c28f8304b43e0476b825a)))) (q (q (ReplayFast.packedGroup 6 0x17e43bd87790eee3974722865f0d9600f451a8d41117248bc92788bf2492321c2ee85db08c6085c356925a90e30db42df85c11cba38c46fe8479025e493241ac35f0eee1dd42d2859d06b20d44922852a88c30e643538cf487b70d7c2d2859d0a561de43ba86c104b21afc25085070eee1c2c23082c307b6491c75f8ddf1b823694401c0fd01d64b3405643db87b6491a3dbc131100648f21edc7790eea0a1c360435f87b618c41af85af0b3a10b461a83db0c62488432047958e2a397236ac7b700c90f6e1af83eb0f2a0d7c1ed8c350ef21dd42d5859d06b20d4423682dd1caa109c6f684d927561b0441a81590466393473586d51b1a21c42df83f51c611e561af83e507b630d43bb87750b3a0d641a8811705ba2a0441a8dab1cd6379c6e380fd0f2920d63bd8775106a3afc9d586551ca92a0654083db0b3a0d7c1f285ab09b211b25d6cba3171602845614a8198be39523f6d22306f51e565d28bab081f1bbc5d6435f986a0d641a882dd24b230d420787790eea0d8c1af835906a239547358835043e096432092210d7e3afc71b84a119164a82320c2331c9a395432087ed007a16f432f8e44881f103c3ca835124b20d8c0ec47ed9cd619045ff8e5c881f496472a43db986a0d8c1ac8351081e496416e83db106a076472a8795950230fa1edc3db081f026c61a845904661dec3bb85af0b4a16741b1835906a207c426387ed05b20f9c1f5883525c6046404192f301f21e542078bef0b9a08cc5f785c1106a0d641a882d90ef61ddc64e8cef19ca481464d86ef1d0d103e60d8c25161a307c5b1853d0aba1bbc06f831f081d327641a835906a20b64119877717de32742e08eab1d2e39fc90283a319353276308860f199d326e41a835906a20b64119877b0eee3304662921b1979313e2498468989b00646e947ed898e30d41ac83510fda0a0c613c2dd043d1fb63bd85af27564b8a1edcc350b5e16741b1835906a2496498381d902320b7410e821f184e0a0c0598c4f189a1fb41ed8083006617b401a47ed86c60d4492c81d924b21fb2626d2590b5e16ac2e0814707b200e46264c4f86b212442358d090125309e234808d01713066390885298071a9c60c4bf984ca34825fac6a50e9d2fbe7268dfd035236325f6c18100712fae1198e4c97ab00441bd4b9982ce054a36ac6d51c890a6600882988dab1b547354aada71e084a541d26902a5241e3c988ca91cb09643cdc22104351b5636a879b111e2f5236ac77b0ef21ddc36a888f0dde33bc67985d517d51b563bb8b990daa17545fc86f117cd1b563bc87771a7a1bc46734641a72a395217ad22306f108ce3bc87770eea16bc2d582f5155a4c442dd83d911ca08cc5f68c271c8a398c3658d0d0dda343a119c8e5263a16ac2d782f5262216ec1ec8aad0cfa16942ce890704663ad461a849f09a2300c7578cfe846708cc61a8e6a8c6b4e1c3304233920e2fb4472864126224eac0a685ab0b5e0bd42dd83d9155a19f43bd87790eea16942ce849f09a208cc67f8d051a06340454185630d961b5431985d501361d2c5f7892d02b2210464d831904dd08ce2ce88e50b564c4426885a505ea2ab433e849f0b764c744838bf517da18d42058641275616bc1ec877908f23aa411986cb1a0e2a0c3568c9d05060e347378869105a4ac25fac5ab0b5e0f6433e87790b4a3a747488e9b186a1b2c24f93a91d1d241e472864126224eac98e85bb155a19f417a877b0ef21dd42d585a50b3a241c7438c35093e13446278e911d1e3a6c23c86cb1a5634c469485d70d5a2fd46558181240d313e17a8aad262216ec98e88e517da18d47438c350cfa102c1d18c031d3e3abc5fdcd9f072118d62d585af07b2309c92c867d0b5616942ce8e6b186a127c26886351d462fec62746358b3a16ac2688635180e33e2472d3110b760bd461388e524b24eb2472c64126224eac75f835906a2491c16c8bed0b5616bc17a85bb07b21ddc3ba8da111ca331c3768cc49b43102c320931127563afc923931d1cf23a741c688632456488c70783ef06ee003c6d04e0f955a4c743bd87770c5e068c2e38e0f00223a629d6cbed275a17f472a53ad8c824eac75f92471cd54eae1b1835103a54ea623c8d02a56316742d584d10ef21ddc3ba8e8f07463aa43658d0d1a0e340c68786850d5a4822627c47919fd2fb62e3931d05ea4c442dd877b0eee4ea431783ef25622fb46fe8c27189d4ea61b18359036d4df60b180368d5f1b2c357531d85ea38c2988c64118be0d8c1a881d8a5630d8c1af835906a2004400792b0a53f0ddc630d3190281317e3bd877518b3109c3294c4f825e4c42320caad26fa395432087770eea0d8c1af835906a2313c2fe8e631cd64c74385929f08c23afc9504c4f989e190417a93a91c620da409787790eea16e49298e6324421afc71e881589423462320c2f51c624df43208e548feb1ff409e46418cfa16ec17a87790eee1dd42d585a50fea17f47358e450e1214a4365849f1c7a11e4698864118b11fd61b493a9025e2f8c91788af11fa1fd440a86cb24da05840ae825902c61ac431d85dc902b16ec72247f58b76391435287790eea1b2c40a8c61272a1ddc3bc8c5f275200441b4867d05ea1dec3ba85ab0b4a1c2429483e5093e18bc62c81a30d0a1fd29d4c5c71bf94e9e23c8928a74b245c38053a3838e) (q (ReplayFast.packedGroup 6 0x1d741469059022e25f402b809f0041255e7478e1b1a624e146dd89571ada074412882e0a42304cc70d85c1228a45042e6913f0746171c8a385cb22963a3c75f80010b6e068c0a28f9707ea0ddc743885910b6102c47b88c30c36186438a865d229e194c39e875502be453412c9392a40f13dc37052058f3e008a762c4a908bd3afe0999013228245242098e1b0b8e17042e69147228a44fc1d18e871d6b0fd47cb4eb185120582757c4490ce51b5636a88dc9d23263474889749d533aa4755c2b102bd3aa6019876b17d93a8e39a873b0b2e151c3b487109d3f0f8c1cc4e9d866615fc08c4e9b88de025a74cc5470e713a5e196876692af36ec15688d8849b09340a549439286255c4d04e918d022642747c13302624472743c00127013a0e0fc80829cff0e8c1bb4d0f88f2343a73ec5710e0e1d9273cc3311bf939de2bd8e6f865a1d92736c6531cd7196c731c1fb25d539761cb839b0eff15b43bf4e558af24daa726d39f0e4939163d0885906f128a65148db69c7b0ecc1bb4e3789e61362718c0690045387e22986789473140437447a99c3604cc09885c70b82173488e815f02c606040999145227e3c4c1d9914720263e5c00083f500d20ddc3d480229423133c05d4a0983da4b124dbc9cb141226dc3078a10939728e4308860d139528e64e186131471386e097813321c5383e36086c709ee1ba2706c57b0ecd1ea63d488609c171e7c3d8484190823872701c3a506ed37f62bd937a9bdb0aec05b4de78d96377e68085e09b8f13042364dc187460de26d5c52908d9333e66780aa9b4b21340bb4da1831a05723bfc4f50efd363615985c30dd1255e00b89569a9b100c1df83669a7f0cac05a8579022d205e41088169a7b07f417d82e086c7049c09583629a6304bc6fc81331c4a34a6094812b2535343e687837a9a43172c24f4d0fa4aa495a686c39d0075341e25492249a0b04a4095809281b70dac06d4d038892193c0fd86789a0321ac4644cff8b6e16d4003878099fb114c3394cf98af2045267ac0ad0722333e3e7886c998f1d5435f4cc58caa196c6a6815c997b0c942b98116993b484c90c838f0d56055264dc13104c24e2a647c2b3191716ec3744c838d764b0a61fc60f187d31e627b86e698cf13cc23284d498bf16242c785910de20c4c9ae4c5d899211a242ac2bd10a9315696c81ae988f0a9434086d6987f07b43304c358aee0cb435e8764984b0c243168738920f05ac2f0890702a9302e9758c078b7a1cea600c4cf07352ffe2bc8cfc97fb14143744bef81b20f4401a4beb8a5211aa5f0c5450a9611aa180c7b32596019469f80ac8317062c13c815e805700ac1804525805614923bfc02b0efd129601584a4972300ac97748a38056228a2d9c02b25e90d9e01585b285c300ac1b342df85be0d241704b6b81fa09945c84b598d5a118a5a0c46117912c3e06f8b3a9503311c62486ef188528a692988f0937f00441bc9319027d23660c0815e91af15ac18f92f891830c7c3a8488f8f9602923bbc77706f5222e45c88bf2475217e5a08bb501ba332241acc1b161e03745b247ed95d62dac0708b6281e71fac07947958c1a183c60543db87b6320a3bdc1630bc11de645f88f70bc2372c3594777825e4c3a3bac131118119060b5815281b704c4256826901b516be5ac8be1013e2b322d5c2612411169698b83788b3b1b2c32f8a3688c333a406e8b4e87b7183c6074363850602da1afc01106ed0d6696f88a886a32364324423388f20de20a4d22f007b20b4904402b80560d641b18233037900ae01e836d06be08cc3bd87770eea16ac2ce802b18be194c32a8e3708164eac726814909a2301c1c8921906a2141c3848e6b0bf622e451689bf0c1e28a21a8c02b18be38dc3ba877b0ca6102c1af8655275605246039225007900ae0158e5482931de43ba85ab0b3a323a015c02b007b0d7c71e402b829208cc01585cb17dd00ae5f58149007a00ac32f835f04662fbc3bb877b0b5616942e6849f24a234b201ec3db17d600ac37586310c82197c01e86ef0bf21de43ba86bf09420d44758888e86a31de43ba86bf09423afc908836d11ad00ae1ed8beb1c8a16f43ca83db00561cfc2d28e450b7a16ac1af85bf093e17041b6814917d617e43bd877706a23b147418e0d08f204bc0088d2d17c618443f6435197d617e41ed836d0eea1de435f84a111161b0412c8e450b8216f41a88e0b1cee04bc75f88a5150249b49ce435197d617e41ed836d0eea1de435f84a1111617042df835118ce4e9c73643519d7e49b41a893ab00561dec3bb8c5d18a90d460a481a324da2fac318836306a2076c1f38bfc82930f6c5f5835f10be20d42308beb10be20d40a482330b5e16942df840897bb230c30c4a819c3616f470f488f86da1de43ba86c104b21afc25087150de2302473b85cb18ce48ba42fc5a507b61bac1af859d0a561bac119877706c60d641a882dd037a20dc447885e906b00f4306802a88c300f432f85f90ef21ddc2308e9f0b92172c1b68e7d1c0600440978be32456488c0a08bdd06f5118601e802b0cbe31e21edc7750eee0f6c3848e6a87b720d41ed850717d60d7c3bb87750b4a1674295870b08c238f2438c65f138911862fc836d1cc621c42de85cb1c8a37f432f812f007a22e491788bf2492118c2508461180121c62fc887106da) (ReplayFast.packedGroup 6 0x110c3268b3693ef04b40938a67088610dc5d3864b173d0cee093812902562acc06f8ac2858f0ce419b833b0a261434093811d025216c41b084f106b222c42e8890d11d24bac36b87150cc22e9c06f8b3684db1bac2cf834f106e1d9c31887650d4a169c1ab8739025a049c08e85b106c204ac13692eb18060b1c5d28a9719d22b646738ce50ede0bdc15584f103e6110c4fb87db197603fc06442c7825a049c08e82c7059a2a0406e8bc7179229bc58b8bc4980704b408e812902562cd45a78b4d14ba2adc5a582c7059a2c5e3b782ab09e207cc2218cbb13ef243c47586d70e2a1982136c6eb0b3e0d3c41b87650d4a1d9c2d383570e72049c09485d113ee0b3c16382cd180609b4485cb4d01ba2f1a136ca810d4a04b408e81290ee20aac27886d91206242c487883f15ae32ec74a835926ee03742b48565020229745a28b4904da079432886bd162d4dde318812d024e29bc6d181e5178a19345bb4e958c6204b40938e9501ba29bc6d18437178a192c5dd4e958c6204b40948a5d1b4610dc5a5864b1689300e2d383570dd61ce40938129158e2d3c38d8e48958f03742a08bc89503049c094812b158e037455b43598ee20aac27883590db127de318812d024e0474094812b174a2a5c6748b3515b2339c3b78541055613c436c890b121a2b5c6d18ce50c9633442b48437116120de2d383570dd61ce40968127025216c41b0812b0f2e1db49e093bf174a2a5c6748b3515b215ac2a093c513ee07ac0f981ef03ca20dc6728be715024cf497585f10be6193c6738cbf19a213c400c844100ae4dda4fbc129166a169c1ab86eb0e7233a42a082f7024e2e942b5831f02562b640968a970eda04742d8836127920d1c65d8933121e1d4c35293cb19ca4bac2e889f719ce17bc65f844109de214a4fbc129166a169c1ab86eb0e7233a42a086ed024e2e942b5812b15b204b454b89f70eda34c408e86a709e2338445886db088210dc38a8cbf180633441c98e94a797047465d88eb02562b640968a970b5a0d742218da310a6174427886e719cd4f260938ba50ad60c7c0958ad9025a2a5c3b685ad06ba0474153829d05560a8c5f38c9319ce31a49e38ce508864f2437393af0d4a1aec66c875319c2137c59453c98ba217d43318cbf11d213bc45853c78b620d842f892eaa78b169c1ab86eb0e72049c094879727824efc2d883610c6219dc672863b15020d841a781d8a78701e43cc87909d5b027414e8ead02214f0609381290df21bc45a053bf824e04a43778b0f961e2eaa9dec28504360a143aa86c10572057c34b82850eaa1b0494184f70bd61ba29ddd3ad10da0e329dccbed06cd3a7e9d58e9ea76f15b426953b58246047c25480a6a7671f7c0734bf386d60e8c5f953b189d219fc36b53af85721a6437453ad826200129d5c399088e0e6a9d4c6090d194e9e07e80a4a7434a8428a92c0a73b1cac3875395917e1fda9c9c3c30731380e0058e02a71f11bc04c53878afe1d929c0c2d50502087a93bd25724ee1bfa3bbc3690eed4dee2a88732a6bb22ec5738646a49b0db492647838f062212992c1a91a494c763aa8652a63304b40958034a4f717e493d4ebf88f23afc9d0531184ae0252987c5b10b4e16fc2dd8408a5f749741c65269a4d204f297cc16505314bd6130920aa53f004494f52ef819239d470e52e385ee1c92962d2fb04290bd617a8862a57711bc04a52b188963a0a41ec2b51079255e1d986cb06f2255c2f052a18a2a118a94dc3cd072d1f06019803908aa1f02936c21b037f0be410f41bb83760d540df525b86b60d4c15692bb0295496601c803309ea11541b3525588260e8c1c64da383e6110c33144db855613c40658da300f1135e26d859909ad494627a84d0a49f015418d8110a48f0abc0fb8159033d491615586d6a44b15fc08b4eb5a44a087c94983250232130c75a5225865634fc910c1191d6b15cc2364e8f8a2a495a70dc16102be086c10f832303ee0ad412282e097db13ec27983988f5312fc1cd41b58d8e1b0425c86e8836706d40d982e082eb04cc70d85c70b9a451c89f8eb50266386c2e6913f0b8245142e5914b1d1e05d43d4815d02be0ca40009225073a0ecc1cc8f1324422fb41bd82b1016611e414984c5228548960998e1b0b9a44fc2e091450b8e451c74781750f5205740e180010b6e0ddc42c88b724420e6c2058647084e4522910c85d2492216447b81331c36173489f85c1228a172c8a58e8f02ea1ea40af8259094230e48a684c51a32450a90dc4792423117c75fd25506f1389e18286d292af4c5c46447a982661ea48a48e1b1d1e06047898183228a058c00085c70b9a451c89f83b32476232498b921a8f53255c0ba87a9084e195a4abce8f02ea386c4ab817d0306171c4d9c67b264a4baa4bec397073613d41f149579d1e05d470d815d03f6255c327839712fa171c33d497d8b82386a4abce8f02ea057470d85c103f6340c70f8396907b0ab40af47a99d1e05643d44175826645047138e231c3604bc8098ebf0b96171c2e085cd2296451c8a2913f074648444ab8f1307ba26cc910885910ba486445f88c5071a1044206897d0bc2176c0ba860f0d0e1a2423d847d05da08c441e859492fb04cc36486cb12fa4532910c1330002486e75a837692fb3a3c0999013000248643d0838d071e128435f86c30ebe))) (q (ReplayFast.packedGroup 6 0x24cc492874f0d4a1b9433e8691130d4ec62d6835d26ef1adc98cc6e71d8f16f43724d4b824e04a4186831317262d366fe879684db049c12480dd025a29bc1748a81023a04a41368b5f002e07bc1538b4d0f2e352c5e28773088620841868b931bfa2f1c2ea8dd3054e07bc00b812702520d5c1b080410fda03340e087d7026a20445834821854e20826a5c12d024e29bc08e85b106c219dc325889717762ddc21b87f3061e352c9e14b4d95020a9c096812701ba29bc174811d0eda0c4c410426d824e092406e812d14de2a0403a811d02520d5c2d38b4d04da0cdc14e82ab05462e4c5e38b83278e2f142218dfd0f2e1d1c35286bb1782158c3a7893111622b1c74ac6930e751d1e093812901ba37f43cb812d14de110c17485ad06ba047436286e725862b1c5e4870d0ba219f476387251242248c56b88b10e8e368a6fec5ad06ba1ae437385bd258509b612480dd024e01d4094826d061e0c341898b7717261e5c0ac8b29180e37f438ec59f069e1c726fec7551ccd301e1b0834f03a92ca60ac835d06ae169c1b0873b0b7a301a44bc5b106c2193433b426d849203745a6812d024e29bc03a811d02520d5c2d885a706c209b40f281f316ee2f1433b8ce10c62193c3268baf17761e5c38884410ace1ce43a88ac7165109b612480dd169a04b40938a6f05d22a0403a85ad023a32ec70e89251cea2d3c5d7826d1706225c5e388550cfa1a4c56389878e4a2f2244bc24901ba049c1368b83150204b4537811d169a0ba470e8e75068e2d3c5d78ce1178a1fac65d8897124a261c69883570b4e37f439d867d0d3e2efc29d8e7084db047412480dd169a0ba470e8e75150209b40664e71819a03d4241801524dd37f612482e901ba01d4093812906ae0d845638bc90a321c94340860f170632c43f64ce18b620d842f992ea969f00640664b4d824e1dcc3b88bc5278e2f1a136c127049203741ab85b10b4e0d8413687730ede2f146058bc884db092409380dd150204b45378019175e004c11082e90b5a047409485b1068e1fac07a885f04da2efc1be89038bda0f8a136c12902564aea124c12906ae169c095826d169e1cec12486930d220252410c01703de27ca124c5a706ae04a41368b4f0e76049c57f8311150216c41b08b4d0db24bac5a5890310420b9c17282c516222c8c6708b0b0baa39c412481c099c30d5c1b08cb0904304a40968a5d088607cc27882ab0ee219f40938aff0b3e04741a78cbb10920d1c487882116aa1b6c92285d30baa1a9459f8b0b0ed23a54670805500ae2c7c6fe8b4499c318c4093812915fe047475681cb164e338458f4e95825204b452e812715fe16b42d885690aca04145a28b4900f20e4c728c01307c133861ae836102b2301e2e58198920704a41368b4f0b4e0d5c44ec7110e711d367288e410cbe392236cc5a706ae301a136c12702522bfc1888a8105d609b45a682ab09e21b64389870e8e3f040406446d98ede04a40968a5d024e2bfc03a859f023a16c41b0834f1d7a1b643b287970ad61c7c2e892eb169607cc32f92ce8e3f049c0948aff0ad61dbc0968a5d023a1d345a581f3088632ec429890f0e3e1b6a3a6c12702522bfc2b5876f025a297408e85b106c219dc3188751125a24c449992df19761b6c0f2871f163e22c4327843716891b663b78129025a297403a8127023a16c4352889d0ba21b64481890f124e32ec0f581e503e62c4458f8b4b267a1934318874d0f2d227635280751d7a1dbc094812d14ba16b4093811d0b62169c1b092eb1d662d2c32f81f30ba61754306860f19762cfc585885f162224cc487874d0dae4ec462387970cfa2d1c5918cf706fa127c10f86bd08d909b6175876f0e26049c0948aff062204b452e8a8100ea16b41ae811d0b620d84136870d0f2e3af444e92eb0dce1ba47598b4b0d4a19f432f81f30e9a24ac499931f19761c94151853916462eb634c8b46913b01d4094812d14ba226c6bd8019002e2cfc2fa8b0a913704b409593190bea00ca41bc03b002e35ea136c7130b3e0d3c136871d8e1e1d92136c12702522bfc540812b0d721adc59380bd013a371203ac59f024e04a41a7812b0dd620dc3b2826d0d721adc05e80750e3a2a0444d80dd16922c9c0518dc49137049c09580bd17262f040508dc48e3b049c09580bd0b4e0d5c3758739025a047409485b106c22e9454b8ce9166a2b646708c930ede150417b80a309ca159414e83171ba21c546eb86dd25d633940f9844310a501d6375859f069e1d9435287670b4e0d5c39c8127023a04ac28685150a260b1c19d8b0f0ede01d406f89f7175a2e8c27287199152226c25740758ede049c09580bd025a04740948af314b22c94599809d053a0c5c27284af1ba2227444c871d0fb62124427807501950b1e09381290e3109b641b85a706ae1bac39c8127025209b4163871981c6038437a8b04858f1bac2cf834f0eca1a943b3812d02522c5c163871913ee037c52c8443086e2cdc3258b2e8e330cec27882ab0b4e0d5c3758739161e1dbc289850d025a047409485b106c20d6445885d1121a4bac36b871910a62acc06f8a5903e62cda559c12d024e299c0f98ba6858f169c1ab86eb0e722c3c19d859f069e1d9c31887650d4a2acc1634b17824e04a45d480df16712c3e0938129161d2ace096812913ee037c18d8a591632) (q (ReplayFast.packedGroup 6 0x49c0a883570b62169c1b087730ede2e9c6058baa8d9f049c0a8812915e6092419d85ad06ba13ac27284ef17422e8c5cd93b10f2e09b455986cd0d9e1b9c37493af0d761a445be8b8b161e0bc4151831911991b3e1368ab3024e2e9c1ac812d14ce0d841a785d10bea2d6c00b82a700f61ef45aa880f11d205e4331814d0c6218ec0ea8b728d9b049c0968a6702522bcc2d885a700864cb45ce426d8b620d841364359824e04b453385b106c2110c2208ba7173609b62f792ea839b0924093812902a22bcc29a812d14ce0cec08e85b106c222c44288595124649fc96887db039a2e9c97593c70bde2d6c5cd82a7169d07361248127025205445798535067601d42d6835d06ae169c0e6867d0e761ba458781c18a32183c3f6835706c217040e041cd824e04b4533812915e625ec69883570b4e4b8c5d5873b0d221a4c5d08b7d05460bbc5a78e7082a307342d38357113a0d6409681290492037c52c826d166e110c0f98127039a1e5c3b681510abe0cec03a811d161e1c342998ebd1d86197c75986cd162e0aac278885311621c8448686da8d9b04b40948a59113635ec00c8017165617d45844359825a04a412480df14b209b459b844303e6049c0e687970eda05442af833b00ea16b41ae811d06ae169c3188751125e24c456b86630ba21c4439c8b0f0a6622c42788b170dd219f4495931f1262047409485330e4a22c417884eb16421a64598426d824e04a40e687970eda0544096824901be29642af833b00ea16c41b0812b0cee4bac31885d10db21d44587870d125a24c449985331d7a4b7c1368b17278e17bc41b8b0884db04b40948a59023a0aac27886db11621c8421b8cbb165e07943278b18839b054409681290492037c52c855f00ea16b41ae811d0b620d840e68b370cee4bac44b864b0db22c64597871d161e079402a84371b6a36fc3b787550b7a36f43728db9162e1b343678c18839b0544094824901be0cec03a85ad06ba049c095826d06b2073458b8dfd27622c9405e809d1bba1d5498c41cd8c6204b409480df14b22c6402a844303e61dcc4b4855f067634c408e84f10e3a22c44278595104a23a41c587c3039a198c92780790baa02740aa80150f190d6612480df02a2167c1a7835884db054412480df0b3e0d3c13683598ed21a9438f8b170e3a092419d84f1055604b409480df14b2110c0f9877302a2157c08e83570b4e0d841ac8853116217544868b090dae19f439d8b0f16260bc46588b208e3f167c1a78769025a04a406f8a59088607cc3b9855f06760d74093811d06ae169c1b0812b1bfa4ec459280bd1666027414e8dd109ca375432f8dcd0dba1cec6eb932b161d09b6096812901be296422187730abe0cec08e86310ca22cbc02b871d04da2c5c6fe93b1164a2ccc04e84e5087d09b6278826c8e3b04a41ab85a70a6614bc59d8b3108c31a6c39d426d825a04a452c844303e61dcc2d6811d0b6222c4427859511d221f43e18663083a01e42e885d3070e004c1f08b2a82a304b4094824901be29644b4833b00ea34c40938339063e040c07f831b062e1e5c58c8b25112e37f459b8b170886136c00b801524ca2c244048b2902b205446038e210eaa1c72124c127025209245d28b5319ca09b418f831b0f2e225c621426d8252092459a8127174a16c41b08b5319ca19dc97586d908c20bdc2a0863102562b641368ce709e20aac38f812d152e01d408e8bc70f2e15ac3a88931126622c465d843703ca33443278c42978f16c41b08677025a2a5c0938ba5023a225c3258c4319a207942b4843710a523062b588c096a704ac1248ad904da339c27882ab0e3e04a459a812d152e049c5d2811d06ae169c1b081f30886069c230873b16a6041c17782f301de31a460f8dd3002e32c45f34b5382562b640968a97024e2e9408180ff06360c5c26d8c43192616f40098017248e2f9a083c107088607cc429834701e22d5465c8b5301fa0322083c1f3020d069e0f984f105560bdc0d38107820e040497747d9997203220d3c2f70a82110c0f984f10556214c07f81a684db1c7c124812b15b204a459a812d152e049c5d280750b5a0d7408e83570b4e3a5413682a7053a0a8c5f38c9318d24f1c6fe8ce50f2e110c2b587d90e761b9442a84610d4a32fc2a084ef11ad1f660958ad902522cd40938ba5023a19f434c869319b2118429d84eb1c991c7e1248127174a04a41ab85b10b4e0d843b9876f19ca302c230426d84924f2474a826d02562b640948b35025a2a5c0938ba500ea16b41ae811d06ae169c1b0834725d2387465c93c5263e203c65f871f17ce005c3ec8cd9178e1cec37484610ba217bc2a0851902f6339409a860f0382307a38fc24927923a54136812d152e01d49e3871f088633929e4c127174a04a418f83170f2e37f46494e958252092459a8127174a0d5c2d382ef05ee31a474a84608e3f04ac56c8129166a04b454b8127174a16b408e834725d232e498f93c5197e21545e38cd90a7613ac38f8852a78b32e42778b4e978f19f434884610a821c92136c12d152e07bc0f98be7278e3392124c075025a049c08e81291502092406e82e914de09b42c1858f0b1213ac27284ef09e22efc5e08baf178e352c9d88797130e4f0c65d81ef03e62d7c6708bc4a78716b409382a705462d7c5c1869910a9261e2d6835d024e) (ReplayFast.packedGroup 6 0x242a38ecde3024e04a46498b8b01be2c9236cc22b24e2117a369c6cb0ef11a7e03a86290e1d198e0f78cea88c307cc330440f83e6110c484424989e248520e6c73f0d69070610e86d308d501d603a8de2837322dc322415182a21bd43788bca82a3103c5d240f381e60d1a03ac5ad06ba04b4093811d02520d5c2d3812b00ea09240a880e301c22ac452a81b916021dcc0f984430382073431884610f2e1c4418987390ea22c14495892f124e14cc175931f15ae213c392866309e219f42e886e9160511860e68631038204a4124815101c604b409380e114aa06e458084430ee604741ab85a704da1a7c6d188e908c222c234fc24902a2038c070826d039a0704094812d024e29540dc8b01088607cc3b9812b156201d42d6835d023a0d5c2d383610ba21a7c35287550e723af4582853305d6183c42888a911621fb498f92df0e4a19f43748b0305561754623834715d22bbc186814319ee2bc414281988d3f17441368129024e04ac55885ad06ba0d5c2d386e716060aac2e98af50d3e1b64230c5330a5e2c142308afa8db309b4094812d024e2954221877302562ac408e86cd98b622a234fc129025a049c52a84430ee604ac55889631a6216b408e83570b62169c009801507c649942e4873b160a14cc17585b910a2180c98f8726839b0704094824902a2038c096812701c229540dc8b01088607cc3b9812b156201d41ab85a7039a1cec582853305d61a7c3cb870d06263af4761865f1d661b3427784f115ea17a458146cd824e04ac0948ab10b5a04744278853124e0a74155874f15e22c0c35292c28d3f169c1ab873b0b3e0d3c1acc70f0ecd09b6094812702562ac427284f115fa4ec458141cd838204a4124815101c604b409380e114aa06e4580844303e61dcc0958ab100ea047433e81cd160a14cc1758725124622c427584e509e22bec57e8b030d324ec457787970546317a0e6c67d038204a4124815101c604b409380e114aa06e458084430ee604ac558811d039a1a4c34f8b0315f60aac278852f11524b7c36d85d10e990736094812b0d3602520e0c2490252049c095859f06ae169c1a7855d0f2e07043b3870f0e761a6c34e8094838304a4124815101c2038c09383570b4e070417582e5160a2bbc34e873a8383054412480e301c2049c094855d0f2e156c57c865115da0c3c318812b1562156457e93b116060aac2c1812d14aa06e4580844303e61dcc2d6811d0b6249f41a385d10ba632e457a839307c2004c06641b98492054407080e3024e04a42d883610cee06e42ae855b0f2e192c57c41b98492054407180e1038206e409381290b620d8433b92eb0db22c1417585330ede04b452a812b156201d42d6835d023a22c42ca89230fb61c9433e81cd15ea00641368b03278e1b9401d8d7b0eaa1c32136c127025604a455882ab019907360e08127025204b452a812b156209b46708b0315d20aac00b80cc8383049c0958129156213bc2788af504da2c0a0dcc151024e092407180e1025216c41b0867725d61b6458282eb0ede18c40968a5502562ac403a811d0b0a10dc2208af915ea0d64327826d0f2e2bb4581831303ca0aac9674151849201d40968127023a04a41ab85b10b4e0d8419d815115e6299c38e81cd162e0aac0dc8585088610dc5d38b9f0cee0d643278c0b0c621e5c5b98b0f063a079417b92ce8373092419d81cd162e13c4155871d024e04a40a88af30a6a04b4533811d03721e5c2ae85950fb607045a7871f1736005c6708b5a8383092419d81cd162e13c408e81270252054457985350e3a06e43cb855d116223a449189310b2a0aac0968a6712f601d469883570b4e2e9c38f801524ca1b340e086310e221d443a58739066a1b2c3928b0e8d9b4e446d141c1824e04b40a88a6704920cec0948af3039a2c5c278871d0a6a04740dc87970aba2e9c458807506ae169c44e812702521e5c587870d0e8a197c76141b984920cec0e68b1709e20aac38e8127025205445798535025a299c4bd80751a62167c08e83570b62169c1b0834f037222c42ca890d1246070433b8769174e1a9438f86d7002a19f439d8b0f0a32180c54f41c18e3a092419d81cd162e13c4093812902a22bcc29a811d037216543ed87c311622434155812d14ce16c41b08721173e070497588970ba21b645b986db161e079402c867f169e01dc5d086cd1735070609381510e422e7c318871d04920cec0e68b1709e204a45798535023a06e42ca87db109e21f4155812d14ce16b42d881c1169e1c7c5cd801307c20e1c20b47218e3a092419d81cd162e13c4093812902a22bcc29a811d037216543ed82ab025a299c2d685b106b207045a78b9b0e3e004c21383e08e3f1f6c06641b98492073458b8127025205445798535067601d41ab85a706c21564288855b17462e7c1ac8ba70e3e1c84213880f0e723af47598b0f0c1e17543f68b5b028a06e2407c7550b5a167c1ab85a709a21c3c230846a8e4313c4093859f06ae169c1a787690ece1a94387873b0cfa1a6c922931b17411c7e0a881270492156c5cf83590b3e0d5c2d3834f03821d9c2de86cf8e761c3a0e0c5d102a2049c5d3824902522bcc29a812d14ce01d431886d91b462c3c470931f03810d662d883610c9619da0e6c71d024e0544124812906b21b3c0e685590aba2e8c9d887968e3b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c07a8727124a32ec153829d05562c2c59387210be2363207acde30b3e049c094834f0dd61bc4077c7970c961d9a036cde300ea1804093806d1502037407a82f701de0cdc1668d4b0e4213c4174874b158e146448f8e75019a378c03680dd024e04b45378a8101ea0bdc077833700ea180416682e9158e1d2c28c8923278a2ebc4908ad7061e2ddc1868b930026005c5af92470ba217cc688882485d3378c0368a8101ba03d417b80ef1a961c840938129061e2ddc1868b93025a29bc17480750c020cfc412844306861fb43168bb5008614fc1b288e910f60fea1b2c12d024e29bc2218361069e199423085d50c622d7c0eac15903a90d0e2218041035e207496c8b5511c201ec3328013002e17449238b5e867f049c0968a6f0c462ed40218d8a85ef04b40938de300da037453780750ee61dbc4128bc90c462ed40218d4881eb04b40938de300da037453780750b3e04a41a781eb03ca07cc3f68b77104a189407a81518c9a0d6207ac12d024e378c03680dd14de07cc4128075025207ac3f68627176a1894563874b05d218040a8851912461fac07a40ef824e378c03680dd05d22a0408e812906ae169c07785830b12139427584f109de2f045df8721175e4ec49e187971976261c37593c10d221cda077c1271bc601b406e8a8100ea180409480ef053a0aac1518b930e422e0c6fe8797020e1d2c563870d278214644918919124e0bdc2b18bc10d761d343a3882485ef04b40938de300da0374537811d1162110c3a788250d4a1d32083c3570b4e1a4c078c7110e6d03be09681271bc601b406e8a6f05d22a0403a86010b5a047409485b10f2232ec974834710f22b5c492927f19724f145d780f1104203bc0838853158e14fc29d885f019a2efc311801306fa20941f185d10fdd041e6f1806d01ba049c5af8baf025a29bc17480750c0216c41b08581020e198441285f30cf20bdc3a5872702a2192c32687f317750bde09681271bc601b406e8a6f00ea04a431283650fd9041e2c081271bc601b406e812d14de01d4300859f025216c41a78631082a2eec21683931782158c3cb87670e1e18a45da804307f503be08e806d05d24ba40788cbb124a1e4456b8799025a049c6f180dd14de01d4300859f02520d3c07780770b02010402187ed10be18b4313874b104a1c9c23086eb02a218c43b340f1825a049c6f1806d01ba29bc17480750c0204a421e844310be209431387ed00823152036c0750b8601b2077c79110a61e64078807680db04ac56c83430e4213c43b882f701de04b454b8127174a378c08e806d19ca07cc2218107020603fc18d831709b6310c38e8013002e00645f38cbf0bda491a036c127174a378c03a81290b620d84036831f06361e5c62181a78c9a16ec33c406d82562b641a1872109e20bdc03680ef025a2a5c03a811d0b620d842c785d10cf20cfc0d38c1f0082367219fc12b15b20d0c39084f10ee201b4077812d152e049c5d28de300ea180408e812903d6079460f8c43067e189c326874b19921e5c2a08729087a15ac9cf458f8ee2180446986db19d2243c3128cbb03d6307a1a1c2f700da03bc0968a9702562b646f180750c0216b41ae811d279220dc6a886e90ba21fbc67288a70bde2f9c01d80171ae50bde03680ef025a2a5c0958ad9024e2e946f180750c0204740948343053a0aac151871d0e4231a46fe87970ad60bdc34986990e9633642a084eb0e52239c4918041008622c460f885f0886189c67242f782562b641558721053a1c7403a85ad191d01b60958ad900ea16b433e806d053a0aac38e8c8f0e4101b60968a9700da307c0f580ef02562b646f1811d05ee163c2c484f106ca1c843f593c9068d0bde0968a9700da307c02081eb02562b646f185ad024e04a42d887d5197e0bdc2c5853f0a76374c42f8cd90026005c1be890317cd0bde0968a9702562b640368c1f0faa32fc02081eb0cfa03bc0938ba51bc616b408e83650f1e1f9c3f580171cea2f9c064885501fe1c843b8834680db19f4077812d152e04ac56c8127174a378c03a85ad06ba0cfc3a5876f0a82069c1a081ef03e62f9c67288a70c4e1c8466484f1087a010c03688ed0fce040473a80c8834f0cfc3a58541025a2a5c03a8601034e33943138cc9087a010c17b812d152e01d419f874b034e33943138cc901de1fa407a41a78a821dbc077812d152e04ac56c8127174a378c03a86010b5a0d7408e8129034e110c39086e92792174468888e911d62b5c5aa8cbb0ef20a745f3871d10aa37f465f879709de15ac455433f81de04b454b80750c4a18b46728cc9008614fc19f87e900d90cfe0968a97088601d430082f790f20fea077cde300ea0cf419f82f301de0bbc17b8c1f18d233a43128ce5113604b454b844302562b6403a86010b5a01ec6e98b5509d613c44748cd90e4219942e893ae9137307c634812d152e04ac56c835d06c2004c00b801917ce32fc0a185ed03411fbe0f984430fdd225e22188fb1a2120de2e18074904b049c0948b4b01ba2f123a6c1270252378c2cf834f0eca1e5c2d6835d0dce2a0403a812d0256199c2f885ef0076203c3a68017003a2a72407c12702522c2c06e8b5e8ef3005c153807b01de32ea3a6cd7b1aee1cfc6b847219bc61c84673474b9bc6049c0948b408e8b0c4c3a74739a4660552390c1270252) (q (ReplayFast.packedGroup 6 0x344447493c511620a742ae8b4d0e3904460368de301ea037c09380e100ea2d6c2e18de300da03d4070812b024e037c561812d14ce005c0f78ba900ea18042d6835d0dd2041c088807b00864c3c5ce4111824e04b4533835d0b5a1ba408385d102562b0c00b81ef054e1ef45aa8e7511d219945d385ef03b62e6a083c44308822e9c2f78b9a81eb01b46f180750c0216b41ae812d0252044441b81070dd203d40bc833b14b20b34124844308822cdc2f78b2a849304b40948a591612005c0f7824900f10b36096812914b22c2400b82a7024e2bcc1ae85ad0dd2174430080fd00ae2cbc1668b371a2223a465c80c4859b167c09685b1025617bc333803b085a3564136c4cf07310926096812914b22c2400b81ef054e0d742d686e90ba21ef45aa8e7511d2199459b85ef1656076e27780cc82f30d742d6806d106e1ba42e881070d4a378c03a812d024e04a409580e314aa2ac41248ae9054e07bc00b826d160217bc333803b15ea35c42778441059a204c0bc81db270601e20edc14d024e04a41b0834f038e076c57642cd825204b40938a55088204ac55884ef0b3e16c45aa884700f20ee41c38413085a2be2136c127025604a46f1806d01c62ac40968a55002e01d43008d1111be23a449382cd04da1e5c37c8744859b32e415380cc81eb378c036811106ba16b441b86e90ba201d430080f510aa0b34698812d024e0474094833b14b225a45798b371656157c3b981f308863444277801911d22d5442388b100f60eec298852f001e2fda166c35d0b5a01b441b86e90ba2378c03a86011a6204b4093811d025204ac0718a5512c62ac45808af50ee607cc2218d1109de00644748ad716aa211c03d83bb001e00144308249115614c496e424980da378c09381290aba15643cb93b115f904460938129162e038c58141078b5a0d7441b86e481eb16b41ae8129020e03d459c410780da378c2d6835d024e04a40718b0301eb20dc453406d9bc601d4096812900da2cd452e80f503d607cc58886211049041607e81050f3a032a07ac127025201b457f812b156e04b452e8b351bc603d412480fd00aa015c58f8b4509b6044419e82e51646041c39084f1019201d4094806d01ea09240938aff025a297402a8b1f00ae2d1426d8b3502220b9459181070e42378c1738b110c4a20943cb8365020a0b3418886010fa21f5c4938ad7082a19942ea880e8223049c0948de300da03d41248aff025a297402a8b1f00ae2d1426d87970eda0d9408280fd166a0c440958ab70b5a0d7408e833f0a761c8408888491c3a249c73a874f01961a9427586e50d222d1a29dc4f105563a8226dc361069e19440ec433f825201b40968a5d02560cfc55b441582520d841a7874f0ea21aa431881d5164d0d9607a807506ae169c1b2424981ea01d41ab85a704920d9637582f68687005454f4249825604a40368ab7025a2974124833f802e2c2c00c8b3f002601d41ae83610bda0cde2e381a085ef170c39b424981ea0b34094806d166a049c57f8311025a297403a85ad06ba047403c8b5504920bdc39086e502221b149ce8b231aa60b941a342f7825204b40368a5d059a01e45aa80f5166a049c57f831102562adc03a811d0ee20aac17b4249825204b40368a5d059a01e43dc892716aa2cd40938aff062204ac55b8de30d4a092439084db013a027c0808b2716921d3c35e8796849303d4094806d166a049c57f831100ea0474088824905ef0d1c173862b16210926094806d166a378c03a87730c3a2092088c12b025201b455b829d05462c9c5918dfd020d03d6166812900da2cd46f1812715fe0c440968a5d0e9603d42c0853d0a72217c5a3824902221e5c38682f7067e01e43dc8337124e2fd219fc12b02522adc0968a5d12d634c400c8015167e49bc1be8e84866f03d4124812900da2cd43a582eb0ede049c57f831102562adc03a86010b5a0d7408e87bb16aa4c7c1a38723055619f4372872085ef049c094806d15fe04b452e8361069e015458f81d900da04a40938aff025a297402b8b4500aa2c7c6f181110f2e03d412482cd166a01d430086310c9e230431a8824822304a40938de30e9603d429e885f00da2bfc0968a5d0b3e0d3c17b8b450222015458f86510d3e1d9a088c06d02520bdc5a2874b01ea14e45a381271bc614f442f8581166a0bac3b782cd15fe0c440958ab7025a297408e8ead164e37f439082ab0f220d1c3cc87f100f204440098019013e2cfc5a483931a150bde094806d0e9603d429c8b47024e378c29e885f0b022cd4175876f059a2bfc188812b156e04b452e811d00ae3ab45938dfd0e420aac3c88799110201e40098019167e342c174c387083109263a580750e2e170c72c40f5825201b459a874b05d61dbc166812715fe0c440958ab7025a29746f1811d05d21bc43cb80f5168a015c2b48ead04922c9c6fe872081eb1bac2cf834f024e04a46f1874b00da2cd437887970eca1a943b3863100ea16b41ae80f50b86322c60142e9825201b459a82eb0ede0b340938aff062204ac55b8de300ea18042d6835d023a1c9c48c8923124a249c65d829d05560a8c5938721164637f43cb856b0e9e22c435284eb175a1b92166c12900da2cd40938aff062204ac55b812d14ba378c03a86010b5a04742c9858b087a110c21b885f104a2d1431386230e96) (ReplayFast.packedGroup 6 0x10f43138af681df03d46f1806d002a0384093812b0252038c55882ab09e204b452a877100ea180408e86f90aba0c4c0778b050a660bac3938923124a22c465d843d088607ac57b8b010c4e1fb2077c015062601b42ae86f901ea378c0708127025604a40718ab1055604b452a877100ea18042d6811d0b6203bc298852f15ee2bec311862d16021fb40f982e70fde32ec2e885d312662bd43a8874f06fa18e435383d915f20e4c57e40ef80ea378c036801501c2038c07883130aba1be407a8127025604a455882ab09e21dc408e80ef15ea213c2ca8927113e1f6c3a8874f0d4a1a9c57e810308b2145a081c127025604a45588963025a295469885ad0b3e134426a839301362be4065863f068503c6094812d024e295421e844315ee188c58040ef802a0c4c036855d0df21cf407a8de301c2049c095812901c62ac415584f1025a29543b885ad0b3e0d7408e8357069e0064220884f0b2a249c3ed874f01961a9435486a701362bc457e84d505261c440e0401580ea170c00a4089819a120c96887d2802b03d46f1806d06760aac278877100ea04b408e812901e2157c06f8a5901de2cdc0f98443002a2c3404481a70a6614c4587862d16590226094806d1bc603c406f8015161a04b452c80ef166e110c2af80f5067613c43b880750c0216b408e85b1002600645958089161e18b45968531112e22ac2e8887907c60dbc1fc408980da378c07880df02520cec0968a59002e2c240098015161a03bc59b844303e6157c07a82ab09e21dc403a860106ba04741b08533112e165408185d119760684178814316410056096812900da378c07880df14b20cec00a85310a5e2cc40448017020a2c22044c0751bc601b407880df025204b452c80ef166e110c0f9896901ea0cec15584f10c0234c4093808901fa015402b80cb16322cbc3eb84db0f322b5c3cb807b0cc218cc01f8a9e820b04a4596812d14b2006408285ed16550226096812914b2110c0f98088820b04b40948a590b5a16c40098019254a2caa00ac12d025201b46f180f101be29640778b37088607cc4b4855f01ea0cec15584f10ee201d43008d31023a076c2078897109e16544588b090ba220fc3e18103068e0bb40828015020e2c6431b8a9e820b041403c4107825201b46f180df12d204b452c80f506760aac698835d06c2004c00a819f248e49940a6871d105e0274109826a820703d46f1806d067613c4096812901e2037c52c80ef166e110c3b8855f023a16543e180750c02225c2e882ab03b62c240f9810306360c5c03c8b190e3a004c92340ef825a04a40368de301e2037c52c855f01ea0cec15584f10ee201d4300859f024e04741a782cd01de2c240838595115622c43e187db10f2248c1248b0d03d607bc596862302222c3c58986eb0dde214c3cb831b0ece193458c4249859a04b40948a5906760aac278860106ba0d843128b0f11662c840a180cd002600640d085f3165507be096812914b216b42d881eb008a01ec1fe801300320dbc59585f307c5044616686010252189c3118b130e4e2c3a083c06d1bc603c406f812901de2c240968a5901ea0cec155877100ea049c21e843708822cb45978b2b0c4e17cc586810703d61e5c18f8249022103be03a8de300da037c166812d025229642af80f506760aac27887710b3e049c08e834f03b610f421b8b2d165e188c58781ef0dd61bbc07741ef81be04a40968a59023a0cec2af82cd03b610f45968623161e189c589801703de1804088872701fe247c73a80ca859b04a42998531161e188c59641db802e07bc0d3c1050b2a1f0c03c4111825a04a452c8601023a162c21e8b2d0c4e188c5898b0f1976249439340f181ea378c036833b055613c403a812d024e04a45338af30a6a04445ad8017034e03c421e8443173a2e9c31387ed05e601043c741a7824e04445ad812d14ce03d40368de300ea167c1a781a7087a110c4fb8b9d174e1d9c311870e834f0cec093812d14ce005c0948af30a6a0aac27887710c02047438f88eb0b2a156c5cf8179174e16ec08341798baa3442088c127025a299c6f18075025216c41b08111156607ac0f287ed16e6189c5ce843d034e03c2088c06d024e04a45798535025a299c07a8de306760aac278877100ea180408e81110f2e15740bc8b9b03b60924078843d088610dc5ce8ba7173e189c3118d030fda2c3c5b982f30e4e0c749ad40f19bc601b409381290f2e09242ae8af30a6a03d419d84f10ee201d4300811d06ae169c45889230a3203c4587424986ae169c3758737277d076e093812d14ce04742e885f303b505e600c84410d990446036812702522bcc29a80f51bc60cec15584f10ee201d408885bb02f1076e44b8ba682f3049c0968a670b5a04742d8836102f22e9c33c81070c6227dc3268b9f109e16545b9887d0fb61c7c02c841d169e004c1c383e1173505e61ae811d06c2110c2ca871f00260cda088c1271bc601b419d80f500ea18042cf835d06c20d3c2c2855b0ab22e7c5d185bb020e2e9c08887690d7a171c0cc84db02c10446093812d14ce0aac27885ad0b6218c4213846111d223ac9e2871f1ca22e6a083c5b106c2192c33c40f580da378c03a86010b5a0d740968127023a04a409580f501be14d40708a6715862ea4088883710aa1ba44538b9b0ba2041c5d384ef0ee6))) (q (ReplayFast.packedGroup 6 0x2bfe1d283a31e350d9623c822b06c92bf60ae8161055e068257dc5bf22a519460b9865095eb17e48ac46d988f21b6230cc5b911762f8c98b88c324560d7c30c85d7272d182e305861895e70a340af4af1a41e118a576c47921c92ba624a83d1070924b66a2892d06bd2b661d2895788f2255a563c3a507192ade5ee885a956717e48b84a9d874a1a4a54bc16702e63c3a540c1f905c129be28a85fd249929768b285f922cd29663aa8e6b263927de25483908f0712a43c18ec4930f102c349497b97b605e24b5c7130e1125a64448ec492c73a8c972495786f24cbc4954933874648ac91188af272e050c496c6110bbd24ae254838e92531a3c385490b91ce024a484c0cf25ee395405b47f3a53606340ae815f058e1fca481c16702ca3ba247dc287017523b68088479201d23ae12b8303012523a615c86e891cf0adc27c929691c30ecc0b989be91bf03b407447e780221f9a3fcc323030e0b8237fc163027d18fe38a86fe8c37050430d860b91861fe2303c0110c0d0d9600883650c7e182a46bd24108bd234e1d289be919f31845ea48cd90da0e3a3d4c4250f5123060b08d7d02b922de0c6815e8b27164c809489f8642222a28cc6cb0a311c16382889e914f12cc5f68468913f0bfc39b40d1819e0344059815f02c207dc0d0489d82e614d244dc825203d225e13b8ded02bd222e191816090f71d54384485f8312057a42ac6530c3a1c22424c5730229211e33581cf0cad20de3358652904b17e42fe9046903f04ac09480908fe70e4c3f9881e904307e4042481f872617dc224864f0ced207622283968ff712cc1e48398807b04fc01e87fa901f0cc43b347f383f617da3f8c66d089a17da3f7c5470e651fb6430878b10621f0a3f5c22b0f851fa60ae936f0bed1f9e9159223116a04fc1bc87d78bb21a2a3eac7550d811f463fe882f0f871f0c09f46d98456004422f86d9110648ac91181410c262f523e1c16326ae48222f5c28d0eaa4a0c0af86c1097a17ac3cec2bd0dd11e5e141821a8f1f0a1410d4779a03e17f4812477786420b723a6ce970d851d2e25385168e8f059c3a2c26902aa4ce461c4721884e0e6a38fc22b26851c761e485e506ce15c43294717896e121c23446f98182025a366c46908d615b426c46c58f3e218c1c7469f8182009234cc3a30d274dfc1bc469186f24cbc1c746798a860d9a333c6c9198d19961e683988cc34b2c05545ab845616aa328c13f0d06178231acae506f1181e1b286070c170dec430885d0f1623149d481408c0f182c30381410c6a1a321b2c011025e0da491788a506ca23143c5868d0c260502325c337114918fe008860b0c0e05049a28635918a1fea316c4a1250518ae0b383a3137d189625085f184b21b243614593845640822c7c1c30cb5162e16785151811162629580148b0b08ac16785151559160e81285fb203916069b4849e8abb4a5c94c854189f20e5229fc479204114ee4468e8e8a6b002c4ab414982660522298c5f926b914660998bf88a2f0db449444db86d249ba044c4eb01111186099930a883b04bc9144415823e235a207c5f91115069e0f581a687fb04cc00243fb83023aa21b2c0110eed0d661de8d4c86870da4930433f825e3ae219ec36917bd0cee09188ce820b07cc082433786d64eb219ac2af24b50cce0038d66833b0dac625419b833a0d6c0cd431d89e24912189c56d18cd0bde199938685e70ccc91242e58a022152166c2bf17f90b1e27b8c8285570c9c73e42498aa230920f7cc9d0bc1076e99384a71b3d070628384a108d905e600583b306f10546225808282870e8c1af41118826071c59e41078a6e0fea082c44300ee2f3c2304103819e4bdc5ff80b681eb12b41c740f1851a0582077c287043501d62a3873680db07d40e940158b3e049c094834f00ea18046f1806d002a038407180ef0f2e03d407885810b0a156c57c8103160a0bac393892115ae0d64094812d024e2954318864b08c22c02081c1270252378c036801501c6038403a812d14aa18a457b862b0fda01146c540f586ae169c37582f7058d03c609381291bc603bc3cb80f500da0054070812b01c62ac4278812d14aa1dc403a86010b3e04741a78103066a0c3c576811101e22c1439389231162110c0a88b0081e301d407a87711bc601b400a80e101c6049c0958129156213c40818335061a2bc41878aed0222041c40f8339025a2954300811d06c20d3c07888ab15ae050c57b81a70fda1894580840f02f204120d3c045035d050e0788601024e04a431181431601044609381290221067e34d8736828704a4096812714aa0d841a781790cc20416574863103a9040e09381291bc603d4036801501c204ac0718ab109e21dc403a8103020a1fb41738107022314cc2988b050c522bda083c9250c02049c08e81290b2a1c9c0788b04820b04a4096812714aa04740828595087a110c57b8627160104160938129020d040e07a8de300da00540708127025604a40718ab1055604b452a877100ea047408287ed0206041e2998531160a18b457b41039bc604a4093806d002a038c08e80f50ee203840968a5502562ac415581050fda01d4081862b1609041617381eb1975040e07a8de300da00540708127025604a40718ab1055613c40968a550ee201d4300811d05d61c9c65d892303e607ac4588b010fda) (q (ReplayFast.packedGroup 6 0x11e45378ac3801e3dd2537c13306d2001464948ed802214fc2e8836907fa324c23c88ed084e4c742f2839691db04cc2c5cc5516722f7a29fc5d10b822df48738011026637b41e4cbad1f350d0e1a183c90b7a45b4213929b0a7e11e48ca453f82660da42c2888d0a7e3c922c2c427262a117a29fc00b00090d0e1e485bd0b8223b42138343072e0e6c2f684a10b150d0e16785150b0a14fc07e8b2301d612843ef834310562ca22c2c2cf1d1e32fc4468831042a09847fd8585202123b69278cbf2002161481c43c9879246441e485bb0b8204cc1b48caf21ea004454f43c9879216f46a88cbf203d0f2616785150b7616f42e085d10136082c1b788ed1e2236d41e4818b1dd24a5c16f8a6f0a7e03f459180eb15861f7c050882b04293c465378b7d88f2312a476c369059e17f49cd851508b229bc1a188ed09422df265fc2cf0a2a32fa1a1c479226e1994788800b068529be0998a6e8b174d5c2c546478c8e2d441c65291894e484293fd17b24e30e8c0ed521180224842330c0cd0cc11bfe11086fea4df03f40e38b48a4d30e8c8c0526189520da41328fcd06e64904578892b105e21a49a5925b8f96038c05642f587460bd45fa4dff9bfe1aca927c47922d1493640492aea48f047c09180a4901f15dc4074677840a19da922c4a708bd4906435925312560dcc762522986d2003c002463f8bf618fa913c5fb22c948962cd852aa43f45b42fe9166903320640d8521584060212907c5770ec14836906845ea08f04c482b4e8586d23a127e6c4ab04ca04cc3c484610f9620b405680e3269539c62fe8e709af7004423c8d7b19251e363c6923c9ebf03f40e38b709dd333e408a842507353b6623c91929d87098c91e4ebd81fa0c0275cc00f00163b4a759d12f0bfa44a2756c5fd1e493aa68bc85fd22e53a8607e80ea9b7304cc6dc4ce9859e462a1a1c13306d20d0c3c484610fbe20b46744e9788f2324a645c47919151d4e2fe87528b0b11e42c2458988f2493216dc34f0b4e0d5c16d85889d2b17f48354df1a71a04f2673c7690e11182e305813c8daf37c436b4c25856631e2497c0171db1211607e8e7d0f110b4628d884505a1208e28a82cf0ea303f4673878883971e2c3e14101984a1afa07fc4ab244e3adc13492a10d6a03fc07e810102aa1d440f1892f1046072a742c00f24c939f63e580ac9ce348bc47e81cc9bab133c6ea48d78956235c9a54e6b801e2eb272cc39d1735394641e802a9c9b0c9c3b44e2182622a7a70ec2cf21e937f646485de82af09840ab4deda2ca37762dd91629ae304bc0b38d709baf133c3614dd59d3a1b1a6e8c27710bd37361b483f5035218626e0c2611b2936fe0078f789b7309849624da38016368a6dac7f30b9d368e1d984da9b3f0e7423783789b3b39b452c857709a935f62fc86469ab300446ac4d7b8f1620c43f54d779f9e16ec7e64bdf97be170c2dd917e8f5f1ebc0a04d739a9645926b8c78d2745359e8b885c322e9352623c8011025e0da41158d489ab304bc67b409581da02526a9c22101da116c04a80c1014d354623c918c9a9b04ac1ab812906ba4c421a8c5fd06a1352e2e191689a931f9c3be469d8d3a1c2a5d6c369175934d655b837a9a230c243854d0b88f2452a36ac5f90da933de1b48a9e8dab1b5432347f38fe61992675c36917ed33a607580a30429339e3f080ea99c3494c47f4cd987960e62668c1d30cad332619481d2997f03f496092569963172c2e0917e992722344308c8a991f4c5c9298c8ba6260de2641c4ab0a2d31a6130923c98cf17e48944c61859e45b262fc1c7060222e262ad18d0b7a45f2625d1690b7a458a621c6c90e7a1afa612c6c3065a38321e4c3c9183f12e41cc4c19835234d2605c2b30dd130260b3921e980f452c2de91449807047c458441b909e21f420d487990f222aa107cdcb041d2ffe424929305e61c425fec0ad01c60852449c8e311252fe623c851697eb0e8c4954be797ce171c2e190f097cf43b42e5918697bf45ec2de918697bb45bc2dd917090cb0dac432892a97b743ac2de90f0979f014c3d7c7af0ff92cfe07e8b3e97973f742e58f78979317242e18fc0978f102c9804afb95f645ba5e2cfdd0b7a3f5a5e0c5bb1f3d2efe3aa871097773d8c2e48f56976b059c9348b98975f11e47624bad87ea2fda4b4c13306d625a25d2c92b241e3b125d1cf75001e43925d0c4a908f2367c4954b9f840605423c3c1330a2a0b3c2fd87870c7d2e76019876b00712e6e1fa84da972717e48be4b8384024baa5bec0fd16452c9659290ea96ef3d5c2e28f5e96e717147cc4b5f87ea39fa5adc4791b812d4e5998050969f449c0d48f84969b16ac9198b0e96971ecc02f4b49a5220e325a3d0a70b7642a25a2c36b0826071c3da4b41881633d259fc4ad01592cf606080a4967720249054b398bf22a7a59bd38d027d2cd685885fb21512cce0338036966312b45b54b2f82c64d7a550c5fb15412c5e4fb80fd162d2cb636485e096570dac9324b2984c2085257acaf522ad2c3e0b38b0e964f0584157815c964b17348aa4b23859e4e82590c36b00092c7e45087d2849b06441264b19881627da58bd28f00bd2c4e3aa86549623058c9aa4b0f84c20552586c259018202aa585c221027d0a7605380ad053a0332584c25901592bc62548af112552c068a385f92291) (ReplayFast.packedGroup 6 0xa7419d8095095209841b481310f0e4eb4436838f073a326c6cc8b2f1df11e1e1d28165193d1cae0978c188df30db43c3454182622d12251c00f16bd11861b6846088870dac9dd44158eda10521fdc35b07f50cf6008833c853b0a7419dc095211d0a7619d829c8687140c2a0433b82ca0da464d429d812a426c09983690f02484c04a829d21450c0609983690f121f2c002888d04c202542308d9908be02b423a84710abe146c58f80cc853b3fdc8538ef918d24a6c21390aa84bb02ac37c920883cb030474d4095812a12a4099830107462fd45d28ba115e2218c433886910da11d423892610a2222bc94487cb105a48a446b8bfd001609741a18443276a12a407e81e5014e0a74206833b1cea176c3b988a88887172c7a54343812a0c041d181330e550c061a18301001e3e7a180c095060204d41a1896908f2128c8bf430186860c0400890ea86030da404a8301068604cc932896921d6406c3fe882f10450c0604a84a902660c041d18bf515e221a443687cb105a48a45fe82611f09079625480fd162e019405381e50676374c22185da91af0da4002472b97ea21b4914813310ca19860088f74860302541a1866122490256395809511ae002c008800f1eea3b4c7a28181270a03f40af85cb038609641948fa5060211e441488852412161411081d903ea36ea46bc095001e3e14395809512f6003c1b4826111ae1c842508f4501fa02b496585cb110a3e9423c858491af09840998f451f4603f446b85c71f4125ee04a892980222b0a46bc5f918bd1cae04a8619801e3e6a1e4c72b0e11055e0998156858b4abc0f1cae502f102560f182c507920da47e683fd192611e404a8b290b9643ca04ac36907fa324c04a83691f9a408a1e4cb7d058b078c1e4861906d204cc16283fd192611e42e58be7167243bc7ba84271cb20e5a30cc369058a0ff4649847902660da47d28be716722e6c46b918c8947172c87542c5858a186404a84a29047208c3e148d7873a21362138396904704cc3c092cb08de03f446b8221041a24a2331c3b302e638c204ac36902661df4915809504b2057c0b1813f041a235a04ac1330f1220b43c092cb0f0a1f7c23780fd108a0294904845b0182088404a80e68c330b146bd8343026640842e18369203a3d141fa81a91b4649ec30c8ee5203e160c2138397078e2962162cd7b06860534099836920360ff43c2877d19261eb491588230b86235c16482c51c8638fc8bd8f9f07ea06a460c921d272e0144111866290470d0c8bf43c987920da41a181e322c6352480b884d1046128e09983690f024b2c3be922b0f0a4a241fe8861111a03f44bd8bf707de495c22f83790a0e128c21c83ed08161ed402f81c303ca05740b0816304b24e5c09f80a5008a088c6e9484d82662132411d01722d2208c46b916d05861d54388870b0a0e1a3c91f8460909b45a48b385c3167245920f1c1e3109a078c099836904c23f348b59023108a1e042509213247a1c848c74929967a025a2c5c1671be1078e1b4858b1252078c86c85cb07fa3a5c89541e39252162c1a18369160e06d413081331b7214fc64d87890f020b2416282a10f96484c923920b03c62d4c2e38cbf01fa31a442280a522fa394c251816b13e532fe80f8b3920392d4e7fe8c6921dd2c1e5838261026636e429f8c9b0f120b3c16482c5054205a40b587cb1cca39a4812834701fa211465c80a509460332583d01b1046460a494c58b079304cc87385c70b9645948b484790791162e1a18369160e32fc2c581b507fa2234479813306d21e2441686252256170c8948b39224d235e0998789105a1f2c23780fd11ad162e1a18d510b1606d62138755263a196c0fd81d306960ca419181b512521f522c5c36902662d4c2c54d538bf2407265fd12106d235445a98c4a98ab11bc1108096960f0d0c1b48b07225e0da41a18b0710464032583cb0723062d4e0b38c9a960f09841678823042a20a49098b0f20352036229933c8db303f47fe43438686003c00885c11ee90d0e2e08343095216f42dd880d160e2b6478e86d91dfd2c1e79083a5160d2c8e20583ec960f04cc8c38b9b1f4920362de880d068622dc12c8b0706d204cc2548b22909b0da47e6912c8cc30da43308b52901b17441a1884d0cc2170400890d88cc3002c00884a904c24904404882f2416055410a920903c60b14150817b1026203465c92c904722ebc5d0888507421982426c5bd10992d4e13084a902661e24230925b1b711be611086f8909b21341a14b0788f225a2426c36912d211e4254912b026609845914343909a0d0c0078011001632fc3f985c11d9d1fce2de87f286870d0c1b48fcc8fe716ec3f943438b7a31541a1836907fa3b6464948d78ea208446a98212904704cc411484d8b7a0d0c2e88b5308f23704008800b160e12ac13288d708be0b241628885111a4b2c90988f7106202ac923920905462134774c5c121b12c1e2e090f2909b1ad43598eb702aa1db40f1884d160d370665f8b5306860da47e684791f4e04cc9148c929aa308ac1b4853e997f315400885c121cd31561a18b7d86d23f348b54b5386862d4c2e090f096a70da40088b29a32604cc255826516472114810453f826637021a1c53f068529be1ce8b528c4b11e4115868b08be189490448ed801e002c767453f8a7e23b42de85c121e2)))) (q (q (ReplayFast.packedGroup 6 0x9dc12c8e230f8e38e45298e5f156237dc0678ab501220a2413f808f012e12747158ac9105e085416184970a9e36246f082cf1cca2af405a8887094e38cc1cc839b078e1612443c12315a2117c0d488871c8e1f7c577939c957b048c08f8abd03522b2e2e18e46937f09645298e231562023c0548dc3019e2ad404b849d1c562b244179209101238444df8acb05220d4c62f4acb9bee048c08f825906920cac0db8abd026e0552564cdf70f8e38e45298e5f1b12003498b925306f2117c1ce84a1094e2b161cc8e32956b096471187c71c72294c72f8ab11bee36240068221241220bc98b925308be12842538e3307324e4c1ce83791c552ac62e5808e94a7023c0548dc30f8e38e41b68259050e0a3413d81751c46172c6fb8d89001a294c1108d9494a7033c2e589bf0b7a29460cc8b9c937f033c1aa8c5e84ff0c1c17081fd1609023e72b80a91b861f1c71c808f08de11e471580cf012e024c15683030b7e38fc13f8e5f050e2d5a13fc0cf0246047c35286e30d962b2405a8ae11a12116c571408f959638440548dc30f8e38e40918121023a047c6cb828704e609fc72f8a511b82369412382431bee0b841018039073a26fc05a8ac5011e2ac24dfc221024604844df8e33094e2ad40478adc937f199448d8e3f1c56059c4df4a518152370c06780a91b86365c1438e5f0f8e38e40918121024a047c01a8a4d149e294427d80b50a9e127c529810d094e38ca6e0c0a91b86365c1398da5012e02442a780f906aa368a6d2c0a9019e370a6d1c5b30439365e72b8e231b2e08ac6fb8acb1c2204c46c485cd0b8e38ac7358e4683ff07fc101814a9b2f02a46e182591c461f1c71c80cf15963844904882f24a6117c25080b904b2388c904882924261ecc092811f1b4e48f402e805f1c9e070c2058e9d0cb52b2e0548dc30f8e38e412c828304ee0a341448e5f1c46395c0678d971596128425380b91c664d341cd4acb9596117a6cbce5708de11e404b80931c560c0c5abc5cd04ad2c160ff80329597221444688f7106230e49048e3f04561f162e08df681531f1c71c8259015238ac5819247259622143e29223159638cc1b68b05191604bc72b85cb1bed2c166cb924695974ed43e592cb10d222145fa8baf1c7e16f472b40a9815238cc9da92cb06da17346fb812f0f0225860068d888153048c08f83c3260602a4965888508be11bc3f1c38507ce0e5a3e3c123023e09644b08e230f8e1f8c6e18acb1bee08ac72b8493035611a425080a90f921f7c577c5070242047c0738de0959709644b087e31b8617342e38e2b1c8e0da456593850386049408f92470f924a2402e8da69597388c6e1817504b20a5492387cb25962d5c91788291c9e17ec10a8e6505861d54415c5290e211f8e41580cf012e124c72b87e3065602d49104ac18ae604623f1c091012e02e41638c5f06162b2a3e3c25912c2388c904882f0fc61f1c7328121023e378416780e48f8f09644b08e231056048c08f87c71b86033c56080b51b551f1e091811f0f8d20ae11089611c46048408f82591bc22bbc046846b0a0e039c3ef882b24112bbe4b08e231bc208840918121023e09645778ab11a7e482441787e301ce141c2364aef811e0c0c6d1496184b237844b0824315de2c140478da39a1211aa582c1230242047c75a8ab095df048c090811f011a033c234846b1b86128428380a9259a039a4b0c21d12c211ac04c82fd1a11258675a821d1bc2048408f82590922124c7158e5706d22bbc23684a1058e2b2c17f8b0326e2317c4b080cf1b8621146d34b03801e3622577c5071bc21244715811f024208741618da706d236249b8800f0122258406787511b852b2e090811f1596022c5778b050d022c0a565c123023e2b2c560448b891611aa5cdc2b117352f4e1588bd29b3300441d184429adf0db49324d5188da122c3104d4f91ee484c90c84a704c6385c9934d4984ea2cba65fc1d11d611f0606787c08f8f48243e380a498bf024404b854f01f130660d98d1297fb0a0c0af4b9b89f22f4a541c00902ca2a0c09f4b7d80fa06541ea803a96bf353c2549102932b4ee4216497992f22634354899482b709f40ad464f8892193c9b74b53848e03ba5a2c2870d8d2cf662e84c9050e03bc04680bc965f08f410d46278c4e4cf24fac995130218e44c446f1945a28bc37889f49653401c82880fd21292c7e342867f13d12c5e1238174960f135c26a84f5072d2bc6102815c95cb090c1704a598506056a4f9c12f026236924bdc0cf0171081e103808291af0ca40fd82e0911310ac6b74867879a064c6ed42b3998e4a0c15985bf0dd1208e1d6936682df05bc09f478d8a8613cc2b683668f0f0e5c26846fb878e00dc22583968c4315bc1b345858afa0d9a29fd159038e447a19dc5150ea10c06098878c853b071c8a4415782ae003c04a8f6a82af0a74098815717ea235c4364157812a428c19d8369053a055c0e18c9b02c614fc11083010ba2109c32b814b0c4208044d9433b86d20c0404a81312156171c59c90a886030da414e80951936059c847429d853a12a41b481311656219429f8db9193611842dc83a505421bec180429d812a0cec851836902621614658829c8b0b11e4444858486770da43c3833b053a170480d4787812a42aa19dc1c702ad0b4605684630622157c168429d829a) (q (ReplayFast.packedGroup 6 0xae55a81c9005514362b8846c839307240be8b570a191cd6236846b09e615d426c46d9945627b43548a2e8a1b05d4123850c8da3256c4a38017134910ae39a873b0a3e10aa286c1c902fa052a215c54d08d5072658b8175043608743fc85b307aa0242015cab50ff205d4015842b050a1e3c0e4888a88571b9c63c830f89fa11a20e4c175035b0a14401402b8ff205d4698802b050a1e3c360821f05f20c9c415402b956a1fe40ba8d31085600ac40b888a818705d4141888a805704bc55a81ad21da10ac87581df069a04bc8798dfb1bee1fe41ea81751a62200c14188a12096030c0ae81cf005607ec0fc90ef0ed2197c4fc8a3d146a270c4d089430e921b4417389f28187077c0978dfb1bee05d40fb820503fa061477f8ad10262256c4fe89df146a271c061830f0cbe0b9c52f81c8835b04bc87990eb07aa180428685c517ce439436581ad039e211c0ae81850db20f7422388a707c506b621587f9035a05d4698815f102f09f457241ad825e43cc875860102ea14345f386cb0c6210ac3fc8d310262222c13e82831142056417088a313fa277c17189c703c20c3c0d688170391222e3fc81751a622b82286c42b02ea143410f888b02ea087c17c87f91a6220ae170880382be07dc0b046d9825e280c1d98eff0dab061401c450d825e43ac215817504fa1da414188a121e604bc8778601105643d439f8a450d962f9a215c12f21e643ac3fc81751a62087410d8797064209648258aef21ce10ac205839707360e74250850d1afe423c69f82e10db243bc3b486d50b8643c43658c39148a23d431c88af0bb51b660e7815d040a195a36ac12f21de1da467e86d913e914360978aef21ce10ac205839b072e05d410d90f321d643d461a850d21de1cfc52286cb21e22f9c2e1865f19fa28f2286c175043604bc57790e70856102c1cd8c350f2e412c87990eb1ffa34fc32d8653039e26cc847860101fa2f9c365898c885704bc57790e702ea086c10e83210f2e43cc87587f91a6214346bf82e1025e423c453904b1a623ff408980fd1302263436590f117ce10ac87786d50cbe070c57889888857108c215852509160d9a286c12f15de439c0ba879721e643ac1ea812f21ea05d4453904b0436096410e83211a623ff4847811305ba03f44c0898d0a1a107c36584a121e23544234450d825e412c28687c9015914363ef9289025e3ff482582c305f6423c08980fd1006253c4ba898d12de017c072850d05461b2c02088da95df04bc0ba879721e643ac097904b095a05d410d8259043a0c841618ffd211e044c07e8803131a141c365846b092643c23b4c7690f7e15dc23649f1813a27c2568c6cb049643c23fcc17504e22cba1eac17507aa09c4310c2b704350f560ba86fb1a620f5431082830f2e087c17c8ad10ff20582571c32305c12b460ba86fb0c421e5c12380d102ea1bec3108ad10f2d1bee27c84ff08d118861ea80c102ea34c4097929703020614018818d209643ac31084a10df6086c570c21f048628b644f82e08df705d4698812f04b209f414280ab05c243cc3e6824311fe087461c85b321e2124c04c462182ea11a41cc808d09261e3c10d92c316090f5606081751a62057c13e8283050a2b8457184ff252e1244249848d25861bec23683d507364eac31043d595de05d410e846d1a6228b417082dd0a4a0f54582814b16af07d40ae4b05825e439c879904b21e243ac25686cb14552bbe0ba821d08da34c401b8399145a0b8416e807d0a4928b609782ff05f636ec87390f3209643c42568a2d14561a044f346fb82ea0a1414182591a62128437d84d90b362bbc01b8e8302b92bbe097839d07b21704873904b199e0e3a37dc4bf0df60d9a571c17515c208740af8285050634c423584690ada13e45e984d90132057417e854910220d9c1e3803695c305d40af8285050609640608d31025e023423584690ada128427c84d9048e090c12590f3209643c405587cd11fe30e48758bd302ba0f34408803695bb087c191815a95a302342344ab582ea04bc874824715692b2e27b88e8956b04c4891812f21d22b440c1916f02fe2ad40ba85cb0f1e2b2c8ba4ad18262448c0ba8ad104e2057a568c12f21d22ad4098912302ea172c8ba85c1043645bc1428acba2ee1b8c36589e8956b04bc8748131224605d46988221156a052c10d821d04e209f455ecc1902b92ad60ba8131224608843c79177025e43a42e0916f157a45d455a816303023c6429a8ac98b9a454a55ec12f0b9643a255ac12f21d2172c09790e9044217042378097013245d42aa82cd0d061a1452045558aaa0c2c07c4ab189ea480a540c4f30a9a0d9a529c32b0176045239bc3050e6d228610b93608ea71d4c3a7451b90a2228428d49bf83f20762443c0b30d7a0a5a42bc1190b2e03e22c2c5850e5120461948a808f8f0c8414b4585923e4ab411c449d88a24b5424bc355010509fe2d1808284ef4c8436d42078aaa1cea08ec811107102a622b8206811f02a46e180cf04b2023c08e846f012e092c7118221241220bc98b82551bee17247158011007a058c01c839d06ee36241fa8aca823b02a46e180cf14a6397c0548dc3023a0a0c7088d89156237dc006812f0f8e38e41b6825904ee02d413f84a71c66199471f8167271509fe1b6885684ef0db45eb80b8823b04740548dc3137e) (ReplayFast.packedGroup 6 0xb44175816302b206141028eff07660ddc42c88bf11ee48ec35a90ef0e7a1952175c12f000216dc0ae81cf03f643bc32f89a10c2a17649cc88d485a304bc0ff4231805604bc000891303ff0fd47ba41c982ea047410d812f02ea04743c790f30d9643ac09781750f1e43cc0158283209612ac13e82711a6207241708d7f21ea07fc8728231110a4a848474231805612ac12c8459259623dc05586b501821cf404880970b660c2c24a86f109ae13542ba8ec083ff04bc01584ab000211e448985bb1eea0fd487641c9805604bc000818702ba07ec2fb85bf073a486c872411d805605d4698812f000208f4121824b21e2047413e8283050a085c170904b21e612ac36590eb030e48e40ae81f503f616fc2dd90e521da3a8c23c89cb122504760978175049643c4121823d1a6204740e4821f0d820c9c0d682e0839304bc87986cb21d622dc097904b005612ac0ba8d3102ee200c0b082e10662074495a86d912f243bc87a88e70e7e27c40e4411d82ea090c11e8d31100608c417040c582ea03144f4823d048e090c08e81fe85830eb42f08d01071d08c610f834d06460f7c52c80cf25ad07fe098812f21b205d4698880302c20b84191821e82ef200c0b0832f05c104760ba89e9048e04bc12590f102624364015825905060a1410b904b21e627f425586b311fe23d43e69253116a02b4231845f0d12038c29786f505d60b42062c12f02620884062811d21b2172c04c809109fe04c409790d9005611642e6911f093e171c2a591271f0a0fd4506411d818a25b4177822102ea05dc11d8099012213fc10d822102ea34c413e8283252e004c6dd811d036606f417d821c82ef05d4110878f018a00ac09790f302ee0964141904b09561acc47f87cd24a602ac22f80c1257505de3cd8174818b08840ba821b02ea0884062878f025e05dc879802b04b20a0c82584ab03cb1acc47f87cd24a602ac0f2845e837f2b8c0b0417782ea0884062855514820bc411d81bf0582047609781330262077c0be89a5054208c408e8176837f05d411080c50476004c0df82c102fa07fc4d2894700361e5c94c8a02858305d469881cd04320bf4516423b84e2086a0dfc1750442155452082f1018a04bc099895b012e0a8c118883b197206fc11d832504e205fc160432582ea34c40e6821913de0bf404e82e1064a263211dc17d03fe1b420e6cda302e906fe2a785cb0056116406484dd03990316110812f026604c486c85cb225615545208b1f05e22894045854f12b60a8c118883b19720314098912b025e43642aa8a41163e28942a7802b08b206fc50184fb039b173424f41bf8026153c01584590032251c0ff85cd093e16a4042411b8b9a447a062ca25005611640988f0b018a033426e84ef093e280c5d283c3224100ae08d8175026204bc01590d904760cd410d411b826200ac09790d90236172c895411b826200ac09790d902ea091c08d8131005606fc8928175043603bc3548259225a447c3658749023605d40778ab5043a11b4155813100561aa488f81bf224a07341ce83a3073244820e6c02b026204bc86c8d3102ea171c89386a9223e0874322846f039a06fc892800106f2216445f85e10bb6058c32e865f029644a460c86548e9304c401581bf224a2ad425084c71872448447f83a32485191608d8131005606fc892812f21b205d455a846918ba173425084c7225a447c89083a3071e21a447e85cb225630e412c80c2823704c4097802b21b205d4061802b039a0a5c08d86448d5304c4097802b0b9a4362322c1cd037e04c4097802b21b205d455a8247269e172c048809705fa11bc2488487223e1ba4322846d05ba1c1c35f4645826200ac0df9125156a000425084c522420f561d18690823707340159047037e04c409790d902ea2ad4123934f0b960b3480683d5023632f423643d5805604c4895812f21b22ad41ea85c708563a4407e909a87ab04c4097802b21b205d412082ff225e426c2e380fd224e1c544c841cd826204bc01590d902ea030c098802b025e43640ba8321269d02f627f80bc839325544ad86a912bd06fe0158131025e3ba2061c247043500ae0ba8ab51a621fe401580c3030e06fc170827d1116086a0dfc0c3030e05d43fc83d50486087410d85b30121030e09785c11ffa06fc0ae81c302be05d469881c90ff21d24170812f0b82030c2dd90ed04860964097904b1a620b840ba821d1afe0b0c17f90f5211e044c07e8ebd13221f7438a8ea121e2141c0d541bf8b8204bc87381bf039a05720dfc12f0b8205d469881c90ff21d2417081bf0186412c32287f0837f0a140df878e818705d406187968fe304bc87a8ffd0b7643b404d85bf0b7a43c438a87f10fde423c08980fd13211fc62dd846d0e6a39ec1f687f117c21022322c1751afe0b4c18285290e1d07360e18d3102ea07243fc874905c2170409790ef02be09641418285209643cc3b484ad039a43d46bf82d3060a14a438641cd8b6e1cfc0e68a2f11fe23e44358ae7071e19141ce865d0bee16f473d474990061704097815d1ffa073c87781f903f607d41aa81750ff20f54698825905060a1482590f30b7a16fc2dd842b21ca43b44db89cb17c2205c873874908263bfc6868e86902f16f43fd86e50bee11343d483668e9312b409785bf21ca355443487cb167e423a0e4c27d15b9))) (q (ReplayFast.packedGroup 6 0x4341b0834f1d4a2bf439081d88217010c4af8e3b1386010c1b185ad0b3e16c42df810b0eaa17242e289f91cd9042e0df810b06da27d2085c361069e0a1408549f5808616fc02185c50b9a012c7208d8b1c2637e44fa874893870d5c1a789f1138527f64c089f693f30acc21384d293eb06a472442db92be0b6a0dfc35d008617341ab85c9037d27ce4af852a93e3257c0214819903201ea025c0430b9a37e40068d8a8087010c2d885a7081238b40258011001e171c6c0404b9c5a0da402183ef009525b61d1817e88770da41f7868885b317e416841b796ea027456941338bf60b42021c99106ae0d846c58da91bc603f402181b702660b64694896c825312a4118404b825204ac21d86888087010c09681270252012c57b804114d1012e09681270252012c0228a5493df1e2c58542d985b2362a4f6c4a91015270e16e89c293d3096461342d99bc638b4007836905b226441ab834f05ba36a400a85070399279e255880a808704b4093812916ca2bac0218a60938f0e9422142d985b20b0c4e18015043e096410e82210a0e264471683691bc6362c6d4800f000a1e044e38861094211a42378d291bf21b640258bd493bf003c2db49cb81fa1cfc4cb49c781fa4ecc19d49c3802a167c2d3852a922b245410a42d99b160d5c1a782d91c4a005428389911c5a399c6f18369001e0b3c0e68da8936f1e2c19249a5809a1eb419d49a1801a1b624c8c3631b89191e2fc8646931b484c15e498984762cea4bac79f07bd219628a880a903f0dac45081528b1f1d542c74363824e04ac05b8363002a207c43248a1a42612520dac8a1036a386240fc217103d22860b2816b1c010d8e1b0886506ae0d8c69481b690170db44ba436390ca0d841a7836303a60fa41f58da91b1604b409381291142202c4c48c0500822c6a4c4c05500b22ec24c0d2190579253e6ab838f1aaa253c2df8dac92f3004409f486590ca38924bac94308c525be1f7817e92db0d5c1a78529026123361b588cc928f08ec6c9486592da251c0938129025621924b6c20b06ae0d3c098491d923a20a24afc12902561244049495b80c24a2c0a949558012059495b48d388f2234a4a7cd57075a36c24a3ce3b025204ac049881f08de0884093812b016e02e412c84a11a75250e002888c922b08ec41742db8b3e0b6a466c005119922860968127114224544a1804b14c2016c53a4943825a049c0948a5700b6295248ac1270252011402b804315d5228648a804311412456096812914f2012c52d48db895212b475348bb8d96241a45ccc39114b23f417a48a38142028c55f48a1824e04a458e805515f1222e1c6800510d9219605c84650125211611d87fc800300049c5482b800235ba411c00110451d2e000874a902f00045fc47f9800248a23f8c0011ce11f760008e848c97000432547b5800233da3c4c0011cd51e160008c828b1300042c44781800221123bec00116711d460008bac8e93000460446f18002373236cc00124391b460008b208d530004432468980022fda322c001165516e60008bf28b6f000454f4531800214c2207c001081d145e000851686a300041a8455f800249ea26dc00112291256000878087bf00043be433b80021e12193c0010f110c9600088a485eb000491742ef80022f8a175c00111750b4600085b8857b000445c423b80024992002c001000908d600087b4846300045244211800208420f2c41307210736000875083930e940bf41bf84ae207a0dac17302d637d20d9c001067505fe00084da82eb000467541338b5a04a42d3812b103e024c12a849e82630b5c00a412f892a12641b3411d864e0b72062c17f02bd00ae2ba84d4800305d400080c50056091c2e581b30b821b82015c00102ea04bc09890d9005609c415e815e80570004062812f21e604c486c802b02ea04cc873811d094212ac1cc904b1a2a17d45fe411d826204bc86c8001023a031487986c902ea00ac10d879704b20794825413380020474062812f21e637ec6fb813121b21b240ba802b08b204cc1c384a7036a19f410d879704b2412c26b86b31866279c47f886b0f9a494c49580ad0156118c22f84ef0866157c151852f116220ec11a41b5823a031437281b389fa35d208ec0c5025e43cc01581750572092c87886e31cf61b9427e85010732439c2538a2108f2046e2df90e4818b05d4698812f0262352406290d9050a1e3c10f8243037e03140978175026206b486c40c582ea352412385cb0b820b3437484fd012d00060978131018a047486c811b026234c409790d902ea091c0e4821d1a92086c19085c1224a0b0c07790470b9644ac01580010b6e11e417a9121039a35fc170909b0462068c0d98f85224e0fd469a865f036a44a2118c02b026205d409790d9048e172c8958479208e00040a58163031e08142e38f0b253a449c1d9817901da155442c885b13961e843ef8913004a027c07241cd826200ac0ba812f21b2091c2e5912b08f2087416185b7225e171c893871524ee145484d41c9826204bc86c85cb225644b436585c12249047608e8175048e08ec698821b043a09f40e48abd029507260c0817d02ea091c11d8283039a4a7208ec12f02ea031408e878f21e600ac69881c921e2087410d8797064209c482584ab0b9243945ed8be7046211bc351871305fe0b8412c812f0002) (q (ReplayFast.packedGroup 6 0xa9462d407185fa0c0c63582a5061633bc3b1858519ca106c226830718420b8c40989050db6174434a8819123e4ab4038481985fa0c2c6778533060631ac17182a901471c9430080a28d2b0a9448286db0ba20d4c1aa8135026e2fa40d080310d2a2b6a409c5330aa64c7c96882a90e4a18043778cf10aee338c22d840906de11fa3b1c41b089a154c18382fd18420c2c677830318d60b8426e85030a0213ec27a8adb19da336c67182a30a720c740388135026e2fa434a931f25a20aa4241875d8c024cc234ac35306aa24143e986db019a174400981a0863b20ec9648cb9112a2414064848109560c722c2c2fd06c6338c20d8553061633bc3b7830718420c0c63582e30aae16642b885730ade33c45d38cd3023e0c7c2c28cdb0a721a54676806b17d20a840f48137258d01ae226806b05c91a5624e82fd061633bc3b7830718420c0c63582e3054a1a9c623890d121e22c465d843703d22a645f4802f010d161652a85c314ad138e27d84e30d2a2952271c55306a613ec1be844d05c21a5424f8dc70dc9106e226855305fa0c2c677830318d60d4c33e86810d0a33b466d84fd0dca0df452a82e11b8e127a1e9c2fd17d2004c1838c21061633bc1818c6b05c60fbc20d862f02f62b6c217858d0862334c0a583d30d021a146768cdb09fa153c1a78b910e1a33c467286ef22290f4e29e82a10e52316c48f417b85fa0c0c63582e3060e3084665830b19de184c20d8adb0546004c29e862f06a6138c54c8455005e052c5f481e9026e05ec33e858482f70a8c09180130ede444c340868519da336c27e86e90dca153c17085d107a6155c0bd849f1026130445884e519c5138e309853d03d6011403d87bb263e4b6439488b3036219f467684af826e0b945f4441b802600c40168be9153207a409b843d0835127617e849c8837011440c40a385fa1bbc67886eb0a661dbc1a983490836028c3b1449d89be13941c5ccdb021f022c56d40a385fa1bbc678857b19a615fc5d3857719c6155c2cd830318d6154c1aa8409093a028c21b843315321dac66040a38d4a047c3778cf10a661dbc458884f121a0e2c44c8c4719da1ae464a83170146043c28a84ae893b137c2708cdb06fa330220dc57f174e047c2bd8cd30aee338c2cc85570c621d743738ced09c6127454c8057086e106a52bc553089a4cb252ac553089a0b841be8523093d294e2228b9094930be419182da802b0a0c00a4a45907a0a0c1218a4182ee02da51ec5c51cd928d61b58981264d28be9d282f4945b140422382e0945715e42684a2593020e32510c3c505c12836248915c940711a42b6846a93f310f429e80770e4e4c7c3dd49f594a604624f9d1470456461a13bc2a511661a0413b49f1879a09b24e1d08f1ed606a485449958ade0e6a4c8ceb712bf03f4946494f84c2236e9058c5101591ede2fe87b68373197c0dc82bc91af06140c482da91a315dc26c48a386a60ad462f481189e613423c6c57d089604641a680828eff439c879923121d11dee0488093044211bc69d471d87460dd237ec1530cf349741c84615888e114c98e45b182d614d20ffc00b153906fe87585bb21da16fc87281ff037d005600a8e1a8b5f005472845ad802a2042097c015025d169e00a8a808b3f005446b458f802a1e322c4c015132905de00a81768a4b005438e44a5802a39721b3c01524b10d8e00a877e86c3005469e4359802a0d621aec0150a490d5e00a84a4869f005498242e1802a0d9a16dc01505c106fe0df90f521d616fc8728ac3069d06fe5ed90eb0b7643b438a850706ae43a41ae81bf21ce06dc87985bb21da17ec2df90e506d20bbc17a88d1122e185437e865d0e7a1cfc62c90ee837f0d5c87490eb0b7643b42fd85bf21ca0da416d82d110d64c5c1bd846f037d0d7687585bf17450d5e5ed90eb0b7643b42fd85bf0b1243921a7c50721d616fc8728bdb0a52343c87442db881643ac2dd90ed17b617ec38a82ef05ea234448b86150dfa197439e86390ca643ba0dfd30108d106de262846d098a06d600a839b0ade4eac23488a70cf1065e2fd871505ea231448b868718861bf2098c69509fa0b34374827b017504b60058ad8824f23fc46486cb024e18cc2ee85db02c60e740af8399025709642508c38824f1b2c47f88c90d5e1ac425082590732057c1ce877a8217003c1ea40a1850e087a025c37b24460bba021c40b0b1d0056021804b0b3e0d5c2d3834f05ba27cc00a404b9bc6042c730810b0b5a0d8c2cf80a109b236ac4c8804b024e3a2c1b684ab000a22346c18d04824f042c2d683630b3e028426c8dab1322065c07e8043025a012c1ae812706c20d3c095836b095a04c4118878114da0e7412c8b75006a074c2df92e702bd065e4c8810b0142012c6d78dbd06d612b424a88cd24320e744c884ad025a04ac01a894e8263012c4c888db119902860508357069e04c40cb859f06c616b4085852909aa02841cc80430b9217341c08d4c832f010c16d80a19a52167c1b185ad021627c426a812b008604b4086835d06c20d3c0df8297032e16fc0e980a1036e06d46b141b79322049c09585ae81430d841ae8197132206dc45185b10146028455d48a3829e06d46af45b19322049c0958acf013a2d720dbc991024e04ac0db8991024e04ac45141bf8b3e0d8c2d6810b13e213540958043025a) (ReplayFast.packedGroup 6 0x105433e86810d4a1b9467641b18a66166c2208057174e15e42bf8ce319e20e2437783b70eba1c9a066c59919961104672856d14a615cc6718cd3174e0e2402b80790f7221f420c40c785fa01ac660807319b609dc1a4830318d60c2c6778071060e30840228ccb0146154c01f81eb05c603340638cd319da06c41508ce519b6110403c87b90f7a21f496f8c470d4a0b94671846505d22042063c34905fa0b8c183830b060631ac0358cc100e2308401f80451996154c0398cdb0146033466981eb0542110413b80790f7221f40638ce305cb0e2420c40c786920bf4171830706160c0c635806b198201c4610803f008a332c2a9807319b633bc05180cd19a607ac0d88ce5054211041a984fd04ee01e43de886f1cea2d54092876f02f633c406385d118f21aec64a829b06320d1a063c46507720e1c9db809b0116031c56d42778032043a0d8c441024a1dbc1a982e30a6622c445589311246238c0d8823719da09dc671817b19e21bbc392867d0dca0b1c3528c9506321d3a13bc76f024a110429988ab1102238c458892313f60d4c1718349071209dc392867d0dd2174434483b484ef1bac3778cf10ece18c420b42378ede22c4491890d05c60d241528681188e214c39286a50e861bac3b28cf08363336c22089fb09fe13cc56d8ce300320e2434483b6819b11040928cef0ede30844fd844505c213f4676868107ca339429988b112461ca430485b68147154c2ab807719a6111417084f319c615641f28ce480ef155c2b4827680e70bf41838c2100e20114665855300d633042208125061633bc3b7830318d60b8c1a4853901462b6c03b82a9124622c42ab807301a613e408b8ce30aca2e9a039c34900e501de17182fd061633bc092806b198211041838c2100e201146658553060631ac3428077007e27ec0d48239046e0a6c48a40778a721dbc41d92ad112a22c448f80770901028e34282a3003203343e9931f25920aa40d4823880f714f4665407180e20bf40358cc108820c1c61081eb061633bc1818c6b05c603dc03d8cdb01162b6c27782a3189901ee3dd92d1263e1e6422081250ede139c29c8685090222ac03bc72508b2155c375850f0a563392038c2fd00d633042208307184207ac1858cef00f6006456d808b00ee336c0388cca80ef154c17e830318d60c2c67781b119da1a04152806b198213b42208307184207ac03d801915b601dc092876f0692022c66d86a30a72028c17285571162214448692d10db60ecc24142e59ee20b8408c80d3174e03f47b141b185fa01ac6608441060e30840f5807b00322b6c03b8125061633bc3b7830318d60d2428280f70116336c27385390d0a01c466580731162214449192d10552120c300836f0812028e2cd84450232334c02b8ba680e7155c1708119088a2e9c2b48cd280e30fbc30983710c5e0e147e0406b860e0bf4610830b19de0c0c63582e3069201ac665853d0c2601c42c680730b36111c22a8cd3153207ac02280a319da06c43dd82a100ed06c698f92d90e5206c433e84ae8543015c13bc119174d05ee1a99376826f3b1c63c407385fa01c424e8ce300d616340bd84dd061633bc1838c211996184c3178355026e15b42bb8ce519e21c3437780851fd2011454c407185fa0c2c6778307184201ac66586130a7a0c0c635807100e6334c223813705c6140c28084fb09ea2b6c6768cdb19c60a8c34088b3063a4c7c34a8238826f03dc170407380e20bf41858cef060e30840358ccb0c2614f4317876f060631ac1a982e3086205ec039827705521ca44598cdb0cfa33b42a784fb05ca1ba41708be90b82115409b8f051532005c08742778862248c45885690ace2e9c74e8cf080e70bf41aa812515321154042407185fa0c2c677806b199614f4183862f0ede0c0c2ab8277124601cc67185750af201c213bc5990aae166c17e830b19de0c1c610806b1996184c29e862f0ede0c0c635835305c60d543948727116619f467682e50dd22fa42e081e9026e38141e9808719a610c4455881b036201140428a98810f16642cd8597069e2e4467886ef19c901ce2ab8cef0a7a1dbc98f807319ca15cc2b78ba719a6047c218885080e733bc3b7853d124601cc6788919124e4c7c2cc85571842184c63585070e1a1bbc75d88510862334c2be8ba7063e1d3c35286ad0d4e325467693790bea17045f48137222901ce2cc85570b36165c1a7857f00e3334c5d38431180501ae17e830b19de1dbc1818c6b05c6154c226841b0ec6155c2cc858519ca14cc03884e319b6164440987d304ee338c22d80730dde33c41a7857f19a62e9c08f885100d610dc5f48a990542021c009802d019a2b6a039c53300e61c9213bc07105fa0c2c67787630b0a3394299841b0aa61dbc1838c21060631ac17185790aee2e9c678811f063e1bbc035872517d209dc492459180e20bf41858cef0ec6161467285330b32155c20d876f060e30841818c6b06a60b8c2c8849d19c615e42bb8ba719e20c7c377872512322494493874f0d4a1b9c2fa8be904ef0a840f48cba80e30bf46768071014713a4278838a80e30bf41818c6b19da0c2c67787630b0a3394299844d0aa601c466d837d014617446ae827681470bf40388cdb061633bc3b1858519ca14cc2cc841b05c64a9c009808b15b6206448f80a30e51206617e830318d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c0108163073a057c0ae8397173602d4527844b1041093e0c98d610016048c09283a50d8a00820c9c7531b860dbc22c808f09364bdc06780b70af2064c2378479012e395c110824b04aa388c6fb8011049e38443c684bd0f7a25e40b185bd09b91ef61b688448f1b397c92882630072058c59b424f819e025c129824f1481064e3a98dc3011e4bdc06784a1093638cc22f888511064864911878d1bee064c6ad80388327064c6f98e3e8f1b00443a98dc3011e4bdc25080cf093638cc1bc839d074600e471f818d0f1a38423ddc24b01dd1e3622f83371119126e04787531b864bdc3dd87bd0ea6370c2678e5f099a37dc0478123019e02dc3ec8e3f0f1a057c1b38e110936059c04b8acd0496098c711478d811e033c05b84cd0976048c09081250f1a0f1c01782e1149a03dc42b88a3069a0cbc0cc478d819e00d43c683968fb3033c1e6929b0f1a00d23ddc7bd1bee1d4c6e1808f1cae11e43e984a10976133c908839d019e02dc01a87bb0f1a4a6a3e9c08f25ed1ef63a98dc3011e219c97b80cf0976133c2e587bb9cbe38fc1b784590246048472b86e108f21b2c56f8ab90ebb153c24f475396061d746fb836d0ea6358424a8123024a047c3d092cb003e02940b182590186057c71182611c211d4e3ae87531bed1ee61b68123023e12a43ccc4952596029a3c7c24b04351d8e3e583268ebb1d8c3ae8d608ecf086c711476386da004424a80110246049408f87a125960084053839d074a1284562475d8022023c1b68121023e378404a82111c460b0c10f4753811e1d4c46c8e108ea7023c0ab80c31c451d3e2538c3307222fec3418c628e874c7432d81fb19911cde26787208e5303f4388cc39015a1f3c480417d8e5203141238711043a086c94e832105fa171c0be814b25e60572394c2470f1d1c4612387968db70744662832d02c11aee1d18a248c8f104c32346b987464c9a34ec26911b505f614b817d05b51a5625386ae8d132d441c840c584e203122b9c57326d519c60348b4b092918fe07d84a1017d06b66a4878f050a06b410f8a4902c1186e2fe82d08beb3be485183ad214d00b622a802c8be70db424a425d8f9620b412e45a581824e9a2cac94308bd16461a4835503a516362fd82f5122e18fa2c2c46b08d2147425a82e08af703f425493a0855b0fd47014291855a0a441a48256863b0c740a9407f840601fa2b7c755263a39b4338933e8acb101483a4559812e0ab424b45338aa6024a280c39912f602e406983e289ff0a34078936b017d0cbe7588289065e02da22bc45708a218ba271c46f130e194a26ec0cf096300e4019845507b112be067846b08d2025c04984c30606152412b82b506cd1276068849791d6025a241c3f50352186a240c65702a2194a222c3b302e625e49ca85e08883098c45d443f89921b0a216c4a110e60de220dc35506b6095a20ac0bb059a1b0a1e9c4bb19b10ee60b38978871747d4115910886c3440411591ce869f4abc48388090d0616921a2d35118710d0626381b4867322d4177431fa6e6024a18ec059004506d60da846c8637033c52287968633085c34e42e984361a5c3ea42e59d6a2cf2154c88f064d0a8e56083ec80eb01d439b82a18616026213bc43524e509be2bd842c846f0b54388832d043d07a61a4835503b106c697981f5069207620bdc3c3072d05461988764826f0d343b2410f884e4134244848505c212fc39040cd86420d82065c2ff05b5031e10285f31c3d028e0f985d324f9022e2f1861d25d500b61aa802d0109021e10e829080f7047c21b80570ad210fa03cc54b00ef113417040738a0a0afc37240718d6e13dc09b406fa1ce45940d48f9a80d70c2c18382fd06aa33bc6108071153201ac3098077199501ae17e830318d60c2c0358071153201cc1aa806f00ef1144041406f99de336c154891f11223304342853909ce01bc665407385fa0c1c610807b03c231141a0834500e601c454c806b19820c2c677876f06aa0d2404592b115b6334c219807700f22e9c041807f08a2021c6658e751bd501e61a482fd00e22a641838c2100f6078462292b119a601dc0458adb03d20d0419c834500e60c2c677830318d60d540518ce309e6020c4fd835305c6114403c8ccb1262248c421853d0c261ca4459867d19da1b94163817b0d4a32546788753013a1ffc13740a386920bf40388a99060e308403d81e1188a4ac4669807700d63304219808b15b60d041a28073061633bc3b7830318d60d4c1718355013e0e243ec8923010616a42288ccb0a7a184c42787291166226433e8ced09621a94372407b85fa01c454c8355069201ec03b815119a501ee1aa82fd00e22a641818c6b061633bc1838c2100d63304039808b15b6020c15181230ede0d541a4842f08a201e4665807b0a7a2e9c2ca87db00fe021e2cd80130196026c08b407b9246047c3b782e305460d1c18f8317063633c464a8c452562334c219849706a60b8c2cd85a908a2332c29e8613046e1ca4676867d0d721b9203cc76f085e114403d88b080e70bf40358cc109de043a038c2fd00d6330403884e709de0e2a038c2fd060e308403880451996154c0358cc1088207ac092830b19de1dbc1818c6b06a60b8c1a4807319b6028c13b80c70b32033429988b11156248c3cc88e300f206c4669857d010e15ec5d3872519e2) (q (ReplayFast.packedGroup 6 0x29d604d8b5e83670db40d94a6d86d60bd216cc36b05b123b600888ec94bf00441bc4447888e2ac2066c2af019901e627d80788e0b151c3824027804e38e2127c24f1ac1296e0148e32821b043471548cf8022233a328c0090ca1192e1b5864a8a4b0f14292402f88aa00bc90a4a57937625c402b805b12723a0c4d54a558436023405b4a53846e339a2cac36d0b29293e9ba8034949b099489a4a4588aa0202520c1a91a8528b60d0819b055e0582512cf29205201a47da426b841a09aa4fec5750aee196a4fdc1a920390d9e1b38034934b015c08249958aea15dc32949878892196a4c0c1a9230925b627a845505c1258625c82e09263100417049278b52033c1e384d286cf0b8427c80830102080c1b348d38456234a492cf6504c23eda491cf331fa201a481b4105808a1844082491ba146129c852491786da20ac98649158646164416b490f8aee39322a2c5450ada0b82486c4130bfa26041c8490b898a0e52482c22b0352345c0068d3291d7490c3d848e3801e25b246dc755023922ee4858468847f08fc12282da9167071c4c848998a520fb244ac4c5084a28b41cc4627889e189a448d31724a6322a42bc59b10ad1a261d1923a83ab07dc19481d48c931a2432447ab86d616da36ac3d117de036436a808286f71eac911805306f603b49c742a18b920e142e2855125b60a8467d488f8a560fb2433c1d10cb5215e2148e6c909f08140cc484386d60da487b46e781ea21ac3d842bf8a0a0afc373483b85da214a347c16502ce3c6a30ed0e915da43c2045c08b06aa0d6c34786e90b42187439d482185061e6240dc59b0b52134a40cce7f265e37ca409c3ff05c11f6e0b38b36858f331c2e182c725051f661b682ee8fa7071c29847c587da163c1cd478388261e0a3dec36d13f91ee62488466891f123c23547b186d60b423d2c41f20991e8e7568f1e8f33086c25e821e8f1b0e8c466430f97360242163c5bb058e0c3c6c644bd85f2227c40184bc8ea7090c6bf46dd897e1224170467181fa1c543658bd0897b20f416d449b8a5206aa1e5c469097e11ac45387e30a3a0ef417043c185b2104c93541938da61252091c3a3085a37ca015c39900560e5a073c0e7004e38e42348193073a0434715824f1ac2002c091812508de1ef2127c0291c66039c0138e3903260f1c1e5846d08d2150c4ca82e0832700a471980e707310436073802725fe38e2073c0e71c5600a471981231bc2009c71c84c71b86128408f80a70f9a23fc3e487df098a397c09080e50586172472b8193187204320c9c0291c66009c71c84c71b86131472f825904ca087c71140e796060da40148e33004e38e426380e71b8500a60148d8881cf128407340298052369a073c123023e1e62052c0cf016d00a60148e2b001e0dac0908125023e3784193849507be1f843d987ab01ce017c02785070816018e1f783ec80530dac6c48121024a17142e68e471bee06a400689a4804f009c6e180631c661ee40148e2b0b9a25846fb4027804e018c7198da70326104c2058e4f014a023c97b80cf016e15e474e936b0cb5064e092811f00be4a3c1c840a59ac202940318e33004e00a4715836d000a21b46ec810d8b7e38fa05ac22b128d009e0318e33094e397c2548dc3016a2bcc0b180f103860a342508123024a047c97b8d611b4e01743d8879f004e007c1d680090f8a38fa05ac0631c66129c72f84a91b8600a47158123024a38440868df7032635840048165003e1e843fb85c91cae04fc110822b0169064e0318e330952370c25087d2821b00a42e68e2a816b03bc71140a5800e3622031c0291c56048c08f80b51b86064c1ce83c1078638fc6b0810d0f461e943d392890f96232405380a5094212ac12c8e5f00c638440b58b2d0d85018e092811f0736058420581c300c6369a0c9c0291c561f8c05a8dc30246047c237839909424834053410d824604941ce83c1004e12f471f40b5805238ac0918125032602d475280bb017238fc12c808f1ac204341cc839d077e093c708839b050615f471182e109361e9401384bd82e617346fb449b805238ac41692090442126404b424f824604940b592af2612009a086c3bd073102d60c980291c56133405a808f0b7e02dc48d810d0406395408c8161069617340cc4193819e02d66b0824f1b4e36246b080291c560db40918125023e001c338849508161e84760801f016a064c71f424f86da36246d380070246049408f8671092a102c3d08395073a00820c9c16b1c2100a60c98d610016048c092849b097a38441278e3307320e6c1ce840b0dba00a43d192891b4e049408f805e8dbb102c6b08123024a047c0b1815d0386369c0108e0b00c5093e3a98dc3097a384424d81931ac2002c0918125074a093c25380211cbe1e843d3828d15e6216446481630dba08cc72b46dd8d861b2436e85e11c7d12f60c98d6100160db409181250f1a395c2e58df702ca12f23c6c1931ac2002c091812508f21e3471983a50f7b3914010478d83263584005876786da001474b46c590c2322a24dc1931ac2002c3a98dc306da12841278e33099e397c24d86c51cae11e42ca46c59ac2002c09181250b9637dc0b2801f0f421e9c3fb880912f20554110825904c61d9a25ec975003d126e3a98dc3032612841278e331c223584005836d12ea02d60918125023e) (ReplayFast.packedGroup 6 0x2d45ab80110746138c5ed8faf10422f4c7ad4bdb88f24a425e9c6cb074612b407a886911fa2f265eb86b289c70e8c7da8fdd10421aa47b1412396ae048c7d243af802204fc9cb85df0442068c32e821d0e0a18ba091c1231f4e2f4c2dd8bc906de041c05a83af0a7a1b2c2718fad1eaa0e8c34588c90bc2058c0b984dd1da9138e4108f590746138c345c86b262e06bc1c744e3874620843658011119223fc3d885db0cba1e6412c8c390d62128439e863308d2138c7b0453d816a1a2a1d7cbd30b763e7c5e481070d963e6c25683a31be6218c43488af11fa17846e58c3885e3488c45a868714be14f437683af10a24c7c1784bd784b21e625e9cbc916ae0dbc09a85cf0ba22caa5e4c123020e2d44463882116ee2dcc7e78fc11fce16fc2568fe30d960b0476e879904b230e447f87cd0f3209f412c80ab161a030446b84910486025a160c1730581231e05a8fb30b8a3eaa091c107035a02d47cb410782462cac0838f8a868b2324463931711fa0d1452f41079f1e17147c4801106d636146c38005020d10fe143843e8247048c7cd48fb819e317a26fc0cf11f5048e0918b2b1792137a5e8cfbd0b8a3f625e4ccb5100222bc9158809262e1e4c0b38b57074625e452f85df0bc21dcc3418d9b020d2ec6215870882472cac0918f8496bf004423c87e707bd24960b184dc824702d426f8b5704b200440b38b5f04363ed47d683a3124a1fdc42c813f16b6297c7d786831bbe048a5afc167044225e43fb8f9b124b484c0a981c3117e48641d18df3071a17842ef84a108161b2464e865d0c7a1b0c32b8fec904f3b742e28ed68ac334646708c38816b3e842e380b50cc2137a05ac0b509bf2dcc7d0410790c221b41d1838d071e050c52f85610862041c29b84df10f10b9e7b88341036a3d8c25087811e9506be250887314bd05c60b78fa0816b3e842e180b51f4905be2e18fa4816b0da45d880b51f4216ec7cf8bb105ce059c0b181710456170c12c815f02de1f9c2378479035e11a47c6416f82e23e842dd8f9f17620b9c0b3816304b2057c7c58827110605bc1328f95036e3e3444888f10c4905be0b88fa10b763e7c5d882e702ce058c0af8f8b1ea20d047c6816f19150b9e5d8822b027e1ff41b4823a835f06bc13082651f163e342628f94835f09640d78fcb1f1a3d6c1318b5f1fbd06be0d7834118ba3e2c1318fd4835f082c7a88f5904c613144924171976208ac7d085bb1f3e0e8c0b7823314be11bc17381af04b205c40b38f84835f08ac714803d1052059c90c81af1f190b9e5d882e71c522f06322882e85cf2ec47d085bb1f3e0e8c0b78a5f08de08cc11582591b9205c609f87f7243222fc2f086c90d9605c436184691fbd06be2348171894237ca0b7cbb104563e842dd8f9f10c24c5c3c58831027e05040b78d171c52059c0b882e7061a06bc96c87d11b0e36149744bb19f42171c7ba4bad9fc616fc7e04b91819e4ca401c820303320d2c08c4b0d82ba057c586876a96eb033c9c281810ed51d7604b809117da1d725b2c35b17392d7e50882cd1bad2d76250921096af170c7d04b55851a4bda59bc16704d22cda5a8cbc91fca17147e24b4b9dba170c76f476b807200cc0fc876a885710ac1828d7e85a72efc43d82d308552cf625387b124a64a8259dcc351cee0e6a34ec0fd0d39257e0e3895f18d11c5e07e84a90159137638b84dc9673091c04b821d26e20242596c59125e51a2e7ae88210d150b1e1638755263a12d442a866906b92cae5e08fa08e4f3f5c2dd8fd88d173ecc2dd8fb085e31a2c34382f10e4d2c863b787710d0d017e02f80a700ce030401a4b1f81f6029258ec0ed253921164228d429637058c5ce4b178f261e2c585c979160b23940aa4b0381de0a1c34b412b8f3204ac0da44ef89f21512065c3230195032627780c8856b0abc15a821a869f088497e834e9313235c0ae48378b860b54169870505b620dc33583e50caa07d43174621856218823b1c4910926173a02dc36b00b61d8c056405b86d60cdc436839100b6262257ecf032006197c7bc8081000e01a44a2877c914b1b2c45286b08d2f1d5494186970d812be6209819c84e735fc10d827105b508f63a982db047a09cc10d4af18746222a0cac19505b52bbe2df8b2495bf057c0b0816303862b7a394c4ab0e5110a621482e095db0db43be497592ea0092575caeb15da30bc3428c3695db1a0c3408c3095d7304c608867f181d2b9e004800d1da92b962fc85fb23f52b8e1df8c1e95c30aec75541b98bf206e256fc5311a72103a56ec6cb095609946ff922c95b70db48b042078616081a56cceaf072d2b4e131873895a316b40194acf8cb627f435e8b06959b1d541494acb9732484c2f94ac5801a3d2239cc7391c5129361308a4c958306a44d04abf82d64e8a29fc53f202922ee45d8098957b1474170484d8b8e17348b89153109a0e7455dcf9d1573003c55ac3f502fd2aa63658aa918712ac68a989df86d2277c7ce4a9f899e30044bd80cf0afa27d254ec3ad02d622fc0f749f983d601144fc45ef9ed63e5c1678fa88117114c2f7808a95330a3405f4a8187461c749a8838e94f305cc004813e8d2f1a5c56540758a8e01d2445c36b1115208e1b5882284d70c3413549278b36249a36ac5a90da924361b5890c87830dac1e041c980160722241c00f0905))) (q (ReplayFast.packedGroup 6 0x173c2e8819301ea3d3c7ab8f591eca2f6c7ad40f581ea3e047e38fd51fbe00444ab40f580be03d490f8fcb1f7611e43c240f586d603d4435813305b246420c9c05f178a3d8c0f18fee82e31e6414282591042017c1b785bf1f3e064c0b88bbb1fba078e7f58f4b1fa612ac1e0417180be064c0b88f591ec2191c7a041939faa3fb43238f4c82e31b2c0b88c39095612b47e5417180be23fc47a886b115e03d42ed865f1fa105be3f28db4816b4e141238dbb1a26087202fcfa10077171c7ba8fa102de3e845b98107165600ec05a8f97019a00441b481710326228402f419382e2059c00883690fee484c65a82590436088495b4171835a06dc7c640cd80221d9a02fc167196a23944bc403b9f4217142e18b2b020e02d401d8d911b1e3ed47d58fb700221b2c0b88faf06823d5402f8ed5076605cc0668445113a078c2f088f5045e08b4237847d08f6099c46488cb08d611a43d393170f1614a425080231c7a35147dc86af087a07ac3a0885280bf02d401d810716563e842e185c51f6e05c47d783411eaa3ed47d5801106d206d425087471f0e017c0c9846f08d60e741f5839680bf02d401d8fb716563e842e18fb5020e17140b88faf06823d540da84a10e8e3e1c7d5805f0da6216452f405f816a041c595803b1f42170c7da8fb70b8a3eac0b88faf06823d540da84a11b1e36441ce83b1072e102c7a386cb00220da411d833b092a05d41ef8d5911fe4a2496586af00be15ac17841719f5600447da88911f6a3eac23c889d1daa00444788db7044211647d58fb50eba033c0918f5480773e840b78b2b02e2059c0b98163061e00ec7d0810706be3b844138ed10d96004441087991d960964255889111fe1aca1afc5c506be11e4008836d11220ebc7ca882102ba1dac06c802b000a0e744308232875f23fc478836d0b8a170c3658db705a21a1c1108713043608743ae8259064218840678c390d620a5c255873d0dda049c7b38f61106e1c221afcfc71f121b2c41087991eae096425586b311fe1f345864171861e3e84595810702e23e9c1af8b7285cf0b9c6ed435f802222443fe88c911fe04fc4728aa8868b033c3ae43138012241c2f08259119627bc10d430f80763e72173c397173e4ca2066c8af24560ecc0b986510a6900ee59581070a7a0334235803b02e612fc2598abd083e0e5c1e38ed280770334235851d1656041c7d0853d1f4e12fc25984a1068217142e182e105ce00ec12c821b04420c3c36583131f120da44bc84450fee48ac76888bf11ee0bbc1e385dd0d5e0e5c31984231f210c4e59586cb04b2086c1108107068209a45bb8979088a04ac3fb8ecb242622fc1e38b990bba0e5c31b84231ec10c3e7b182691f2500ee17381070a7a12fc25982e116563e840668fa708d612841a085c50b860c3c5a88f631f2600449a98b371be22024400822103464c5c91588af043608741908705052e115c31082af00760d7c1f783ae80772d441ce83b300762d2a187c6cb187223d4480922b115e1e4c2f081551f120ecc4bc8ed10442086c10e80d70f8d0b9e083853d097e12cc170841f020e1e64138853d097e12cc17080cd06820e5c1e39299063d078e36583450bc104ae1b482ef064a48ac3c98b0a819b2cac2e88fa1020e14f42e2813503c603347e38011091a3f1c1b483411eca12fc25984a105c20f1c1cb812b0f323d3412c87811ee5033608381e30a7a3e842e28b2b05ce3e6425f84b3080212cc25f8341062603342e88135091a04ae1c984bf09660d04170844b006e00d415a8199011a0d3414b821a819b1b2c2378799025623fc47a9317116a1f9c5ea8a5f0d0e08841f7839d0e2608741cb92ab05c2112c2248037019a18ba173cb2b020e078c1a08fa10b862d447b1836900220c3c1738f9288030e5c1e3840085cf170c1734401891a0b82187c01108de0d040a6816726a62cdc4048221262e086c10e8a5f06420e7414b8621055e00e20f1c46f0a7a128408383411f4217142e18b2b061e059c20084e316a23d8c76f81e326a5138e595874716ee16c4765430f88de14f47d085c51656138c7e38f951dc21e644708221043a4dc418744e38a7a041c1a0831308de12fc2598fa10b86138c5a88f9306d20044173c79904b20b9a271cb2b1f42171408386cb09c604ac47f88f5262e48ac45788b50d0e1c4c393882702e6351495585dd0bc2068c170865d073a2074317472794be0e749558397083e0b82271c4e31f1114f60da810689c7227476844019f8e3fbc7708011069f0ecc1a788e0824711e42558594820f041c09184010e4e138c0088d7717be138c1b68fa10b7614f44a18bae89c72eb42dd85c51f7d1006083840109c6231c5ae82851fce17147e34b5d8f32231a5abca7919463762271c401020e02d45ab84e31f6a06b47f744e389c610040918107016a2d747d781ad1fbd2d761d1801108f22d6c5d08859117e2f247db8f5515e60a340b185e10d922d743614bc9904206b47b244e38802041c05a8fad035a3f52200c123020e02d42008fcf1f5a3f2c2e185c510423f4c7dd8f590d9611e42559359110a23dc5e444018246041c2718b5117a2231c36584a710420b045bb88270f32096461c8c3311fe102c43587cd24a64c9c0558ec508c60e74060846f0a0e10047e0838507fe293a200c3ed0802293a271c123020e) (q (ReplayFast.packedGroup 6 0x349c16d825104a64a8c24e406d8b5e01b2059ca97027d028e0b585de80ff0adc2ae407b814601ec01684270e4201fc4738533063d028e03d83ef005a109c1cb839b099a12ec03b84a5089a01fc1ac84070aa615441f185bd0e12024c15b8397073602cc05884bb07c6028c38740f99e3245c480c8f9d0e5643a2051c75b0ba20e6c2508397148a0e7498382210c620e1c17c84bd00e20b6c16b81df0cde091c051915301f221843c591231e3243a4068c16512f1028e05180d10c3a4a7c7cc800d0f5e40541998f1481f323b41bb40d181a2187207bcf7f08f23dda068c0d103522f7c23c915681a33e9423c8f988147028c06880f703523e64476891281ef03dc7bb88ed02e903de77f90e500161d42069cf4513f63ff2068cb6714f630b4615856900ae09da051c45f1106488c1ba915680f700b4213929b072e1c8425284f5089a0f0c03f8beb00f60b8420385530ade024c06784d480f7165c44489fd0aee0c7c204866b0c461c3415b8a48805b109c03d834906aa0d4c051809701320d0c17e830b01ee00b41cb84a5089a1c343ac82e080ef0e5c1cd84cd00ed00b6213834307da149c1cb872105c2114c1e386150cae194c94b8b9b03a600b40af40a39afe109c23783970e420e74250807f11320fb43e28507077a0f1c05e83691d720de4430885d24920ff422e914280ff0e5c1be80a280f701ec213839700fe1e941be87c480ff01ec213936900fe1c842508397073a317c23780a311320fb43e285070a4e150c22989270c2a2c1c24f86571736172c0e1821b01a202f41b488ed06f22164430921307fa45147898641223902f68a98f99227e3c54003846081470e5c9b4844d094a01e42a584bf0aee10241e4849e80ff109c03585bb25721f142a5840880f7109c04c80f91a12154c1f64073932a1c82038d2f3037a080432b406b884e3b02016c07317d615cc0698073005a0cc43df864d0c621c1c2b8870302b2086c375809b03ee0b6c1718e79029a02dc05f820700e20e1c1cb84a50d4617b401880d1026a173404c814512fa10bc035807f014601ec64040a381461c94391853907b5028e48c892110fa2b5c0828c0d187e31f203fcb89170a298c5bf8b610f2a011402f406b83f20b8c03f82a5047220cc41c92c9255a21f441f8ad7123e028c05e806b038209ac5cb8b8d171e14dc39241c197562e9c61f8b6280d70b8c08281c104d60c5c03581f325d1070660a8ca9187e329205ec0bd020a2a3c1358a94820b15a420b40bd94ce09ac53240a3823e04942c3841714d501fe0518a71023e01fa051ca25014608346538c1719422e540828cb281472ea40358cd5199a2694611407f94fa2a4454d8a09154d01ce19887bf0ae239e40ac854300e615cc05b80bf017a081c03f87870a4a172c068402d86621efc2b881590cfa00b4039857300ff150c05f80bd040e163c978849e80e711940e080be805b056433e807306621efc32687070ae21c0c04d81f705b60b8c73c814d17d600b4051807e81a705642b88e79014700bc1cb8573040d01fe0fc80a301a61a1466e8cab1a5601fc55140d383f232dc6a08cf3155601fe14d807e81471a0c34082a5154a337c6568d2d00ff09ac09281f3061a2102016c09702b219f40398e790e06078c03d8beb06621efc32686310ae21bac0fb82db05c6034c0678573017e081c3c384a50bda00b40d0814515d601fc33f8b87190e2a2c4d28c7480ff2e041ed8a8718e6015c4fc407b86621efc32681eb0e0607e4318870702b232146448c8d18da319414f830d045a01ec0e08b89023e0d040fb82db05c6033c1178c71014601fc546422f8bda4b9c1ee407b82b207dc19882db0e063194116870718da0c342748571013639e40698573017e081c5c48787094a00b463b8a8d0a6e01ea116c573016d01ce372807309ee02ea103c0b7266e02fa0fcc7730ede1dc46a041eb886a10cc21b8c6f005e2a2205ec4f30179078e0f18c7b18fe19fc64041e383d6078c68d41eb8d061a1469141e38d0234720e0c57f26d5065616a821f043a0cb418c934882e317a451c416f8e621cb42e740f58f0207040e640cb856a0652041c05f0c0220843cc825904fa09c414280831b4226240658f991f4e3e7c2e48fa50dc603d438a86cb0bf605c410e82c305fe290c452816f0e7a33120b8c6cb04420c149a08a43067103d63a98fa88197020c0ae81850f3209f44c48da100be180405a828510420dbc2e7823f043a35fc1618f9f06d205740b1825900be18047ba8fa902de17ec66282ef167624cc7cd408380be180405a80830cc21e64138815901ea017c30080cb1f5235fc2d680371f3208742e4838103c60262065c8210f3209c4041800304fa03d410e82c3050a096402f8f991f4e3d4c0b785bf0b92073c3718f9f1f4a044c7b58f45019619c20b7cfa71ea63e8c3f8816f09b5020e3cc827d01ea08740ac805f0c0205c42e481e301320e041c18491093200dc95881f901060fb4139922483c709f41388285040e0bf42d980f91a120b740e7859714a505c607a879902e2064e1b48f9882e30874161828504b220847d38f531e8a3dac0e6878102df141c25084ab08da3e7207ac799042e05640e1805f0c0202d4142827104fa20843b5808d01b2092c12185ad05b600dc0e7839d12c605bc3668799050a208402f860102e2) (ReplayFast.packedGroup 6 0x170c11f85d10dc209d42e883690dc2091413f907901fa40c213fc36922ba08e61b4873f047209ac83d424586d20dac4bf8997131e260c4c2876d0ace13a429b83f910ea21dc43e8851082e1cfc740411f81f207cc0a884bf098e043c67c802d098a483c13385d10b8a18041b4841f07260fac170852d09161b8411f8275023e471483c9031048a470a13ec6cb131d09d61b491c9238e41fc81a82458d9603f44c7411f86d2047c39f915c823f0da450a8997140e28cc5238439023e144c3b884ed048908fe1b490c5218e430411f90c282a30db42e2815084cf099c0f985c506d20db413a8277898a454a13ac5c506d216ec8de42678b8a0da41b682670b7646c2133c26703e617141b484c70b7641da139d19d0e7e4662135c3692186470c8e389cb2065099e04d81f3005a1a9490785c506d233e42dd91bb237e40bc4e590be84af0b7c4e8424590f20fe2121c51f255508fe39f82398ba21b2c3708a46845f1314487422d86d62b6a10cc56d0aea0fb2103c1c31b4107ce2e281e386d60da48a84137a5560b8207cc5c501f204da0bfc36d02a30da48a941378b320dac1b490bb06da469425b9073096a46b427b902b022a03f42dd898f234e1b2c2e191aa81f30da41b684b322a502f6170835d098611b201ac0cf1bb62d0c01a9373040609fa039c009108900b6213802d00fe0e5c39b839b099a01cc22980bd0bca04da05ec42700fe0e6c25d84cd072e1cdc039845305c216ec20383ed0f8a15242e282388127003c0058eca80ff109c016806b00fe1c842508397073a024c05e83ed07de05fc008800f1ed63ea47ba92a11106172c9118d691f4902f625084590a0e15b429585490a86202c008800f1ed63dd404a8099048e3e5a049c427005a01ac03f8721072e0e7425090491ea641ac28a92a1001e078c441906724460ddc1fa85c320c501fe0358459005a109c05e87a501261c842b6858f0a561f8c2a483c300fd02f682d90a1202a01ac016915f01fa14543908f990942118c40593a1110a003416181d3259643941238b090431024e2138721072e0fb420280bc80ff026403f809280d7010421380f900d63e740078397073a25bc1f641379cda04dc4d940f981f201ac42640f9805a01040358721084e0e5c1ce80f903e6054432e865300e630d43af821f24da0b720a8c1df03f243a48b88f9d03d60fd40a841f383e603e607c804100d607e401687210ada14ac2a185490b46109c1cb84f50a0e0dbc1b485bb07c608b41178207008201ac390856d005a14ac2a485430b460dbc213839709ea16ec11ccb4307c508be2dd8721005a109c5a1839709ea2c1c11c8c35045e194a11cc21f0436236c47486c0845f09d42cf8ace845b00b4020806b0e4215b429585a306de109c1cb84f50b760f8c0fc85430a92141c1b4822d24da30d432d8591035a208426a422d9686081e8bc905f203242948a182cf039903e62e180f900d600b4390856d0a56168c2138e6d186a07cc10d821f048a236c15541f9802236fa0f9c02d008201ac07c8721084e15b429585a31cda45c474e81bb0a920fa487482df03d63e741fa8835214903e6020806b084e16ec94d80f922e20fd47ce40f986d203e20f5c1a91f39077e8b885fb22f1054655b8376828b190469b80a280e700b421386570ca601cc0a840b380ee11aa03cc00f1ea50106020806b80f2109c03583970b3600b421384530cae194c1cd84c502a101ae035846a80ef148c55e406b884e148c28e82e109660e6a020c041005a109c03b83ed072e1c8427a856d111e168c2a4854300d616ec2e283e3168641d2035c42700ee0fb401687210ada223c2d180b30e6e454c21383ed0e4215b41cb802d00d628f40a887650cae0d3433d40b38082417a03bc72100ee109c0a2839680ef01042138601080e02cc1cd84bb00ed010602081df0b8a454a0efc02d084e0e5c39084f5098a12fc08783ed0a3a07ac170410f880e24c203cc427072e1c8425f846500f20fb2020c04103be043c1e541df805a109c0ef83ed0a4614741cb872109ea131403681eb88a612020efc721084e0e5c25f836300f211aa0e9d15f257a4282020c42700820e5c3908145a2a602f603583590aee215a020d17122a6109c1f6802d0e4215b444785470a8615242d1809b160e2124035817b147a173404085c90d6e3c6480c81bb008203f486a8f6f21a6270c034871514fd01060a280bd14d22ecc57b8bb9176e010433f8fdc828b2d9c5b68b6f14c219fc0348fdc817b18443098bbd14e62f3402c8e6316f102ce2b2908480f709a475b93390d6901b617084090ada0fb2016c427005a01ec1f685270a420e5c39084f505c2114c1de83c50cae194c3ad870300da18bc629842700f60e5c1f685210a4e1c8427a82e108a6194c3ad8657005a0ef41e288990c2a135472a87070e0601b43178145078e12841ce85070166172c0e980bd03bd078e0078ebe817b02f40078ebf22463c648bb9143088245ba0efcf9f1f323e747698fa71f0a11e42d841d3872e0e747d291871572456a059c427072e0fb429085270e4213d417084530ca61d6c32b81d306b616441e383c511320ef4250839d0a0e088412b867d0166454c40581c1838200340038f0083833ddc0048ed681670da4476880b02fe0f7c91581c11f3e02cc5e541c187ea359a0a2c1cf112e)))) (q (q (ReplayFast.packedGroup 6 0x292c50e89930c72420c81b80fd2195060e07c80190472031c05982ab07fe151408f84c10aee100c39982d70cba2654171857906d609ac0c18a1f0c760be44eb91df207606c43078a5684d70bcc8f241838472031c05980f906d609ac0eb81b1030601bc14f42e386d61e7417182f105e60be450f8a3304d61bd40fb81d9064627fa17cc6ef0c72285a179d1db0e2a4782178c36b14962874521863923c6478436591d485c7477c8f2865f23b10b5e07c801904720aac2018733018e047c2bb83ff0a8a02cc16b8995040a16fc97542d786d619dc5188a3b147e1bbc8b6426b8c7209aa15bc0f906d606ec03789bb1272271414f8922855708e406380b3003203e41b585c90b7e17341f687ef0f3a06ec037846500ee26e44de89cd13920e1433f845323ba09ce30689c4816709cc259841f0dba02ca139d04d097e12cc08f8272854b1e94139c07707d9031e1b6822d00d608e407c917122e6031c20f85cd0cee06ec87481eb138a197c2df916e818f0db4116806b22e603e48b88273037643a40f589bb053e031c4e2429f803218e431e89cf101e26aa139c5cd0471031e10280c684730da41b691530472078c263836920b508e60f1836d06d209dc1b4915d00320da48af809b01f208e414f82a509b2165c2cd8272854b08e410280f90b52179c975429f840a03e41b6806b018f031c9258396847308e40bf42858b2e166c2cc82738aea01b2135c63d13c908e613f81e3097e12cc00c920f050a107c5cf827300ee0b842458019241e026c07c836919f209ac14f873f0472265c4a689e522aa14fc02a818301a606ec4e7429f813633e407c836923824304818871501fa11ac2d38992850b026c00c8cf904e60a14017839684e70da40fb81d503b2075c44f821f03a627fc4f5826504e50a16142829f0e7e28fc31e8a1e853f0da4860820d20610a161b489d7127627944b9873f00ae40c213fc02d03c509f613e8a37140a175c4d3427d84fa26742e989a284fb17642ea8a0084cf114c1cb420d81fa260c49a805912e507ce4e289c90baa266200cc09d03e603e41b6806b041a006425f84c50a520216970890f25010066106809d06da01ac0f980f900321e942df867304ce021413f82e10aae15b42ba8579043209f4266802a84fb1dc41b6836b078629141be827d050a288c4a28a311432262c27481250a5e10dc02b88ab1102106213ec36d23d240f47eb8f3500d209f2142c187050a197c36591ee850b47d436591e6810b07cc04e820d0032021407c836d00d61e942df8673146e09fc17085750aee15e42668a1b148e263c31c9041210e03f4868427f813a006427a84f30fc5099e2658960830f47c48fb865f23d502163d284f705c215d42658ec1240d0066106809d06da01ac0f980f906d246d48db8019217a061c8dc84cf0b0241d467c902d01fa02144c789830d6e265c31c8643131625cc0fd85e30ce9061e0c386a506da0da400c90bd041a03e4816826720ea33e407e898f09ee4d940364267830e1a9400c836d013a0da410684cd09760b847de8397013a07cc1b4836d12da0f1c1e28f2b240e01a44a4418786da0da400c90bd03e646dc106809d0d9646c42c0902d010a41d426684bb14420e5a042c0f9013603f467c89850d0619fc4bb92db132500661b681f306d246dc04e806b236a03e410684a1081615d420f83930b120b8481684f709f212ec25c90752372099c00c8085226622cc85e408586da01ac2e08db50fd20da41b68f2b205a46dc0c3808504fa01a47de427d927e1a0c33f893d25b6252a00cc5c106da0da481691b5140a257413e85f702c609fc8998db5030e3cac0428019129109fe9d18269267509f61b68369236a179c9b7815d13c2071c899426786da0da48da91b31d5e16748d8420d813a14841b682670e121c3c117820d093205fa13ac14f1769083604e852104ce1c241b6870f045e0834201817e841b027429082670e120db4387822f06d208341f64267813a14841b683690aa215341f68beb041b0e4c3f19152813b0274121822c813b02740f980f9041a4b82122c8df01310836294822c81c70f3c170409d83e603e41b4836d06d616d4250873d0aee027407191cd234a20448e791d109a249442e684f7220216fc8e586cb0d5e281447c88f5118648ac1c283ef1f9606a4488932481c702740f980f90a522fac2798e9d06d20dac106823f06d20dac0dd806f1382038c85d90cf0b7e1b8486489c90d964332071c0e301be26c49b88964841b0dac10681bb00de25c2106c36906d617342e091ab235a469c370827c813b0da41b5823f0d7a0274110821b03e603e41b4836b048a13245f582f3037601bc7cd89af12e2099c1068491235246ac482884284cf41b481380fd216909161b6836b06c2467a04ec36906d6027411fc5cd22a102761b6836b22c21af407c836906d613245f582f3037601bc4d789ad12e202344a8809d092241ca0f9c49b03e508be035822e83e717240bf4151805a458208fc403102503e611f811f03e600b407c8577021e054426288990a522fac487841f0b4e1c3a11fc0f903e617141b4836d047e043c25f9152847f08fc10c811f03e6054444c8529083e169c384423f823e17141b4836d17d6454a08fc0f903e600b42e2860104ce054426384bf098a043c9078cf9023e0fb42328077085e) (q (ReplayFast.packedGroup 6 0x26fc0ae402f818e00bc1cc4117813a2b8c13c828d05161a9400c836d06d2010403a80550006067c0d880c703aa0e649c9839b275627544ec893b253210947068125087a254c08b82e113ca13944b9852d0ac6027c3b687188363000c1b6815d133e24dc0ec81f505f226620cfc09d15c609e4146828b06da0da4020807502c605743f281e903b24a5c2cf81f50b7e067c0d885c90dd106c60f1816300060db40f9895d141e06c44a441e382c6000c1b686c90baa07cc4a28a0b12b206c6022892e833f0db48b7417f899e02fa00cc01907360064082c36d06d2010403a809d0b9a3a942e28eaf01bf06ec1b6917322e243a48b781eb10e102761b6836922a601d603a80191b5501d604e836d06d201d402080df0a9a04140f4819e820b0274713800300ea0a940d8821d04360bfc3bb40df80aa05fc03a836d06d2010400182a5013a278c082841f084a037c0f841b180aa0da40e9825681bf01541b484c5098e119467c876113b616244b989e50a9e1bbc4b380df218d041602a817f13c602740018075054a0db41b480410362078c26284bf098e119467c876103f6276c4f289dd020a1bbc0549035041a431a0f1c1b1000601540bf89e300ea0a941b683690082000c02a89d506d207ec4ee81e31356184c8ab41fb800601544ea83690c1a455a0f1c80d072906c603a80f9073505fe0bf80f9036a01d20bfc1b10c9e078c03a836d06d201040bf41e386d2000c03a82a522ad06c60018075054a0db41b4804103ae0e6c063815f065206c40ec81fb040a455a04ec00308d601d45f582a506da0da40208055013a0e6c07c81e3045a05fc74c81e9061227544d5861113b905fe02a8003040a06c40bf422d80ea11ac28e8523013a0e6c259826705c1078e1b49156820b41e483f873f20f902762358075083e01dc259846880eb0da41b5915103c609cc116809d00aa000c1b4836b060a17341f68523037601bc4de89ab137226ec29b843100ea18c49b589710b9204141c2873310fe21dc23483f909ea081422982e080eb000c13985cd045a0dac0f1806f03760fb404e92ff0b7e17241c2807519fa09aa0f1c00303c60c140ee427d94061612139c49103c508e61f68421085108b61b4836b06164542102c00304e608143078613141508160018a130c2228ea0eed2ff09220d5c1c2417f93aa278c30689dc80ab0814116805503ba05fc13e8631000608e4182838508d211ac1ab84f5043225b403b83cf056d08e611c822c84e7000c4e68273137108b602a822c861703e497f4055800605fc15281c300aa057413e836d05e505ee0bd9393025f109420f8393025e0e1209bd00f1dce05ac81e405582fe09f40e1800306d20db4063939307323a941cd83bf026e00bc2e285cd037628b41a6934d00aa45c432f8afa80ab07744e280d303ba251402a898a84ff031c9c98ea50b9a066a102c5cd02fd0776102827d06d607740bf827f0b8a09f431885bf15b10bce89181c7203109fe13e863104fe05fa0eec1dd202d08160e1820502b909fe2e285bf19f908e6248817e840b09f4318817f040a17142df867482ff09f431881c306d214fc0f1815d047206d40bf427d84fa09fc1b4915884fb000c179830b04fa070c1168305070a11ac234852309ea0d5c17084530cad0c2e179836b22cd027604e8daa860b147495542f385e6000c152c8a7026f1e941528077084a04da17cc0451f390bce1b68369008245ca13bc21f24da4a52001c3e700060e6c13b42f184b222da13bc27703c50b8e32f91ec84ef000c1f3839b04ed0b5e82090450e7e410a155c2ab228109de001822d07d21ee2080c8950201064e205836d1d5e064c81e8fd723ce44e479a9107038e01a40b2895a8327066c04082d706da02040cd81931e6e40fc89d82771fb10b5e1b68f39227a3f6c820827780d205ac49b419386da2bf432f8a971345000e1b6836905ae010400191590326000c00c836904ee1cfc8af427785ae000c1b4836d22a613148ae4249889a0f620c9c00306d20dac0c991510032000c1b4836d008209dc907419385c6064c001801901f20da41b6836b139e092452582f1147e113c5c18627008246bc38a85bd23550bc600c8193139e092452582e300060da41b6836b05e246bc8d28715235606ac00c8193139e092452582e300060da41b582f1235e1c6c38a836d234a031c4d483e506c6119450f8a07144e10d42eb84e7076a224c23f42f18326273c063800301f20db41b480410362057429f89e485c70da400180f922ad064e1b4800301f2455c1b6836905ae0104001801901f2064c0d4915f22b2454c87284c5241e457439f85cb22b61c549bd8a4a8327000c0c942d783c6000e1ff800285573184851400386fe0e0c001427d86da0dac94340038806000c23584ef063d000e2df83e70b9a0fbc06380f906d20db41b58003023e15142ab81bb072e3a347449101239601bc4dd8999138226f44da81730a5e10cc27392a9076d000e06380f906da0dac27b8397239a44041b6836b000616d47e591cb035209f432e8b830c1626d42ec89c8830701dc95540c7830608e406383eb24f1060e0638239030613d4279846b053f0fa41c2426b939a26ec4e2829f04d5060e063823905560ffc2a2848f0472031c155811f05ae19744ca80f90032100c39984c30af215dc059836b0306) (ReplayFast.packedGroup 6 0x128480f918f1f46419400684bd84d20ec20b7c4bd22c2459c5f58dab09e612842948489098205bc0b38f9b001a45ac8a084c906d641720b7d16b0a522fac6d584f3091221ec6e3869b02de10ac08782388983059c7cd800d09824504265c2630001130675a846f02ce454426087f724264d4c0aa905d04b22952260c00d02ce4c9409f8d7304421d1c29a8d7f20ba23ec78b44898706122411c44bd897a47548e585291b562fac27984c10c021d8a260d1d3255608e4087861f132912f6016917c8973059c1d68b5711ca327a220c4410c5504ee0d4813a896b2b840d042b98dca4b0c15c821a895f17242f544a581e20a34600817f0afa4daa24ec26506b11266253880a892b11bc5149244891f1b2c0b985e089171b2c6f744818456052223fc00d067111f611d87d088f708ac21144678456002419f87d088cb08ac0e54461847620ba22ec3a30d15072e17a8325105a072a22bc4a11bb1083e3fe882f041e25e2224cd1f0579079e14188b681f3003411d40a3a42648643aa815502a609640e19283178e196a012c16700120eb453c80250146178427881e701f111163c58324888311bc62e443d82ce429a21cc22b08f22ab221bd249064d10d691182ee886708ec4044431800a2182217c22101dd10a614386c28007000c35d4073800601ca213c00312e903d600180f48847000c95b441d80061f4a20cc00315bd105e0018ac0881f000c4c6440980062d7a203c0030a31100600188b887fb000c30d43f980061632154c00305510f8e0018a2e87bf000c3db41b9800606e21edc003128d065e00181968267000c09943cb80062682000c0030001073600181cc877f000c9cd43bd80061fc21dbc0031b710ed60018d708763000c3c043af800638821ccc0030e550e4e001877c86ff000c3a4437d80062a821bbc0030db10dd600183fc86db000c298436b8006326a1b4c003081d0d46001835086c7000c2af43618006136a19fc003067d0d7e001849486bb000c1ef433b80060cea193c003064d0c96001832485eb000c17a42ef80060bba175c00305d50b4600182d0857b000c15e423b800608ea002c003000908d600182348423000c108435980062aba1abc003246d0d0e23c85c321590ce600185b68667128428387b8865b029497b832909ea28aa194c203014a4bdc2bc8b908633000c4aa42ff80060c943c5816500120bfc472813e862f000c20e430f873a23aa186c1631bb50c2e25092f68613059c11e43018e620b8217fc16504790be61d686a885c7030462f40b7816e395405d42d78176058c34f42b7894e3552157cde7264d099e1e18266853f129c1d68de71bb10a2e20981c70df909fe00189b7148109ce1ce8dda84d709ac0678e9a84d7129c9228db3110a0e749098b111bb5080e99482031bb5099e9948ddb04ce080e10182af0331099e97b80a5099a2e4212bc0cf052d09062678a111d3e1414361423d80061dd2025c00307ea012a116c3a517b508361d28a5e8293000c0a44205892212ba0fdd347272a25e20fac5bb017a23445d840bd896e02f411e80cf16f907ce12c878e83e3090416d41e380060c020eac28d116d06c600184a7117105162058144833f0f0c3f141938a4e148414f80e387a2038a0c3c755198e13f400b415982aa0e8c31a4137898e119a097c3ad07663eea092c2fd0121045e913916c820b000c3ff40f98ee208ac11386d681bf19e40aa40c78456124c856409d859e3fda040c465063d01d64fa80b880ab08841bd4041875a4bec320402fa28e33a4854401da1d2412c90b90e680331ccc3f7848908d5005e35f8c0b0d8d000e03a836b06da458404e87a5003202040018017018e0e6a00bc0030032005c04e836d06d2010403a805502be04940eb893b13363b0400e40038006041200dc1a106964db2001c003025e027200cc09d2726031c06f87e4802f000c04e817b00320db403a80171e7a41143d280551fc20204034893b0036056408b401b800602740bd801906da01d400b8f3d208a3f8403487a501020da4020801b126e03e475291ed02e61734886401b86da3cf48228fe100d247cc8fc8055010224ec9b785bf05c6251200bc02f013a00641b68369008201d400d87a51676020400b81590b9a067c07c936f0b7e04dc6128192826f0db409b8945129a24dc0c3873f23ce05cc884419f82b2173459d836d07320e6c75283bf1a064de40c98137128225244a2894d126e175435391ea83270db40c98f35135228fc2ea8a46826f0db40cf8069207a0b5c09b9002833f0db47ef8fdb1fae3de439f813782e626a200bc09d00361e94040802f00322cec1b68369008201d402a8b27002e279449d83991d4a276416b819300d234547ef86a713c1006e1b683690082075c00b801a803b04dc0cf80691f1a05ac7eb4017805e00641b68369008201d402a80c7186a2e6c4cd89e512a6064c00b801d127629144e941939e721cfc79d402f813a0db41b4804100ea015401780df022e1f9400d8b9b03ae266c49d8953002e3c6200dc36d06d201040eb80df00aa24ec08b899b024a02743f2836d06d2010403a85bf033e006c4e983bd073617140c9419f9e1e3cd40b38f02824b173404e411784fe027206fc09d06da0da402080750152045c2df80f90b9a037a08bc39927262912017c36d06d201041458117005e))) (q (ReplayFast.packedGroup 6 0x450c8bb916f04c6059c000405580aa03ec008803503de112e1399019079b45bc0b3835f076a028c8b941ef802200d4139801122ee45bc0b383a3066e0d7c46581ee80ab03ec01a85bb002209cc2e880111f3a2f741fa805502e90da60088645105e16f4139914322ee1c7c8ba42739b562fac250846f046205d4137c40b07de226205ec5291b564aac11b80bc80ab00441ae846f17d63e748b8841703d60fd402a40ff88de1e2207dc0fb04de03fc008882b0ffa406c0b383cd077103fe07f826f01f6004401a835f06d2112c051816302ce45147cf917b012a2ad413990608897004441584ed22fa0b648bd436981fe09bc07d803500220cdc430888d105623c4417835f0b860da43128b5b22890da68bf836902ce028a1b4d17f076a463207fc26f01f600d4008833710da20ac47f880906ba0d7c07f925508264d8c8c040ffa5962184446803506d211e422585c301fe46048c48167126503fe446886d029a1ae499380ff073a0ca4830444ba2fe452c6a7919286d349149348a5e85d316f417490130c4a4082174c5bd002220ac417902320261c7c810426f8ba203ec01a8011066e223441588f1105e16f42dd8053089611e43128f970ea2451a029c011066e22340298479248a05d48c483f51f4d014e008833b0f5a20ac417918723263e948a581a907ea12641318053042901961af87b3066e21b48c785410826078c0e38065072103ee158816701f6406c13780fb006a0ac40b38011066e21b41b7814d06d212ec3aa8b030b9e0ba43a18b1920c112ee158816700220cdc446882b11e21ff425d82590436087c3c7822122fe2f649a28baf0f6a182408190888977078c8be436981f600d4158816702c6004419b8861111a18041b48a5f073a2f7c5d78ddb20c10da623c85c322fd09be07d80350562059c008833706de053413782570b9d09be430888d002200d40a6860117be11e41198baf248a0e74194908a81f700d4158816702c6004419b838701f60da42de8861111a00441378755089611e4119817524ae0e7401b83ef0a0e02a41f692b10ca9112e008835d17be3e941ebc3f503520e0e02a837684df21844468011105623c48c68479046605d492b839d07de141c01b820907da1b24225868704de25aa1b4c0350562058c008833710c221b42de8383057208241ce93270466464a104c369006d03ee2dd81bb006a0ac40b18011066e22340a6863103ae03ec2de806101a640841bb8baf044203bc7f9406186be1ecc19b886d0826078c0e3839104b20184250821f24da1b0c03382d50bc61b7c10482da81f7004441580fb05b240721e5c4790b86408207dc01106be1ecc19b886d0a82104c0f181c707224d8c032c06504b2128407d80bf20d10e0e1eb85a9149e00dc2828369815217da06ac4bb01aa01d20cfd159202a0ed48aa4035879600d4006800909a23b4c07cc19f070605ea01ac3cb005a03e401a882b10120da428985c909fa16fc278868f08460554110822b04b2146410d90128a33171427645139e2a456426a901486d303e41e58035064e4924002802d0d8a13f42e185bd09e21a3c276836889fb3c8481084d5231900d607c83cb006a059c016882b0ffa04f427e85c509da034a27ec82b10122e640b3800510c20c9c9248423029a14fc64582b1079a13b41da84f78b8646321e6c3690b2500d6016882b101200d480d8f9f22fa4e8c0b183cd22aa171427ac39322f50f360028861064e492419d87ad191645fc2e1917b07ea06a45378ab4806b4a6c20583cd0b7e19942de800510c20c9c924835f0f6620ac404802d006a09b42dd84f519162bd419c44f5a042463483381c7046900d60a680350a7e457480a920b1322019412c8b1f20b500d62508d192042464c8c6923d04d2117c833846f006913c678d901b09aa45f2276c167076a20ac7d189810fe90da6008882b0ffa04f42e180d2856300441b442578ea6092c425878f18be0b54158825689c34afc07443cb81c20f2a26dc5f9064910261158318869f11e41a743cb89c203e4278840900de136c8a08f9b04560f2a204c4f109c203e427685c522a24504115840922c513c627080f91a9601bc41587fd027a059c8b144ed89c2136c07c44e181f216ec03785d10b7e312c8a880731f3611e43fc888d10c223cc68c925717aa08cc59085110a160fc41fa84e11d2635e2070c00d1f35014e070805289d310dc92b44e58b3201d2271c5f90de1136e8b184b382ce0da6415842310122c12142c22106ed08be1d9836882df36ac04284bf0966043a07cc16f01f208bc142916085e708ac20b42858b7616fc2e88631029a0bcc8a98bdd03ae3e740dd83f503d630141f3839725360e7497c8f18845f08bc07c408597d636ac2949285097e021207cc16f050a03e480c44d580120594266c433274503e60e3916f1732202407c8f9c82ff37540bf42858c6214a46d584a1050a0d0494280b309821344266901b1fe6404c0b3836a899b071c1da84cc89a300440068f98899b418434e9180898336ac25f8529250a2fac529869b0856169c314841f11310a1680b91631f3600341da416f82de4584016917282df05bc117c5bd0a5216ec2df8dab17d613040168285250a0216042854d0e1e08bc38444c197d611bc2e88ded1f364544006875082df05bc0169173005a14a41a08dab250a) (q (ReplayFast.packedGroup 6 0x69401a8ac3006a0c34195d0e7005a43ba186c11b012a05fe01a8ffd21ce412c0f1825904c605fc87942f39eea001c77f428b806a3ff20d2c03521c9046e01a90e9006a438c01a8ffd0516046c0d2814d006a3dd487590e505e643bc19580070b923bfc878830d21e61d546a48b031c1e412c12c8743095203f45a0430da1d60e1c253832d187223fc480886b0f9a1e4c9938b3f02aa0e74186904a865b1a940a6825904d20cb4825432b806a43ac17990ef00521bac1af92cb0b9243c419590f30eaa35245818e0f2096096438b432b866e21b441588ff094e126499386cb0a22142c1d483a71bdd0bce1e582448547104c41588dd1afa0912145c11b034a00d412dc36f1eea43ac00787f911c60e8c43083f506f243b42e1861c8237096c01a811a84b700d456181f586de3dd42de85bb0c3a1d4487641a5806a43a40d281f5006a3dd4872825b000e03e477f425b805a43bc57682458b8a43b20fac03521cd06960d2803521ce00b401a90e3158609147fe835d244608ec47881f504b2086c110836f21d6187487790f106f21f5c26642458f1e09647fe81f583c643ba0d2c035023600d4874803521ce2b0c1938005249216f41b7861d0b7a16ec3628f7f0ea2444a0cfc6670bc1041e237845b048902f62fc8fa28117098c1ed402584b6009202ac1a906ed00d602a80bd006a404c7a2901b001a059c11d84230ffa08ac992902100a7170c80e4035817a015402980350116067c083800d04761ff41e683ba833f1bac014913f09a23e64717915504760ed40b387fd0002349440f8339264a0c5412d81e1034a0bca045c03500a6015405e819f029a07d47cb8f9f02ce10740048ed305163e8c2e48fa5169a2b4c39c8f531f4e096406787550faa02dc19481030caa022c385428b8826071c4af836d05163d4c7d084a1080a25ec97b832b269a0a8a20ec16706be0ed46a78fa301463e9a0fac00d04761ff40fa83cd82ce4c9409f85c90b8a27ca179c8ad0f2107d68a285c90b8a45fc179917a833f44fc2689155033e0d7c0b38d4f0146457205ec05500a602f40fa42d384761ff20fad0151e8a406c0fa8369203107d600684b281bf149c11c40bd85a602f406f810786d23e7206fc055017a3e7c0b382d3006a0e1c0a685c9020e3e9425980091da607d47d38d4907963e8c58187551ea6383c25482590e86102c06f43cb882610720facf9f029a129c1578745073a0ca47a940bd85a601540298035017a07d20cac5c50b9214a40ca8bb11b562fac3b484f3091107d600681f5077745bc1b4c52924f109d60b39324817b00341af80bd0b8a09d458180a302ce45ec830841709520ba647283b084eb13b427a917c817b00341af87a1066e2234436882b11fe1ff401486eb017a1a3c266932504ea129c922849926c64c9c273852f0a2210342e485c51bde45ec365918684eb46047918069075a008a05ec00d066e2234436882b11fe20243fe80290dd6004c05e84a7248a12649b1932708de139c29785070a221034209839d0b9217141c28def075e100c3b892e1116222a439e85ff10de1ad40d4932504ea0eea05ec00d2302059c05e8cb485a7015402984d1056345540fac16701f7000405ec8e50845015602a80530b7e44fc7cc85bd0b76456c179915680ab014c07d805500a616fc78a8f9902ca0cfc2dd87fd264a455a032c2870205015602a8053006a01940fa85bd0b7e16ec8a98529017a0b4c2a09158817b454c05e905a83eb16fc0fa426f8aee4b820fac38722a614a4236846b046e12842798231081622645f085bd03e9015602980550069085e0068f4480ab015407dc5bf2029015602a85bf0b7613447cc9157082e088410d80ef04b2416c25483b080ab0154032c5bf09a1015602a85bf1f3200a419b888d10da20ac47f86eb0c6216fc2de85bb22ae45748ad8417094e4d8c24c9327248a1034208850b09ce01863418dee80ab0cdc032886d26c6104c2df915880a700d4029806100aa004407d405580c2014c02a8011006a20ac19b835f101221b443087a104de01cc10b820d0796034a137cee500220cdc436826f00221a3c78d8001099a37cc12c862d1e3d09be0088f231e261a3c265406180a6015401a8061056209bc77242b1806a0154029806105620ba4008827307990ba6008827306be45dc54e916e85630ba4030c68f0561014e02a8011006a01840298369089609cc773444b806a0154030805306d209be1d280110392222c137901886d300441b485bb05d2059425d835f09aa01cc05189811fb50ba600882731e31014e0308055002200d44158337105e23c444682e9002200d41af87a1066e2234436882b11e220bc404821700a616f42dd8f2108f218940ba8ed507ea3c9a029c5bd0b76014a030c055006a018422544bb9b562fac250846f1aaa4cbc106444b802209cc19b823b06be21b440487a120323c6410bc01102ca2b1c1d2831c80c3015401a82b102ca16f42dd81bb00c23bb47648eeb017f11e43c44061889635242de8011066e2234158816502c63c8423c8d19175e495c0ba84a10a0e0fbc11b83ed269a01843aa9283177e21ec5a282170aaa4a72030c14d03ae12ec0308259017e3bd2225c011056205942de8337111a16ec7908479089512ee0f18f1e889749140ba8ee107ea3cfa0f7c4ad097903ee225801104e6) (ReplayFast.packedGroup 6 0x98c0db90f2876f0b3c1a140d5813a05bc06a919122b200448948541070e05fc1abc2cf076d035604e816f01aa40942fe81b7201a3fdc1ab902281ab0354212c42b07a9035604e816f22be035409bc34120d5035600880d5225d02760b7809d21c645248a785fd1ab244fa04ec09d0a6a150c82784c727564c1c21283eb026e12342c445438a6a05bc87a842b0a7114d604e85350a830d048324535813a05bc29a8537002214e62fe8375064914de1a0905a813b14dc80f853702de06dc81290230bfa099404e83588a6f05bc29b8539036e423c167842b068643ca29cc16f0a6e14e48ac8011070e06dc1ae8327245620b43e1822b02fe0b3c0e6934b0a0e06ac8ff453982de14dc29c853d80220f5229cc16f036e074c215834322b914de87a91910a6b457c0088327105a0d7491587c304560ce465785c3232914ce13483de868711849a5416f8a5211640db8dab17d612fc1a1869b0b4e05bc20f83ec8a631dac0ae401b9006006c0af44cb82fa132a296d0fb00163c1a295c353252d14968cd90b3233244c41348f5e8a3f428452680fd16e114660038f2c8a03002c28044f189e21402289ceb91e1a001c7c444ed9ce613b212dc25b00222b12049c0931eae001c77945058a0a3cc40078ee08a0b001c0058fc68a033b4c0078f1489fb06041fd93851b9e057a27ac00b09e3001c7cc4357859e0d5a276cefd21b5132e123934f0682086c14bc321052e0d4c16e4435886a0de2260c861090912ee83583bd20c912de17d82dc82fb02d40be41f19ada07c2259c2db039e2622244c4691a92313c24386e90e9a005a242c4691b3e0e5219ac335052d116e13283b088af06d43cc84a104b20ec20b7c02d02dd0406016810088974eac280443d890a1222025c00f00950aee15d88a28867003c331442b89a22e8a20ec02d098100662158018816b171c05a406b88b201aa01dc6010075106e47681c0880b002c71e437b826a0072090c00f06f503ce09080f287ab08ec1fe43cda0160ec482a43bb88ae313a1c1c79f06b90e062e29146841b21ac98b820d1aa90d0e384890f0e1d0ca61948d18867b129c254907c865312841ce8328806b06a41fa8034865b1ef482d43299bb64ccc97b430d8eaa344408143038952016a160c6cb05810c061d28009000a2334430820d894221cc10642e382ce10cc9a942a38eaa261c5894291895a09a4388428b894225ea135c3550836317a133c4c712f5019603280a082071d545df870b0a8e1cea021c2590c7d00d61c1835c803b007401a908e803b040c01a801d06d22e8a00ec10306d2007401a810304e6439200ec10306d200d45d1803521ce040c2948035008611b49428ffd003a128425e90f280d701ac2de85bb0109095e007878c834b003c19c4103806a010c87440cb800e01a41d6816b00a348141ae4035806a014402190a506d24282028c03500860144852801104e501460288011006a032c824817f01aa3fda065c035008642940bf90a3213e18c426040c784560f6a028c0350086014406590a50a5211ac2378f6b018e270c85483f5119d032e0d28011006a010c852852908da11ac250846f07aa16ec8534051834a004401a80431ed64294294846d08d612ec84f84a108de3be411b8103214e16ec34889c321520e741fa8bd5119e216c11087ad1afe01440658b32834b010c01a90a50682428a087cdab113212dc261810e82ff428c01690aa80ff42d401690b68087010c03f908e8237098c3a7410382ce0564472862a80ff010c7b5807f001a010c11d87fd0b8a42a499281670b7e429a03fc00d00fe010c850800510c2046c08190a908f2128c088c1112159046e300834314be0e8c5a3407f80fe010c85180431ed600347fb802d0b7e42ac1da90a681ab09840f1407f81aa010c85080432146010c03f8ff70022001444686c5215642b41da81118b7a429a06ac04301aa04447fc90bb1eda00b4006823b2182202426a83b51d863bec85f89f12189044602180111fee428c01690ab07260ed45a340d580860354008800d1ed9035606a80431fee428c7b5909f1df200b40b2806921561d4c9d181c710122a0c3d3822105c6007a06ac043214211640a690a3213e00b40678a9f0ea6095c62f90ad044211e430390a90222046c1f68425083e03541808a528237342429085271686035424f411187de0f9c19e929b0879040e85487891ed5010e22c828b04ce06940bf811b041600d408185bf1eea001c77f826b2096098425480fd022233d44a7804321dd09ae0a683290b92033c1ce826b21de0e0404b85590d2d09ae20981c7162a2d2412c8b1e8207099c0d2817f070e046c1058035029a3dd48798007094e3bfc081904b052a135c5ff8b6a8207098c253820b029a033c2e4826b0ef60a4418185551a12040c3874267823605fc0d280351ffa00d4415882f06be053413385bf21d60a8c87787550b92028c0b1816b1dfe0c3412c8743042a0fac1618bbe861b1d543ea8e0f059a2d92151c1c70545099e01a90f306be0dbc6a78aee84b73ffc0078f42834b00d45d181a483eb43f40078f80834b05fc01a90e503ea096a0bfc11b034a00d40bf832b006a099c7ba8ffd21ce001c0e380fd12be3bfc4a7840b07864c8a133c035029a3dd482590e7000e16fc1338efe82ff00d4195803502fe09840f18ffc834b))))) (q (q (q (ReplayFast.packedGroup 6 0x43ac00c90d88103121c13e4019803243a48728049874616e4250846908de10ac21a4019803a43a484790f5028a3bfc2e490f11ffa3ad404086a5013e171407e833921da006438a8f7503762dbc93c804907d22ee2040cffd211e43cc148904b019e49e4040897a852303f41484145875a0b44177832510d622bc3c9814507190b1620987bc8083010487541fd8826222a020d0e321de439c86c81fd0082007422c908f1ffa43d428a84130efe341c152c065209501067fe80411dfd07f687390e921b2438c0fe829d892249e423483e909420c3c1c241fd83fa43ec88783a31efa003c13341fda1d60a7415290e503fa137482542a5a1ca0e8c84782c5054a096a14ec01d03360f7414e900b00823c2214ec01d05ee0a7417290e506160e8c152825b04cd0a76286829d1dc6104c0018f0086173fc40208eee85ef3bdc7fa816b09050b1687283a304ce43920fec3a3003a058c15a8199109e0d341aa81fd05ba087410f825902aa327c4048801094221ac98b88af08d22a0492a86891c4e0fbc3179004854b104c937429d875a05ac5f8829d22322a7415e429d853a010620981c700810a76805873f201109b61d688cc84cf0d744669223085907d68ad85c322ad07c6222932483c7052462a843483af0034095402b878601ac9c983970aea00ac2d48182836f46342e19184836b09b4579828d006228420c1c4f90b420d9a0b7c259061504de17a924906b22d641f1412b845611f208ac2211b7502760358344812709ac52882bb17390216067849680ff39f4193407b805a456203cd1951c5243d2035c079005a01ac0b781b7099501e61a080791fee01e48098079005a06dc80f807900f63fcc16785fd00f212748114079813a024c03f8085022a0d04016905720ca41ac2fe8079075d045603f8536812701fc049834120b1024e04281b700fe00b4035834109fa024c832853920d501fe0db807f215e0214095807f22ba4534016811504762024896835718d2480208ac00f1f4d01fe0168085025601fc84d90b10a6642aa03fc12b010a00b403f823b1012045488e829d1d6d045613283b7026e44ba03fc0fd00fe00b4042812b0306003c7cb809b052a0b7c13281b50bde0bdc08a8113192232642cc834b0d4e313c3728c9680ff0214016920f013633e425083870256060c14a81d703c607c485c909d00fe09a414e873f187907c604d806b005a021409582950306128467c81e31ed6003c1a185c10b96001448082650b8e0ce4856802f18722b920f1c0fd036a003c22d84bd223906d616f85ef25da2e2a0c1c53f01360a540eb82df0306074c17b8cf9189230ec3568c40825701ac04d84fd0f52026c0da88a70256020495582e1083e0e5c22683ec81031474040412b95c24a5a042c12b0109060e0eb853f0d4a147c2924085805a01ac22c85c7010904ae2e5806a82030b3c23040af815e27d2062c0c503e102e637b86b080d7027403540b382d6133204ec2a501660f9c1cd406b80d6096c04e802d07aa407a04ec06b0a82409203dc02d02de4092035c12b03c601ac03d809c813f412c17290f2813b43cc942801d0a3a43cc87284c502020014260407b82560e1c1958387013a00b475a812b03c6027c03d801d0d4a14340a681c70e7e412c26392170172075c37d8b7b07d601dc62b839500ae1154542407b803a1a94286832b0bfa01ea04fc12b03c6023600e90f480d7078c00e812b013a3ad4016808d03ea1314942806b091102360f1812b030501ee134814d038e1cfc91e807b100a128493a846d08d2141c38082c3043a02340eb8ad5013e2dea0c1c01d030600b416283b50a5a099c82743b587be096492f904a858b00740c183870a660caa0f1c12b013a10740f190e1005a109486f4297864a10ac00241e3813a04ac20e842b005a06d43cc8821094209640f18297077a20840d6905308ae425a14bc8212126115c82741e3879a42620c1d0ff001e3e0a09bc1e3232104ae09b812a80d701ac262928508d21474080890b26d20f1209bc1b50ff612fc09b818305c104de20f92b2825702742a0840f025604dc008802d0a86463c1da9180826f04ac20780110976150489684c5250a001428e886102021212095c09d0a8212ec20782970a8212ec2078545013a04dc0168eb5025645f483083df04b2497a095c09d1d6a00b40b3812b0bfa4194263921724be02e423482590df611bc1f582c500ee0e541e38f1e8a8b0d0482b450da41e14343b0429781361a94008802d0a8a151c299826922fa0a5c3ed4547805a3acc19c45458d4a026c0089183225e2cdc14bc22104360a5c10e4543898a4a14244c5230911103e25d8541005a14fc8af911f22b245545cc85fd081d12ee2a0809d035a20842a18011097642bc22b90688977150c008879904b206d42508821005a12ec22b879904b206d4250838721620ef40bf4543904206b42a190c520fa115c0068fc68a871e6412c81b509422084016854320f20ef483f45438f3209640da84a1005a150c22b90c1077a431a2a1c00d1f860ef47e44541883a027229ac00b03c50276016809c88c3118445e4483838e17f408240d584561c54241409d81aa452406a90e301aa02740b7914f0a6a44fc00885fd075d0f161e280768a6b453c29e913081ab02740b7838701aa0cac7fe90f521b2071c84782cf246a) (q (ReplayFast.packedGroup 6 0x1b6c259422f8a5210f45f541e380d201420ecc011001a3eea066d0f9001e3dea00dc01b02c100f601e9141007a0764871913f019a452c2e19147180e00b48a484e31f2d03360359143019a44fa0ecc03d01f23c4c8718009030b00b48a48393070104964158127067100f601e81d921ca439c03590e9065600b40f187f321d6423c2158095209612940678dd105ce43cc197839d045e170c0928367030a200a117d0e500d643a4878861d1122049c21a41e39d7201ac8748375111a218464590f10b860eba0ecc03d21ce03e477f832b1eea001c12241d79ea612d482d403d807a075c0ec80f908ae119c76941d99f36075e01e800d03ae03e40ec81e283eb172481041e3801a00b42e4918d072617148c341d988ce00b478f83390bf2171478e41d7807a075c2e491688257057c40182bb034100f6242803d02563e740ec8f991da635ec7d285c31f4200b42de8fa3045e3e7a0ecc7f3005a3e7c7d1842b1f323dac6bd80951f4a3d4c2e180cf05ce3e841ce84190bf2061612c81e282573e6c01ec485007a04ac0c28f1508ce0cfc8ad81f50ffa06a46a281b58b7a45520c2c185036a076401685c30b7a0dc480e901f09c6406a1b8c37107ea0e6478f84e31e350dc60068f1d070645ea0ecc00d1e424084027c06906760d7c1ae800504761eb43d0922b192620bc3e18221009d06d60c290191e3245d42e1848922e106166bd84671e3104ae01e800d005a06148ac812b072607d20c2c03d0fe612141b88d7b030a02540bf90a7215a138c2e190a8830b00b43f9849d0b8612d40da80cf1ba20cbc0928355100606145688988824b076416d816104a61cbc09292e4896b418483284e320c5127683383d3019e0b9c6e8839d092e11bc24f92110b2e128403a43718fe600b4006916f22e604ac8ba85c309c645c201ec00d22a2405c01e8f1706be1e84219916304d716f42339168807b12148b091512146025482e803d22d216f48b180cf001a374419785c322ca01bc1fa84e322ce12cc1aa8253173a02440b180ed179e4c9201ec0cf001a19f4115826b173a058c4bc803d0ffa0964929881525ed013e2378099012e03b4060804f06e200821c1c383086512261fa8398890b01ac7cd800d00d62fac249812b22d100d60068034888b11146a2446180d6439a22bc5c91f49113674a9064884f035c8a44425a32e17f48c7441fa32a17f48c643bd995e0ef220ec2d31a890fe600883f8882b1d4c259440f8f2e1bfc52c43f980123caa05ec0bd1f410f9e25388ee87c73c742fc8f1e87bf42ac2fc90a8879b45bc12c88b71e310f1e7548338876b2f0410a42af876a42aa0c4c3ad02e60aba06bc5fd229d00e6570883d031200e406b84fb096100ce46b8032878b000c873422f82e608ba1ded1850bf646421dac5fd21610ebe1b383388737001429d43978506006c697403380662b8416d43959d8648cc9a143678bf243b2122c3390bf209121a5c3a5084d09962de808c809711e402541bf84ca2cfa050c28d121203c2046c28d01e22bcc40184b5016d000e87780a1000602346d58ffd085612841994003811a439402090f501423ff42098003121a12840df846c868312b4486433180160e94187c2bd24320e3c9a88434858b11ac71b846c8513033c26482c512f6148c4fa41fd899203c4162857315310636250846f0d21028687790e90142412c046818c83ab4904168418d885604a47fe40a1814243a2077c0cf116e06346d08289137e00ca050c1d504160e1c0fe81ad01de028486c8019058600742dd824b068107f687984a703fa436400e90f5061e3ff20fed0f3094e07f40468f7521ca0a0c45b825721d507560fe808d21c610ac1a590f3122e01042fc801d21da436414680f103aa170c42f88031c1e0cc40ec434b811a10ac2538ffd0667104c11841fd83fa43ba18ec4a105ad07f604690e51dfe0e9400581fd1ff90b5e14682d715e50b16264846c840b1724102408da1de17140464291800e09b2046c5c921da17e4046831d21e20ccc87482c51ffa0a4420983c10f7a12848258a9901e20a3493381e902ed0a4687590e921da17e41628ffd052203c420981c306d90cce1b4908f21ea0b3c7fe83f906662432094c4130251023604690e2863b436487785bf06390d1637c908e863b171487590ed07963ff2046c08d035a0c721a0d08f21d243c487a90ed0a2a0fe218ec38704160c2e2df8018811b16fc04642c5861643ba046c20b070e0064046804106d243bc87485c505890c3e20981c70c91023604681ad21d617242e290e906163824849911722321b2c3d884a7167a1d2c51a82f524a6118c23b8473074e23f42888dee86170b1487442e588264d8a162d0ed21e63ff425383c0852343bc82582c51ff902362489279104211a4182831f0a461bec0d684d88033006404690dd003a44142fe832a850f05ac14f408da1b20064871808d0bf60a1c33e8be6850f0b9414890e921d64394878861d074636cc5d084a1094e412c879828708290b9617290eb21ca0e8c215826685ef17ec87642e5803a0a9687a82918bf60912020d0f50bfa43ba00cc0410032027e318832a8033010487190d900323ff404f90ea828b145424c409f864a1e4c16892530f4e21ac00e90f5211e3dd459e92a1013e43cc25482a51dfd027e1d6816b000e0c741c64019a1c6) (ReplayFast.packedGroup 6 0x9940c1c75504d6215c2d085a907a2060c9708187032509960d991471f2e453402a822104c90a862e28141007a0a3658087aa841f083c136cd53203d05062e2826d028200f42e4822f0c8a00143fe882f0f861fac19289f30bf64652136c5c5007a05043d583690779083e23290208283050401e86450b921ff441787eb204105062e2803d041e19143fe81cb028208ac2e49174841f083c027803d0c8a1ff441787c3044608843f586d504da1724856426d8b7e191441787fd0fd60dbc009804d0b92191441787fd0fd60c9c3f08005111a09b48338043232909b6322882f0ffa1fac1c38265232609ae25782b31036134c2ba8d9c84cb0014446886d0932129c22f9363264e141c237840b073a0fb415080990e1e0bf496a420f841e094e19c8227956645ca107c04f007a191400287fd105e07ac2e481ed8fd646320f5c86d0826136c17289f720c602848c441cb83d645c20dacd0b228506ce8a785fb228d069e34d887a831b465c2fd9188830b3ea42fd805e811321ec2a692e0809f02245738089009e404a053c3ad091d013e0448f13007a029c027913e82f72fac0c68daa809f3e5c244804f228e16ec8a24107886208ca053c0891e2600f47cb804f0b7e4512027c3ad009d022606e80891fee022401e80a7020e3b9424d85c9202a0e9418785c30b05041e0538089007a406477285c9202a02547f985bd04ca406c81184a704d9029e0448ee5204208ac7a28417084640740b9808d8b76406a044c03d011a0224180803d014e0dd443685c90b7a0eec8aa40a78c8a20bc3fe80a70fd6456a053c645105e1ff43f580a7075a16fc8bf40a78b7e45fc0278fa4811302240538f1506ea21842e185bd1e3a3c6c2518ed2811b0234852808d020e00f48508ef9074a05ec8248185215e2bcc132816311a642b20c2c387123623320bdc3a50d51023601e810702f602348a98f9d00a612245ee408d834e170c1ba888d10da06cc0c282b70b7a02348c484891f4d061633e838714b638bc0c2826522b906ce0d980950392418c1fa8f5283670dd4436905b095237640da41a7834e1804233915b1f4a014c5ef41a788ce456c8c384891f4905ee78c803d0c8a20bc3fe837510da041c78a80951de21fac79085bd1e36023435c8f22820f00f4053817b0b92041a0bdc5c902f6119c8ba417b86ea2234436836f070e296c0bd847d044208ac72d918d030a464c0d39195059e035a0d3c5eb0b7e419c17c917e830b12649b19327248a142c288840d07564b4a0bdc6450826208c2e282d90b7e45ea083c4672159031e2de9060814f1724044404d864e1f2c07e89ed009a25a2044c645105e1ff43f58f20809b12a42858089014d00f602690e7009a438c026803d020e031c7fe806b21d203e4215832b211e387484785150366412c252836121e5041e016804d1ffa00f402680c700d6041c20d8005064e2234874908f0fc220b470e81b30086412a083c03d009a3bfc2df801b04b2423c70e8215105e08ec076c0071ee9031e026803d21e9013602680c7228103a6078828d016d01ee3f0882d00f5031e02680c7202d035e19d87df0a2a0e6c083880a818f035c2de80d7009a03a42df81d9116e0964063916881d3013406b826b1e2d035e0268f9b01d2458401e80d722a20aac16f80ed045645a42e181ab22ca01bc0dd83e907ea306a076cf9b001a08ec10740d7809a3e6c01e85c9055645a448280d681d3013401e916d01d207640bd80eb22a2428c1558515012a10e482e9169019e00e465f84b304a6025c048846f01da1384747417b9e2e3e6c8b1805322a105b628183e081d7487c19c40e9807a01348b680e908fe3e6a074c5fb01af17148b24053801a0e0a026c04d007a00b4029914901ae3562029c05301f244fa029d13f15ce0612026c03d009a00b4029901e80f74924021405380d601ec02990191af616f4810405380d6406c80c8d7b20423d14271805280f700b480f807b202a16fc2e288252036034c222407b80f61fcc772407ba02a171480d8ee501a640741b183ef02f5010e16785152542010c10a404f82e6078a026c04d007a03a43f9804f00d61fcc1fc802d00d60f1a027c02d009a00f4075807b00223c7c0278fa281d705b429e81a68087010c07541a780223c940278fa882db3c5419f813787fa457a074c02d009a01ac01e80e922a63aa46ac40e9809a00b401e816d01d245648c88d7b231a05fc04a82cf0a2a419454f918f026e170c1de40e9834e00440f68fa90bfa0bac16881cb0fbe323c110846f01323dac2f780ed0a2a03a20f6c1a70a7a35ec8c1919509c6170c8c541a7a2be17f423f8f9882db00b40b691591e3e45f400883b302e6078c7d1416d805a006c12c816d05ce3ea47cf85fd002201ac01382bd05a20c940e583590f4222fc98b878b0446089c1658ed3076605cc07984051a8a008c2f085df034e07b43b88e0685cf14f40088f250706460a0b6d15f03820f52079c17307660b4419282ef262e1e2c457892c809b16fc01e802d0b8a013402f800d077a0ce2026c03d01f2013406ec00d00123b4a026c02d009a0e4c7d1404d805a06a4173841d00d20e6419f833b06ee2b941fb87fd105e23543d692890446089c09e8617009a058c0b6815f02ba09640e1821500ba0c4406e80f285cf00b4792801b04b20df477c42458072))) (q (ReplayFast.packedGroup 6 0x28410a821321d6412c12c8221031603f445b8b1d042100c601c803321ca00c48478039008e00f43228e1d105e085412c816102be22dc0b1805d016e03041a58efe80bb387403390550686446a018c039211e00f401c8033008e439416f864506ea3874417886d042a0964401816102be017405b8ae1057e068401890f321d60e8c1c786ab1985017670e805d00cf43cc1db904a80bb444482a911b0746019a021c043006610aa021c03d0072011c8748645000a0c9c417888d0fc243d402e8043211d019e256891d269501363aa808908d5011e01e8039008e00cc872842b04e5011e01c8033008e43942dd85bd1eea18743c490ec808f00f401c80470b8600cc033804d001e3da40fc800f0006025406680f71e9e49c42f58f8080cf00f401c80470b860014430804d21d243ac5ad90f0809b00cc01c90e4808f00f401c803321ca43ac87683a315723dd2019c067009a0814019803d0072000c16f85bf0b8a1b6c0898129037643d47ba908f20960b3c53680fd06721f84072804716c5019e2e280390b9200cc87a90e921da0d14878405da1ea43a4847904b059e15ea019c5c5006500fe06f80e2806700f401c80ed009a16fc01e8039070e000c09e86db0b921bac0198dd1096600fc16882bd10d623dc0018631070e43a452d90f321e203a4875403f86aa43cc0678497173a11bc0b190e921da43c487592450d96221444188bf116a17743018686806701342df803d00720e1c001813d0db6044c0a1904b211e000c46081cf03860e1c26b81bb01fa05043e4928900ba019c019835305262cc47c0910b007e2da20a1c35f2596412c8478141837e43ca09ec5c90b7e060a026c03905e600e402685c5067204a617b90f4809b013401e803901db08bc001404d809a00e407680391dfd0136026803d007219142e290f5026643b2026c03d007243a400185c91dfe013487985eb0b7e412c17c90ea809b0d7c90c84a70b7e37648754039809a085c01c404d809a00e40068f9681d3129c51a874b03624d8c35783a9074e11dc2088de880bf12a4950404d80720134074805f085503c600685ef001a013c18b800d08ad03a61b4842a809b00e42158039009a017e02f800d0bde0c5c22b4099a2ae17ec8af40859f3a3e9c7d48b3d1ed5017e00685c5009f3e842fd8fa8809b00e4027803d009a10ac006805f0c020e1c2df85c9010a060c7ce8f9f1f46104c1b687bd038603c47a940858b7e180400681830179013601c842b009e00e401e85bf0b9200340268f531ba200347ce8fa71f3e3e94042822b092901367ce8fa71f3e2b747d240398072404c01e8039009a170c810822b01d1013601e8039009a01e62c187aa809b00f40a08039009a09cc80a404d8072404c01e804f0072013403c90191fee025404c85bd0b861b6c0698f451fe6407480d8dd107ea0e8c25981930531026604c902106ca4072077c8fd05860f9a03cc04d007200f403c90190b8602662dd901b204208ac3f68b5a80f300e402680790b7a406c136901d0de23d1203cc039041d01360a09015007301e401c8099009a00f42dd914501530014050c861074610b44664099809a013c01c803d00f2450c2dd800510c2223443680a90b860264050907116b641ba054c00510da451435c914c81332fd45d791a280f301340a0913e809b01e4027804d007200f40a085c30b76191400287fd105e23243e887eb044245fc430886d070e17441d18143071a297c1f7840b08de0fb404b809901b234242aa83070c5e197433480a90bbe0f649be4079807200f40a086450ffa20bc3f585c322b50136077804d007a013c3228079105e1ff40f5800510c20e8c0d788cc80f300144368645105e0ccc92a84a10a7a313c6d5807905e2460a077c03d009e00e402681290c8a20bc3fe813d01de1f0c2e1838a81df42ac8be809501dd04f6002886122e62d6c27b41298c020014436925501d208ac5ef40e98c8a1f42026c03d0282013c0268645105e456419984a1189e36ac8ad81d31a2d0136002886d22a6456409482e50666416c8ae84a116a900e6026803d009e050401c80e9027a19143fe882f0fd63e848c385bd189e45ec2508256827b00f40278141007203a432287fd105e1fac01a8fa50b7a124c6278f9f17d612840c285b881d3455c32287fd05b245641af92cb027a058c0ae81cf01d104f69928f9881d3057c5ce82590182033c82d93a7214100e601c804d828244fc8a3835d07ae3e5a01cc187009a013c01e8141070e191419c87fd105e077c3f591750b7a1b6c0e5813d02c605740af81cf04b20854161824500722e7439780cf159a1c2a026c03d009e050432287fd105e1f0c11087eb06ba01340eb90a9230e025483180cf01d2025c2de918908de49fa0ebc387006a3dac7d285bd012a3e7c1228f531266064e1aa80cf1635013632287fd105e1f0c11187eb002642848ab8f99009a4c940c9905a830f0504027803d030e094a077c0ef20c9061e32287fd105e061c0eb81eba2fa16f40f641d7800a07aa0c3c33915ea0f7c04a83bd06ba488c1af92190ba2495435c83a30286463c44588cd07de102c25083ed0a4e13fc0eb41418b8a05040c3803d04d608bc132426b8b8a0a320c3c5c50b92061a132c1b30671061e0a0804f054200f40c383388327058c0678530830f450c0d985bf070e) (q (ReplayFast.packedGroup 6 0x171403f890d230901fe8fe807f1fd202e6006800480db065421580de80ab180404d80150062010c0198031095a0154036890d215501b61e090d680ab12b402a8fa9121a3e8a02ac00d05d20152021c06b0a522fac6d58195058a1cd427985970b3601b2019c031002a01ac410905d006600c400a81ad008500ce01880150066031c069801100d645b48518005120203946f68d730d960ce43cc8259017203d2072c5fb1ab1034e01880150066031c035916d22a21714913916502660ce419f800d01063c5a063c6a5012b2084035852917d636ac11782c50e6a13cc2cb859b0eb22154036408980d64542021c06b22d500ce0448033002a00440214089806600c400a8eb5011201ac5f5905d011b0a0c52a4089835a026c008806180d614a45f58dab058a11bc21d8218806700c400a8033008600340358f9a808701ac0754033806606b40358195235900ce352806b032a454200ac015203200c400a8061006200cc00880150086054441090a5000a417c43684ad1be635541e683b08087005480c8043002a00c4410905e808700540198031008601840089173000a01fe4368af880870054018804300c306b48bb4043802a00cc008804322c245cc00283250476049c2fc8bdc808745cc1c98d66802b010c0308033002200c403f8015012a022423c810707360e8c1d2808c812b00442538bdb045a0e8c046886520923be40f390a6811b3c948c181e720d5005600a8821035a41a2044c1ad215d00560088089094e21948248015215902268ca801520d501fe0218033002201fc21b8bae80ff010c0308033002201fc4f68515000a21b45fa811080ff00144368bf5232a16f48c14043808600b480b8043005a00cc0188095006206b4016916b005a004402390a280c3010c019801100624ef4410806100fe408c7f980d3203616f4091902080ff4ef400880279042009c03f90690da2129c436888d0d723464063906680ff1bac03f90af1bca12a42ca89e7119a08c423a8471073e104428d407f8da20224436888d17ea2ebc8c085bd232501860169017002200b49de882122d6428c82e80fd0956048c030807e808700c40d68031008600cc046801101ca03b64108ff281cb0ce413685bb2036034e1d186a8811b00c404680d301c7208483240d3802220840699068811b0044046918f011242aa046c4a900220cca021c031035a010c019902300621e6412c8821203e3fcc255808d204216f42e1901b04da407407984e301063b92046c8170ac20234136406183e645a2023c4ab008d010e0188033008600cc0188061012b208482e406180222084832876720ce170c1c9906280870044021916b231e1d9c8c985c307264622021c12309560ce404d879904b20ec402185c307bd00ce030915300c2405401881ad00c210ac03080330062025407180e481d304bc7df40e5a2ba0c9c92484a722be4a8485040e38ea6208419e92b5101608c4283840b07da1e6402e92d504e24a7416d824b2472211c2e7409580c200cc04a80df8666456206ec3a909164b4a069c2e50da221b2053d1590bfa457a04ac4a722b90186030808f81ba0034041803080c3018404785c504a600c402e81df0671023e01881ad0b8a00cc03080950062029c047803103be417c19282830f16057c0e58d46811f00cc03085c9011d029e9de85c91042417c047cf1922ee2bec0479174812b01842e28252811f12b4160407980620a0c09540618066029c03085c50b7e00c436d808f01a601e43cc827109660a146bf408f8062017419c80df10420382030c0a700661714030826d0f55018601881ad00c217141de87aa80c300c42e283390dd602541ef80bd094e202c3688231119a144428583330b2a24042068981104217243cc84e701120ddc846808f00c1029e0198067014e16fc2e48ee52046406c0c49020814f16fc053803081c341ac2fd906281bf12a42e280471669029e2e488210da2037c465906920c23bc4053906681bf0e1c2f986a9259617d45eb8716812b46242fc918e8113129c023cbd7076100ce019804701c1017695a879904e21052023c047085600ca023c033001200c40d6802b1dca00b4023402b904200aa023c0330b7e00c40d68009008e01740158f18808f00cc2df8031035a0174015801b04b2003400485bf0b923b6c7658ee11d9a1ca476f40338066405c0168033202a16fc80c8031035a17141368821203e406c80e90231fe612ac20c8259080207d2019c08922c2019c0448033008e02dc04a40cda2da3e6c8b2922703e102de4108030812b18c482e916d22d605fc28a89e6811300b40194067835a00c202ec031072e34bc141885f03d205dc0524047806200cc016882117fe45442df802d10424ef431885c909ae458c8b5817f22c245a482e86cb095603f43948bc304b22cbc3714033806600c42df9153214206b43cc882122ba096401e905a806700cc19c4043a2ea419c856803d89560ec2019c033007217148aa4039972645ea019c0330b86172457a4033806200cc01c8af501f22972019c031006600e62e2915122b2456c8a981ad024a4572019c03107be00cc8b2918522e2461c0d68125231100ce01885f9035a1e641cb917320ca46348c782590e5100c601c90e300723ff4019842b007a00e40218047006600c40fe908f0c8a20bc70e837521ca) (ReplayFast.packedGroup 6 0x20ea032c06523120514854408f82ce0eb414f918909720c4c25084a90d9210a4070408582ce0bbc184922b04b23e84006879b027d00962df8085006602b405b80250bf6013c0699182804b0dbc08682ef064a48ac3c98831004a1724047814d0126037c58785ab22fd037e83090671ea6059c09d4093819e024a047d14504ea3e5a012c3250f260bbc457922b0f3e1a3c0478105047a4c9418a8f971da64d5401240c7a29e460c587906a810b16fc019808503be45bc7ce81cb05de059c9c44085806602b42df80b7018e037c2fd8085001a1eaa042c2f52492021402f8f6a81bf460c7d480d382ce00341699324810b3d4c0328084818f172434780c70bf61f6417f922b264a3b4a063c68f230646547928fa900120eb425c829f0352162c18984a10be2465a05bd16d22c2458c2fd87d902ce48ac9928f9a815b00cc2df802d01f2027e34783bd05de04149158095264a34944fd918b0906461204acfa3038e3d12047cf1b22f609fc7cf408d819e0cd2041c5cd006501fe016914880f3002420e406da77a025202dc00703c501261fd8002802b04d400a40478ff20282018c06b041600c2019c05b005600cc873801d008e1724215802d00820ce2023c01d008e0122030c00f1055011e023802d008243d4192800505ea492417983c30fc611bc747908e808f439c019c03321d2000c86c801d008d01761318d4f0d7220a4442886901de22f2023c05d008e0e1c00180610b7a0062030c5c302520182033c2d110d60e3c1b9851680c310ac48b405d8b92011e00190d9003a00cc8748047009300cc87a861d08560e6c8474047806643a487880470b8a43d41a290ec808f0e1c01980030092011c874801921c616ec09482d105ea494c46290f121ca43d48768baf0e2a412c217934480b700cc87440498066011c02490e921e604a425390e5102e43c2024c003070e00c2023c003070e0c2a019c46100660da4019804702520a72023c5c5006701ac87380030066007486c4033806604a414b40338066439201ec487063d00ce01e80030b7600cc875842b004d00f601e90e48087098c256805a807b16ec02490ea806701ac09480318b760062015c00321b1009e1ba80a0803714a45f581a70099000e00a8ffd0062000c00d81ad0065006e00a806b078a01ac0018015006206b487388210b8a43cc825822f025216fc2e482d110d60bd43e584ad007a42548488bd70801000e00a8ffd003600548748003002a1182001c01521ca0054018802b002a000c0338031004e011c04a90f30086423a023c00f01063ae2021c00506be21b4965803d833a2cfc2058259043e49b408e886705b9009e00a90e9003700c40d680151ffa005487984590036009c01984a7002a423c215803c8037005404f801a804f00c400a801b0066017404f90e51d72009a019c0151ffa00548748033002a43ca019c5bf0062005401580330086005453a85c921ce0a9419287cf01360054018879904b202b438b844916521b2c84840438066006c018805d002a29d400a80310f32096484782f3076100ce016801a80572084825401b803600547fe401b803610ac019801500620c6c015403380622084019403d90ca43d2019c01b002a00c420d802ba11e43a487980472095006e00a80030062006c01590e6803700542df807921d20bcc84790f30036412c12c803c802b00c40d6807f006601b4021801500c2405481184ad011a160c2dd901b04ae3d12046cd592029010e036803304b6026c018801500d614a46d580430e6a0fb425085bb07de405480b8819203501fe01980ed006101b62e2806d00660054117808f0b060ce2036c08f00660054018819511361eac030c06b202d00ce01881ad0065015600881c08067018405b8031002a01544108033011e01b4250846d0a4601fc250846908de208483485c30b8a16ec046906720b6418420583890d961a2c46485db0f321974737865280db00cc0308031002a208405b9069011e01b403fc0e1067101b641085c50b7601fc82d906108ba23fa030c0b7006600c400a808f00c21284256846908da42bc8cb846f0a0e00140e6864511e60b0c10e82210d42464c34686f305a101860198031016e023c03090af067242c459a85fb0b8617145a390ad214237cc43488fd00d902de0188015012a0152046c5c50b76416c83080110d3101fe41085c30b76419c830806d97ae30e202ac031035a00c400a8eb500aa01fc2508a9320ca01540198031002a3ad403f84a1152611a4237806d08260234008869307460e94834906b20c23bc41038350811b015401880151d6a01fc2508a9308d2124482d407f8062005401980551d6a01b403f80e300223ad403681e510c621ac915808d050609dc207408d87fa41aa03fc05500fe02dc832407f8066079443581370b8a0ef4168406d97d636ac0ca846f094202340218f5320b616ec085906080c30ec412c821b043e49b411082dd08460c8c0b1815a80ab00c40d68055006600540308011231e42bc209823506022bc40e18f231b424602030c01500c212842348055141901860198055231e104c118800d1f4d015602a8011006600540308011095a01b448690ab000a0ec46ac8301014209643d188b722f901b625683332321018604d806080ab015401984ad00620054036807f22be0d048ac407f895a)))) (q (q (ReplayFast.packedGroup 6 0x924032408d9be64cbc38e406f8356090c12382371672171c970821b0c42221a030c0251b56128403580190b820b44030808f057a48646f9805c80c30af490c82d10b8200940358019227e023c012824317d6121c6d585c70a5206ac970857705c212840358019071e01bc325839d012608e4278806509b101760d28f9e80af003c0234025804a091c10d82590b8e017402b802d0166406415e9213247a45ca02bc02500ba0184123821b04b217040a6916f22c2027440492af2416055478c81c302c6052c2e3934f05aa091c10d8753011a015c0de409d8032454c2e0916f0b8e45c498b809589463e72030c5c10b8e45c48b7916122e60f2c80c402580ba00948a1405d80c2017404a809e809742a4856804b1ed50256123821b04b217042e385cb0032025405680a3005a09b41f1809d167202dc05e80c1001e0f7c07e82a88147028c92640ad805a00e204ac24705a20af4909821b04b200b490587dd0129028e005882a813f018402e8025013e171c8a3409f80fe17e4048c2d10fba3e5a030c0610b8e172c051406180ba027c3a982470436171c2e080610b82171c2e5813501220e8c05680bd1f4a11e45d081db1ea62c0c06540ad801e2ae40838be680c30b4400c80611ed63d141689317057a4b2c1928259048e1b4438b8c5f0a02033c056409f8b8e017401285cb0b82404c8a39145228206d41d183cb1b662e948a484a1094e41648a6809f0eaa4a0c663816b002e09ec16681711e2616a4527405d80ba00942e3801901a6091c071802d15e9038e10d8259003205341928793005a14fc90540d3803244fa02ec02501a600640a6913f048e1d4c9a7821b05aa0174046c08d18bd037e278882a81a7171c02e85c10032053489f82470ea635249c082db031e052c5968201162601bc8a8405d803245442e080b0804b017401280cd8b8e02cc00c8ab0817f003c7ce40b3805a089a048c5c122f63e7c05f8cb0804b0174012809102ae00b42e380b705a21f747a9409180ba009400c814d005a14fc04840afa2aa40548ad915d0e524282048c5c715ea0af490992f520b5022e2788338804b170402e8019015e00b40458025153e0f4c04882211f4e3e8c1ca8f44804b00b400c80251f4e3e8c7a28ed304c614d2045c05d0b8202bc016801901662a7c1e9809104420954007808b001e4604811918f232608ec2668479020e23c43eb40b3805a0064012800f026a08ec193835d1012492491180b301164d5411081630296068c0668c8b07ea2f9a059d1811e46408c55f918e815f170402e8019005a02bc54f83d30122088480a9159072a4572048c0cf012e02442a78d20815f006401680ae804b171c01240afa2aa3c54278901501664562012c4cf0b96009412080af08950336007812106b901762e3805c818f2d6c19b886080bb172c02e409f87461d5404f825925061b0425086c91bbe37ca04fc155193e200425088af033d017600c805d010b027c8b0405d8b820214063805d22e245bc1d18aba80bb032c02e917f22f611e43c48f9e819746048c483a315723e9a063c0850b82006452d915d22a6456c7179155018e098c253811b1052221490482151872117c2318225045223fc480852f08e6156c435879321424c9c9aa82c9074e05a442940c7a2ba454c6a79154816f41942fc9062815b3d4c83084a320c5021604291610147006404fd16922ca454405f8f9a811f3e6c3ee9150810b170400c809f010a02b4058808f1da63e7c7ce8fa50016028a047c00f011d028e5ad816b01462162047c75504760d7c404882f011e028a058d155202a3e640658f14815b1d54012820b029a02c458982a30cb602b45c192eb081620a4126834d2432383c08c839105160a3a058c755029a070c2c892f3020609341618c291c1d02b63aa8b1305462e0c975824d031e383c931814a813f00642e082bd05a2024c90c806f0fba3e7c7a292551f45024e3aa82bd064a484c0518831011f058c047920b04b21a5c707814b06b60d4c0de408f82c6070c0a78b13054648245c18d6a810b2bd4113826d017a003c3fc886d10c200e492a8b5b231901be8aa901522ae0f2c8ac405784022c4a012c5970a4e1d5c970401980320dec04140198b9a015c012814d041616fc0358019060a124423485c508d615b418f86fb00ee047c1f58093070a2e6c229926d043e0474329809e80af171401285bf00661244035830505be021404780ad0b3616a41ff838525fe07741ce8455094213640dd831f016202dc155806f019a2d8c53b8c1d00ae240a05bc38f10da486415e81b301e20dd2056c30509220c7c248806b02da4bfc05b8384811f0c142488c5d04fa49e445d85a9063e14ac6844085804a17242df8033092201ac0a6809304fa4bfc2508085052a33e405682bd05ea486441680c7011e059c06640c789420c14248838f073a0e1418f80b789de49e2056c2df0366160c59a80e101fa098412e8b8b100e0b3c0634093879e0ffc1c2408fa3ae46842d5908080cb114499440258b8a17340a68033015a00948b285bf22f6059c03291471f4200340478f1d010a0dac831408f81964072042c5c90125019601980250b7e45ec0b380ad22ca45c48c58e4b06de04342e49187010a3e84006808f1e3a40740329063159627b4354830306fe108c18a81c50a1e14241d383a904be) (q (ReplayFast.packedGroup 6 0x145426889ed10160c9c24c905b094201ec8ae84df227d02be01f80af01a2035e00c8f1481a3006404c90a100d6009487284d101a2416c144915d020244fc07d85bb1249034601290e506ae44fc2dd82b0815f02bc01f40498032026201fc03f01a201241de802d0006035c0c085c10b9a057c04c8259016a013c0d9800f01d603648b2802f076903662fd83f511c645b206bc04901a20272024c0d1007e012406b80031e3a3c6429485cd08d63b4c07f8f1481af00fc00185cd01a2012401f80030b963c547908f1d08f21e247694049807e000c06b80d10092027a06bc03f01a20f8c00180b51602060405e85cd270a057c57a81e925e609640078dbb04420f6a068c03f019b171c00140c5a2fa17f48c14075894e01d42ca88cd101608c42398477074e156c28d409fa70a074406285cb0302057c25982511b760bec3e0830d052501d625386d1119a08c4405859512020e9c208850b01b900fe03a824f1e16027c0689123005a448401f911f1f0a449c55c8789074611e489285bd2255027e0689123005a448401f911f1c2a18c430080cd21363e143688861013e0e6c0ba837909d222b41f983f10742144445540d1807e447c06891270bf644bc5f5846f0f123e12068c02d224200fc88f80cd000a16ec0509124819b003c7c240cb8b76449201fc03f2246171489385fb045e44ba01fc02d224200fc89785fb0b8a449a01fc0cb0b92171432288ff007e100c1ff85bf22564494066873d0eaa1a5489640cd9cda0f94970403f8196001444686450ffa3e142e2912715d203341ce803f1116148459140cd8b9a0e14019846f264a3b140b18ddb20ad032e7c2800d010501d678591290bf2449c03a80c38b8a447a03ad1291d6601d4891806b22423e14806800f01630ccc2508daa80eb44a42fc91271d66027c03a91211f0a003c2e187672255027e23c85c3225501d6806841308b20dbc2fc91270f06415c0678f85001e1b445fd888d09421394067845f24ae1284283897b00ea15fc2cb83c9013d02be00c915e815b00347c240a3804a439c1bd916c80cf129c03340818a5201ac2368beb09e613642cb826e80ef09f4040848d05c201dc6e3409790121ff40b28b0501a10246008816701421e2c3c98b05027d023e3028dfc81173c8c8c482ad1f4d021e0748ed680cb0a043af8e0e8097012c16840638c324542025c64b011d009e2838062804b006401280270b8e012c04c934f048e086c19082590195012e013934f048e086c19082590b8e009416e82fb0296058c0aa8809047a1f7402740278032009c89f8019004e00942e380990116012c0a681d305be0efc032905a804f009c01285c70366024201ec0d90b4200f2032c5c100d6033c26e8289028e064462f8349010e4bdc052805d89860462013c5c7009601ac0128019004e023c8b6813322c9009e012804b0b82171c02e802700ca013c59a800f00ae0d5c8c1406585a20efc3ee85ee80bb009402585c10b8e022c0358019019e13741448163028e017404b804f166a0634237800f02020192013cf5320c2003c013405d80ba08f40b785b8811717042e3804b004a0064035808b0132013c3ee8117009e015c8c1813322f5022e051808a812b002c4e3408d8fba0b3c41788bc80e30b3c11d80d7105e3592025c04b011a01c400c8025005a029c12380e280e3023400c9153011a012c00c8071012a170405885cb22ba416c13480ae812b023400c91510096023400c80710b96456c8ae8f15050e17048aa4071848e009400c821d01862d4c2e382590132454415e9213029a055490581630a7e052c17d807108160cb2046c08d019a02342e080250b8e077c168931722c245bc04a9170811b0094046802d015a171c1de40ad815a0b449298479004a1f747d48e8f1ed5034e8358e8f209102b62e581a51f4902360258025015a02342e080b101a6172c01285c701c2024c5d083a301d745ec2fd9182811b172c01280190a0202348b4916d2146039623c839a811b006428085cb0b820232069d16d0b8e489a056c019015a170416880b1011e172c1689253057a486406980e5175e41a435c906081cb464c35c917e81a7091c012821d0186096414080cb847a058c25b814a8163033c59c40ad8032028e28083388097006402591530096009405185c703bd028e02589de80ff01fc8a0404b8b96012a04fc49f063d012e00c804b227e06d4012914f013e171c0d9409f85ea4924747909e813b3c942fd8f1c812746542fd91868097009400c804b0126171c04c4093804a00648af82f50126416c13081d306b1024e03d90a080df02c48a8404b8b820094025806f001e171c027406f804a171c037408d811a10c404e408d9f4a3c84810917f02d60e9402d406f80de0ef42fd802d230e45ec06391648097171c01282d10126023417a924908f23a3c025409d84662d6c1d28f1a81271f747d4408d8fba3e92037d19508f201967d48789231501860038f2e804b0534012806b048614a45f58dab0356121c03780610b8e1704970857705c2019452e82390842113c32b8591122a1b3a032c06504862fac2438dab0a5206ac970857705c21284237806b0032024c026823909b20fbc1248451011a07249948f1a812702f4085803880cb090c5f584871b5614a40d592e10aee0b84035801915ea013411c80b109b2) (ReplayFast.packedGroup 6 0xc40058f85004e102c2e1912b0086001c891806b17d611bc01e4007a23e004400384790ece00f2021c5c50015009e00880311f0a001c005810f2246030c0188043225611e4274802702e9010e2e1800a8083169c43d403d8022447c0ff9120806f13d40084035819a002a017c5c7001500a66ee800b805e00b401b800b00e24482005c037001600a402480348053002c01b8029006200e62df911e801700441d2800b006e00a401c80410b7a00f401a8093004a04a40b2804303be08cc58b88608087083404b403d80220e940058037005205ec01e4041806e06cc018911c807b00441d2800b006216f48958107224500e600883a5006e00a42de8039006200f48934039806e004401a8093004a10240944037805600a2017c029005600dc1de402b8b82000a014c011005200bc01c8a5d00d602cc01580030082172c57a800b076602f455c8767230d010601f802b805e00a401580378062319c893402f805200ac0188011005a45948908003047e00b48b183b315723e6a015c3bd005a045a014c02901d600ac01a8019002200a4075802b006a009409480090026066c0b583ad070e02641ee803701220b7c5f2802f12660d7201bc02b006a009409480110012077c063805e806b44bc2fd91268057000c01581df0022173404c804f0016011a015c011075a013c00385830d520384148805b094e058c579818c805300c4014912522f600547cf8011000e001443082ad164900a601b803500220eb401580410052010c55d9170808700440058013119a00141af84a1094e21843d082d7011500a600186eb22a6172c8ad8af5202a18c47178011075a00a40098f9909e233fc14880750f42128416b915c808300ac01fc5cd000500ae018803f0056447a01fc031224e00441d6803d95723e12015c031224e17e48948037224600d400885c90b9a44ac015800902e60a7c8968b0308f6447201bc031002214a45f58dab08de128401b8dd910c621b49118179007a449c88f85f9087a44a201ec0110026000c2e68af509e201b41ba913e806f00c400891251f3e00540038b25074a05ea01ac031006a14a401b803d007e00e201ec5cd0a5200f457a803f8b960134040403d8022002c05440378022000c893912521b20eb40b9833f011e01e201ac031002200d4001802b224a415c891800905f100d600881350b9600d4830916f22fe04b45924035806a00dc05b84a9044d00de01a8011075a172c01b906720be173482d800b020d00de25085cb095212b48bb8755002e16842d492e107d639b201ac0111bb2486401a8cff1f3900d60088dd9243200d467f8f52806b00441d686a90522002c2e68f98803b0e9404a805100b2207a008c03f004a00740084031804a0072008c031002216ec1de4011806216ec01880d100f600fc04e8b350b7a00940198011006e0384144818d00d601c4027803d002200d48c58101036603ec13382b902c60e7410440378b0616f4049806b00e20094019814d03de19140c68809105e01dc2d584210cda06cc32986570ebe070c2c889e9241500c601f8025006600c4068803f00f60104035801100863c6c07591630c022f7c322882f00aa41842d5914500d6458c2e18011029a03ec1338163073a01dc6a48037084219a4032807d19a1015662e84c902621b0c21f82591c524512021c07b0062034401f80410c6201ac02180a30bf635cc02a87dd1f3501560b387fd10120ee40aa82210456096410d807e8087059c00883a301421a2c3c988c91732177c66b8d9880830ef406280d700d6487c01280410122109c5a6822b08821132018c0d100d601ec01f802500620ef4020921f018a10941d181670b86107c0fd822b0122109a018c0d100d601ec01f8025006204a403880eb031a0e8c0b380db01c20274048805c80630344035807b06de00fc01280311dfe015478b868f014a3c6a018c0d100d601ec01f8025006202340198011015e451483091632302010c80d40af8c6201ac057905d00fe2d346a540af82ce0044052408d804a00cc02ec06b0c620dbc012842b01a6023402e90a6811b02bc8a29181230602347cf40af80d618c41b780250856017406940a58746207c22183370386102c46593350cad0176035836f004a0534067803d096202bc15d825914a202ec052834d00b9034e051916b00fe04040bf403181a201ec01f8025029a00c475a801100d60dbc06980d901ba458c171916a81bb004404890a7230207bc80d40d980d64174048906081a701ac012814d09ba25ec05282b50332213c0fb8203186a111c32c40d180f600fc068802521d200440ef85bb03be170c8ba802521d245bc0b3847b01f6450a068c03f004a00cc03d80d101a6036402fc05f012501c691380a280bf0ef40168011166a013c1939249006a45948c5851500e2017c24c81b301c21eec0c640d981ae004401685c3232a42b48b4851500e227b4405914b0932419c25084df2325035e2e1841e81a73c9479085fb0b863c72068c07b007e034479285fb1e3a1e8c0168f1700f6004401f80c70b763c6a068c0d101a6004419b823b01ad034e0088479066e22345d780d281af041c44688090651034600880d10ece487a068c011005a028c3188479073605fa057c01102ce1f6c62a815880f702bc01f80d7004a00648af80a721ca454c01691512142))) (q (ReplayFast.packedGroup 5 0x45540098007001e003400f80030302057c13c93850ed61bec06082590386172c2e6801b002a015c00e87cf22ae456c05584a108da11a400b850708de1cf40cb81b922be027c8ac4007801a007c1058011000606040af82590b9a00a47cc80070042128423685290bdd00a600d8f9e803f003400185cd00aa004a00dc02b00190056066800c80270024008c06b0022018c002401180d600442e690e680230054006c057001a0984009801b00d6004400f9168802301ac2e4801122a1006e01284608027015c00680310026009400d90f48027004c017401b804a00d4847400d80ae013402d90d91f0a003400d8041169e449c01491250b7a44ac0258038805300340148377223e08ac02740418b8a004488f401ba25e017c80685291b5644a484d84a108b644b400d82c71b8e010202dc5cd009a3e1488f800f00b5017e89780b12019016e2e080a92249015e02b904b00b6004482d405b8006016a02bc06b20ba17042e690611ea6015c82d401384c2009c09c801280771f7401d405d80d6137201ac2cf0069016e00c9056808314a45f5842100810166278800480ab3ae4278405380c23f1201ec4ad0079014600e87f91f09013e2e4912a809b01ac89040018002019a025c00101a90126000804a808f0004373404580020752021c001066100f60008406807700043d84037800228d201ac001077d00be000864a80530004378402780020522011c00105e900860008358803f0004240401d80020c92009c001047900460008d5880170004168400980021eaa003c0010b71001619c8001805e000c0218001223e00bc008801309da002c1af8033201a3e143d08433019500060048007202e006400080090022001400590150b86408409683012031000600480011fe5002600c80070022001400e800922a2014c0144009800e002c004801e803b00ec0054009802200140b280090039001e008800506f600b43bc84d5000a0dec0168001089a01ac7548011001200640538157084e002c30085bb036e0d3c0624005804a00ca000c00b0b8a001c0058011000201ac0168ea9055e1de401b80a7005e000c0198eb309aa464407280d68003002c066800b0022004c010841b000a000400fc5bb004d0006019801102ca026c073835f00e60c6400087a124260bb414d8153062a078400f83a50392007401180451e89007e80b8f9b1c6a01a402d8347003e32e406440058022004c010841b0136001488f40218022004c0128513223e009404d800581ce448470a8f85201a004403483a506be00140e4805b11161e8443083f107e61044010837909d60a9c08440278022004c0374007806a) (q (ReplayFast.packedGroup 4 0x241d28003004a44ac0028007001600dc43587a7232624ac1c7831d20cd00160008eb900110006002800112520022000c025000e002400680110002003c7c28fa703022bcc0228f52801b00240018013000a3ae400780b50b8e4e1446c802d001a3e5a009c003004a01440044003800600ca006c1e904b24bcc08a8026800f001c00480bf00090026003800900062b248744009801a002406f800a8013000c00690e5202a008c3e58025223e06049c288d900121dac12c905b0b4a4282006c083000704d40018013001a0012009c01d01723e12008c011004a439c00c81d90091004689080150006171c2e58007010900360128019085500265ba8002800f001c00680110009001e0068007015a001c03580092241003601980250b9a0032008c01909a10036003804d0036001e006803f003e07f40038013002e0042006c00d003f000c2e08021005200ac021801e8057000c2e6802900b1008601080298026000c2e6818100ba13f2010c0030b9a022475c8004803f00ec769401ba23e00ec7c2401780763e5a006c06b035a003200ac03f2241004e0be8002802306b40fe8007227d00360fe80112281001e009801b001a082c0088003000e172c27e806b00ae3ae42e680530a0a011c01e8519010d001e0098007001e003400185cd0036) (ReplayFast.packedGroup 1 0x30b9600140018001001a004400380090016041c2e08afe8017003400880011e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43208 : (runProg 6 (evenMask 217) (s43208,get4 s43208 0) p43208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have good : Claims4 f s43208 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z7086 u71 71),(R u1 Z6 1)⟩,⟨(R u96 Z1242 96),Z4575,Z7851,(R u96 Z1242 96)⟩,⟨(R u101 Z1953 101),Z5416,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2734,Z6378,Z2734,Z2734⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z3684,Z7364,(R (R Z401 u70 70) u71 71)⟩,⟨Z1399,Z4812,Z1399,Z1399⟩,⟨(R Z2159 u10 10),Z5630,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2959,Z6561,Z2959,Z2959⟩⟩,⟨⟨Z737,Z3857,Z7532,Z737⟩,⟨(R u96 Z1556 96),Z5069,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z5770,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3131 u57 57),Z6796,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1018,Z4221,(R (R Z7676 u21 21) u85 85),Z1018⟩,⟨(R u114 Z1752 114),Z5240,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u48 Z2456 48),(R Z6046 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3319,(R Z6957 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3536,(R (R (R Z7115 u21 21) u71 71) u85 85),(R Z163 u3 3)⟩,⟨Z1307,Z4649,Z1307,Z1307⟩,⟨(R u101 Z2006 101),Z5460,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u114 Z2773 114),Z6446,(R u114 Z2773 114),(R u114 Z2773 114)⟩⟩,⟨⟨Z522,Z3735,(R (R (R Z7424 u21 21) u77 77) u85 85),Z522⟩,⟨(R u32 Z1424 32),Z4875,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z5677,Z2189,Z2189⟩,⟨(R u114 Z2992 114),Z6636,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3877,(R (R Z7569 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5116,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u101 Z2329 101),Z5834,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3176,(R (R Z6826 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z1041,Z4297,Z7699,Z1041⟩,⟨Z1820,Z5261,Z1820,Z1820⟩,⟨(R u112 Z2477 112),(R Z6100 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3352,(R (R (R Z6977 u21 21) u70 70) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3575,(R Z7154 u71 71),Z261⟩,⟨Z1338,Z4721,Z1338,Z1338⟩,⟨(R u48 Z2048 48),Z5536,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2802,(R (R Z6470 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z565,Z3774,(R Z7449 u77 77),Z565⟩,⟨Z1463,Z4924,Z1463,Z1463⟩,⟨Z2227,Z5713,Z2227,Z2227⟩,⟨(R (R Z3047 u115 115) u121 121),Z6696,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z908 u50 50),Z4027,(R (R Z7634 u21 21) u85 85),(R Z908 u50 50)⟩,⟨(R u32 Z1636 32),Z5160,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z5869,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3223,(R (R Z6885 u70 70) u71 71),Z3223,Z3223⟩⟩,⟨⟨(R Z1147 u70 70),Z4351,Z7759,(R Z1147 u70 70)⟩,⟨Z1847,Z5298,Z1847,Z1847⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6244,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3397,(R Z6996 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3641,(R (R Z7337 u21 21) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1374,Z4769,Z1374,Z1374⟩,⟨(R (R Z2108 u9 9) u57 57),Z5585,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2864,(R (R Z6486 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z628,Z3827,Z7500,Z628⟩,⟨(R (R Z1518 u77 77) u85 85),Z5044,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2247 48),Z5738,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3099,(R Z6729 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4121,(R (R Z7653 u21 21) u85 85),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5209,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3258,(R Z6928 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u32 Z1203 32),Z4411,Z7791,(R u32 Z1203 32)⟩,⟨Z1869,Z5357,Z1869,Z1869⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6301 u21 21) u77 77) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3446,(R Z7021 u70 70),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7093 u71 71),(R u1 Z38 1)⟩,⟨Z1250,Z4605,Z1250,Z1250⟩,⟨(R Z1976 u70 70),Z5429,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2743,Z6385,Z2743,Z2743⟩⟩,⟨⟨(R u74 Z497 74),Z3703,Z7383,(R u74 Z497 74)⟩,⟨Z1403,Z4834,Z1403,Z1403⟩,⟨Z2167,Z5648,Z2167,Z2167⟩,⟨(R (R Z2968 u50 50) u57 57),Z6573,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z741,Z3861,Z7548,Z741⟩,⟨(R u96 Z1560 96),Z5077,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2301,Z5778,Z2301,Z2301⟩,⟨(R (R Z3152 u117 117) u121 121),Z6805,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1023,Z4237,(R (R Z7680 u21 21) u85 85),Z1023⟩,⟨Z1770,Z5245,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R (R (R Z6053 u21 21) u70 70) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3323,(R Z6961 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z167,Z3555,(R Z7125 u71 71),Z167⟩,⟨Z1314,Z4677,Z1314,Z1314⟩,⟨(R u101 Z2017 101),Z5480,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u114 Z2777 114),(R (R Z6452 u21 21) u85 85),(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨(R Z535 u9 9),Z3758,(R (R (R Z7429 u21 21) u77 77) u85 85),(R Z535 u9 9)⟩,⟨(R u32 Z1431 32),Z4900,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,Z5685,Z2204,Z2204⟩,⟨Z3006,Z6648,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3881,(R (R Z7574 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5137,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2338 101),Z5840,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3184,Z6836,Z3184,Z3184⟩⟩,⟨⟨Z1114,Z4311,Z7736,Z1114⟩,⟨Z1826,Z5265,Z1826,Z1826⟩,⟨(R u112 Z2481 112),(R (R (R Z6122 u21 21) u71 71) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3359,(R (R (R Z6981 u21 21) u70 70) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z266,Z3614,(R (R (R Z7295 u21 21) u77 77) u85 85),Z266⟩,⟨Z1342,Z4729,Z1342,Z1342⟩,⟨(R u112 Z2064 112),Z5541,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2813 u51 51),(R (R Z6474 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z588 u10 10),Z3799,(R Z7455 u77 77),(R Z588 u10 10)⟩,⟨Z1478,Z4934,Z1478,Z1478⟩,⟨Z2231,Z5720,Z2231,Z2231⟩,⟨Z3052,(R (R Z6713 u70 70) u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u114 Z927 114),Z4039,(R (R Z7639 u21 21) u85 85),(R u114 Z927 114)⟩,⟨(R u96 Z1643 96),Z5178,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R Z5879 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3229,(R (R Z6891 u70 70) u71 71),Z3229,Z3229⟩⟩,⟨⟨(R Z1170 u21 21),Z4359,Z7768,(R Z1170 u21 21)⟩,⟨Z1852,Z5305,Z1852,Z1852⟩,⟨(R u114 (R u113 Z2556 113) 114),Z6260,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3425,(R Z7000 u70 70),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z354,Z3647,(R (R Z7341 u21 21) u85 85),Z354⟩,⟨Z1380,Z4775,Z1380,Z1380⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5603,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2869,(R (R Z6491 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3831,(R (R Z7505 u21 21) u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5057,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z5745,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3104,(R Z6742 u71 71),Z3104,Z3104⟩⟩,⟨⟨Z996,Z4147,(R (R Z7657 u21 21) u85 85),Z996⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5216,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2410 48),Z5996,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3262,(R (R Z6932 u70 70) u77 77),Z3262,Z3262⟩⟩,⟨⟨(R u32 Z1212 32),Z4457,Z7820,(R u32 Z1212 32)⟩,⟨(R u101 (R u69 Z1906 69) 101),Z5369,(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,⟨(R u114 Z2668 114),(R Z6308 u77 77),(R u114 Z2668 114),(R u114 Z2668 114)⟩,⟨Z3455,(R Z7030 u70 70),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3512,(R Z7104 u71 71),(R u1 Z45 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4613,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1995,Z5440,Z1995,Z1995⟩,⟨Z2750,(R (R Z6401 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3710,(R Z7405 u77 77),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1408,Z4846,Z1408,Z1408⟩,⟨(R u74 Z2171 74),Z5657,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2984,Z6580,Z2984,Z2984⟩⟩,⟨⟨Z749,Z3866,Z7556,Z749⟩,⟨(R u32 Z1575 32),Z5097,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z5788,Z2308,Z2308⟩,⟨(R (R Z3157 u117 117) u121 121),Z6815,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1029,Z4245,(R (R Z7684 u21 21) u85 85),Z1029⟩,⟨(R (R Z1791 u3 3) u51 51),Z5252,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6059 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3327,(R Z6967 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3561,(R Z7133 u71 71),Z187⟩,⟨(R Z1328 u10 10),Z4695,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2032 48),Z5492,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2787,(R (R Z6456 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z545,Z3762,(R (R (R Z7433 u21 21) u77 77) u85 85),Z545⟩,⟨(R u96 Z1445 96),Z4904,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,Z5697,Z2214,Z2214⟩,⟨(R (R Z3021 u51 51) u57 57),Z6668,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3885,Z7578,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z5141,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z5851,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3192,Z6846,Z3192,Z3192⟩⟩,⟨⟨Z1121,Z4327,Z7748,Z1121⟩,⟨Z1832,Z5277,Z1832,Z1832⟩,⟨(R u112 Z2485 112),(R Z6146 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3382,(R Z6986 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3618,Z7317,(R Z270 u5 5)⟩,⟨(R u74 Z1350 74),Z4744,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2071 112),Z5557,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2833,(R (R Z6478 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z594 74),Z3810,(R Z7470 u77 77),(R u74 Z594 74)⟩,⟨(R Z1490 u21 21),Z4960,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2236,Z5727,Z2236,Z2236⟩,⟨Z3061,(R Z6718 u70 70),Z3061,Z3061⟩⟩,⟨⟨(R Z958 u51 51),Z4063,(R (R Z7643 u21 21) u85 85),(R Z958 u51 51)⟩,⟨(R u96 Z1647 96),Z5186,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z5943,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3235,(R Z6919 u70 70),Z3235,Z3235⟩⟩,⟨⟨Z1192,Z4379,Z7780,Z1192⟩,⟨Z1859,Z5310,Z1859,Z1859⟩,⟨Z2628,Z6274,Z2628,Z2628⟩,⟨Z3432,(R Z7005 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z360,Z3656,Z7350,Z360⟩,⟨Z1388,Z4781,Z1388,Z1388⟩,⟨Z2138,Z5615,Z2138,Z2138⟩,⟨Z2876,Z6510,Z2876,Z2876⟩⟩,⟨⟨Z680,Z3848,(R (R Z7509 u21 21) u85 85),Z680⟩,⟨(R u32 Z1532 32),Z5061,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z5749,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3109,(R (R Z6767 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z1004,Z4195,(R (R Z7668 u21 21) u85 85),Z1004⟩,⟨Z1723,Z5223,Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z6014,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6943 u70 70) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u32 Z1219 32),Z4509,Z7825,(R u32 Z1219 32)⟩,⟨Z1937,Z5381,Z1937,Z1937⟩,⟨Z2672,(R Z6332 u77 77),Z2672,Z2672⟩,⟨Z3465,(R Z7054 u71 71),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3528,(R (R (R Z7111 u21 21) u71 71) u85 85),Z159⟩,⟨(R (R Z1301 u73 73) u81 81),Z4635,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z1999 u37 37),Z5453,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2757 u50 50),Z6426,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3716,(R Z7410 u77 77),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1412,Z4855,Z1412,Z1412⟩,⟨(R u74 Z2180 74),Z5662,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2988,Z6588,Z2988,Z2988⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z3873,Z7562,(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1579 32),Z5104,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2318,Z5816,Z2318,Z2318⟩,⟨Z3165,(R (R Z6822 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z1037,Z4255,Z7693,Z1037⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5257,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6084 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3335,(R (R (R Z6972 u21 21) u70 70) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3568,(R Z7142 u71 71),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z4713,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2041 48),Z5508,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2795,(R (R Z6465 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3767,(R Z7443 u77 77),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z4918,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,Z5706,Z2223,Z2223⟩,⟨Z3032,Z6684,Z3032,Z3032⟩⟩,⟨⟨Z897,Z3991,Z7612,Z897⟩,⟨(R u32 Z1629 32),Z5145,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z5864,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,Z6865,Z3208,Z3208⟩⟩,⟨⟨(R Z1143 u85 85),Z4335,Z7752,(R Z1143 u85 85)⟩,⟨Z1843,Z5283,Z1843,Z1843⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6158 u71 71),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3392,(R Z6991 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z310,Z3633,(R (R Z7332 u21 21) u85 85),Z310⟩,⟨Z1360,Z4757,Z1360,Z1360⟩,⟨Z2083,Z5569,Z2083,Z2083⟩,⟨(R Z2838 u115 115),(R (R Z6482 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u74 Z606 74),Z3821,(R (R Z7489 u21 21) u85 85),(R u74 Z606 74)⟩,⟨(R Z1514 u85 85),Z5007,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2240,Z5733,Z2240,Z2240⟩,⟨Z3077,(R Z6724 u70 70),Z3077,Z3077⟩⟩,⟨⟨Z967,Z4107,(R (R Z7648 u21 21) u85 85),Z967⟩,⟨(R u96 Z1651 96),Z5196,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z5966,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3251,(R Z6923 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4399,Z7786,(R (R Z1198 u71 71) u85 85)⟩,⟨Z1865,Z5333,Z1865,Z1865⟩,⟨Z2648,Z6284,Z2648,Z2648⟩,⟨Z3437,(R Z7017 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z378,Z3675,Z7358,Z378⟩,⟨Z1395,Z4805,Z1395,Z1395⟩,⟨Z2144,Z5624,Z2144,Z2144⟩,⟨Z2891,Z6532,Z2891,Z2891⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3853,Z7525,(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1546 96),Z5065,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z5762,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,(R (R (R Z6781 u21 21) u77 77) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z1014,Z4205,(R (R Z7672 u21 21) u85 85),Z1014⟩,⟨(R Z1736 u50 50),Z5233,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2434 112),Z6024,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6952 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u96 Z1235 96),Z4537,Z7829,(R u96 Z1235 96)⟩,⟨(R Z1945 u37 37),Z5410,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u49 Z2682 49),(R (R Z6354 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3491,(R (R Z7072 u71 71) u77 77),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R Z7088 u71 71),(R u1 Z7 1)⟩,⟨(R u96 Z1244 96),Z4577,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u101 Z1955 101),Z5417,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2736,Z6380,Z2736,Z2736⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z3697,Z7366,(R (R Z403 u70 70) u71 71)⟩,⟨Z1400,Z4817,Z1400,Z1400⟩,⟨(R Z2162 u10 10),Z5634,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2962,Z6564,Z2962,Z2962⟩⟩,⟨⟨Z738,Z3858,Z7537,Z738⟩,⟨(R u96 Z1557 96),Z5070,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z5771,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3134,Z6799,Z3134,Z3134⟩⟩,⟨⟨Z1019,Z4223,(R (R Z7677 u21 21) u85 85),Z1019⟩,⟨(R u114 Z1755 114),Z5242,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u48 Z2457 48),(R Z6048 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3320,(R Z6958 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3540,(R (R (R Z7116 u21 21) u71 71) u85 85),(R Z164 u3 3)⟩,⟨Z1309,Z4659,Z1309,Z1309⟩,⟨Z2009,Z5461,Z2009,Z2009⟩,⟨Z2774,(R (R Z6449 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨Z531,Z3739,(R (R (R Z7425 u21 21) u77 77) u85 85),Z531⟩,⟨(R u32 Z1425 32),Z4886,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,Z5679,Z2193,Z2193⟩,⟨(R Z2995 u121 121),Z6640,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3878,(R (R Z7571 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5122,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u101 Z2332 101),Z5835,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3180,(R (R Z6827 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z1095,Z4299,Z7720,Z1095⟩,⟨Z1821,Z5262,Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R (R Z6112 u71 71) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3353,(R (R (R Z6978 u21 21) u70 70) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z262,Z3578,(R Z7156 u71 71),Z262⟩,⟨(R u74 Z1339 74),Z4723,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2050 48),Z5537,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2807,(R (R Z6471 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z573,Z3793,(R Z7450 u77 77),Z573⟩,⟨Z1466,Z4926,Z1466,Z1466⟩,⟨Z2228,Z5714,Z2228,Z2228⟩,⟨(R (R Z3049 u115 115) u121 121),Z6698,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z920,Z4033,(R (R Z7636 u21 21) u85 85),Z920⟩,⟨(R u32 Z1638 32),Z5164,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),Z5870,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,(R (R Z6887 u70 70) u71 71),Z3224,Z3224⟩⟩,⟨⟨Z1148,Z4353,Z7763,Z1148⟩,⟨Z1848,Z5300,Z1848,Z1848⟩,⟨(R u114 (R u113 Z2553 113) 114),(R (R Z6245 u21 21) u85 85),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3399,(R Z6997 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3642,(R (R Z7338 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1375,Z4771,Z1375,Z1375⟩,⟨(R (R Z2109 u9 9) u57 57),Z5586,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2865,(R (R Z6488 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z634,Z3828,(R (R Z7501 u21 21) u85 85),Z634⟩,⟨Z1519,Z5048,Z1519,Z1519⟩,⟨(R u48 Z2248 48),Z5739,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3100,(R Z6734 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z989,Z4123,(R (R Z7654 u21 21) u85 85),Z989⟩,⟨(R u96 Z1656 96),Z5211,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3259,(R Z6929 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u32 Z1206 32),Z4415,Z7792,(R u32 Z1206 32)⟩,⟨Z1870,Z5362,Z1870,Z1870⟩,⟨(R u114 Z2665 114),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u114 Z2665 114),(R u114 Z2665 114)⟩,⟨Z3447,(R Z7022 u70 70),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3506,(R Z7094 u71 71),(R u1 Z39 1)⟩,⟨Z1254,Z4607,Z1254,Z1254⟩,⟨Z1977,Z5434,Z1977,Z1977⟩,⟨Z2744,Z6392,Z2744,Z2744⟩⟩,⟨⟨(R u74 Z498 74),Z3704,Z7386,(R u74 Z498 74)⟩,⟨Z1404,Z4835,Z1404,Z1404⟩,⟨Z2168,Z5649,Z2168,Z2168⟩,⟨(R (R Z2970 u50 50) u57 57),Z6574,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z742,Z3862,Z7550,Z742⟩,⟨(R u96 Z1561 96),Z5083,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2302,Z5785,Z2302,Z2302⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6806 u21 21) u85 85),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1024,Z4239,(R (R Z7681 u21 21) u85 85),Z1024⟩,⟨(R Z1786 u51 51),Z5247,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2462 48),(R (R (R Z6054 u21 21) u70 70) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3324,(R Z6962 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z184,Z3557,(R Z7128 u71 71),Z184⟩,⟨Z1316,Z4681,Z1316,Z1316⟩,⟨Z2020,Z5481,Z2020,Z2020⟩,⟨(R u114 Z2778 114),(R (R Z6453 u21 21) u85 85),(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3759,(R (R (R Z7430 u21 21) u77 77) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z4901,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z5690,Z2205,Z2205⟩,⟨Z3009,Z6656,Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3882,(R (R Z7575 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5138,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2344 u77 77),Z5847,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3189,Z6841,Z3189,Z3189⟩⟩,⟨⟨Z1115,Z4315,Z7738,Z1115⟩,⟨Z1827,Z5266,Z1827,Z1827⟩,⟨(R u112 Z2482 112),(R (R (R Z6124 u21 21) u71 71) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3372,(R Z6982 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z267,Z3615,(R (R Z7308 u21 21) u85 85),Z267⟩,⟨(R u74 Z1343 74),Z4731,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2065 112),Z5543,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2821,(R (R Z6475 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z590,Z3800,(R Z7457 u77 77),Z590⟩,⟨Z1479,Z4935,Z1479,Z1479⟩,⟨Z2232,Z5721,Z2232,Z2232⟩,⟨Z3054,(R Z6715 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4043,(R (R Z7640 u21 21) u85 85),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5183,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R Z5883 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3232,(R (R Z6898 u70 70) u71 71),Z3232,Z3232⟩⟩,⟨⟨(R Z1172 u21 21),Z4361,Z7776,(R Z1172 u21 21)⟩,⟨Z1853,Z5306,Z1853,Z1853⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6268,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3427,(R Z7002 u70 70),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z356,Z3649,(R (R Z7342 u21 21) u85 85),Z356⟩,⟨Z1381,Z4776,Z1381,Z1381⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5604,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2870,(R (R Z6492 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3832,(R (R Z7506 u21 21) u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5058,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z5746,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R Z6743 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z999,Z4171,(R (R Z7658 u21 21) u85 85),Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5217,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2411 48),Z6004,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3264,(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u32 Z1215 32),Z4471,Z7821,(R u32 Z1215 32)⟩,⟨(R u101 (R u69 Z1912 69) 101),Z5371,(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,⟨(R u114 Z2669 114),(R Z6312 u77 77),(R u114 Z2669 114),(R u114 Z2669 114)⟩,⟨Z3456,(R Z7031 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3514,(R (R (R Z7107 u21 21) u71 71) u85 85),Z141⟩,⟨(R (R Z1279 u9 9) u57 57),Z4615,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1996,Z5441,Z1996,Z1996⟩,⟨Z2754,(R (R Z6402 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3712,(R Z7407 u77 77),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1409,Z4848,Z1409,Z1409⟩,⟨(R u74 Z2172 74),Z5658,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2985,Z6581,Z2985,Z2985⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z3868,Z7558,(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1576 32),Z5100,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,Z5801,Z2311,Z2311⟩,⟨Z3158,(R (R Z6818 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z1031,Z4247,(R (R Z7685 u21 21) u85 85),Z1031⟩,⟨Z1796,Z5253,Z1796,Z1796⟩,⟨(R u48 Z2468 48),(R Z6064 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3328,(R Z6968 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3563,(R Z7134 u71 71),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z4707,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z5501,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2789,(R (R Z6457 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z548,Z3763,(R Z7434 u77 77),Z548⟩,⟨(R u96 Z1446 96),Z4910,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z5702,Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),Z6670,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3886,Z7590,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z5142,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z5852,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3205,Z6852,Z3205,Z3205⟩⟩,⟨⟨Z1134,Z4329,Z7749,Z1134⟩,⟨Z1834,Z5278,Z1834,Z1834⟩,⟨(R u112 Z2487 112),(R Z6148 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3384,(R Z6987 u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3619,Z7318,(R Z272 u5 5)⟩,⟨(R u74 Z1352 74),Z4745,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2073 112),Z5563,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6479 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u74 Z595 74),Z3813,(R Z7471 u77 77),(R u74 Z595 74)⟩,⟨Z1499,Z4973,Z1499,Z1499⟩,⟨Z2237,Z5728,Z2237,Z2237⟩,⟨Z3066,(R (R (R Z6719 u21 21) u70 70) u85 85),Z3066,Z3066⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4067,(R (R Z7645 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1648 96),Z5189,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z5951,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3236,(R (R (R Z6920 u21 21) u70 70) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z4383,Z7782,(R (R Z1195 u71 71) u85 85)⟩,⟨Z1860,Z5311,Z1860,Z1860⟩,⟨Z2645,Z6276,Z2645,Z2645⟩,⟨Z3433,(R Z7006 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z366,Z3658,Z7353,Z366⟩,⟨Z1389,Z4782,Z1389,Z1389⟩,⟨Z2139,Z5618,Z2139,Z2139⟩,⟨Z2887,Z6512,Z2887,Z2887⟩⟩,⟨⟨(R Z694 u10 10),Z3849,(R (R Z7510 u21 21) u85 85),(R Z694 u10 10)⟩,⟨(R u32 Z1533 32),Z5062,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z5750,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3114,Z6769,Z3114,Z3114⟩⟩,⟨⟨Z1005,Z4199,(R (R Z7669 u21 21) u85 85),Z1005⟩,⟨Z1727,Z5224,Z1727,Z1727⟩,⟨(R u112 Z2431 112),Z6018,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6944 u70 70) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1221 32),Z4511,Z7826,(R u32 Z1221 32)⟩,⟨Z1942,Z5389,Z1942,Z1942⟩,⟨Z2673,(R Z6340 u77 77),Z2673,Z2673⟩,⟨Z3467,(R (R (R Z7056 u21 21) u71 71) u85 85),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3531,(R (R (R Z7112 u21 21) u71 71) u85 85),Z160⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4639,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R Z2001 u37 37),Z5455,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2759 u50 50),Z6428,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z512,Z3719,(R (R (R Z7411 u21 21) u77 77) u85 85),Z512⟩,⟨(R u32 Z1414 32),Z4856,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2181 74),Z5665,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u114 Z2989 114),Z6596,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R Z775 u71 71),Z3874,Z7566,(R Z775 u71 71)⟩,⟨(R u32 Z1580 32),Z5106,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2319 u37 37),Z5820,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3166,(R (R Z6823 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z1038,Z4259,Z7695,Z1038⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5258,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6089 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3337,(R (R (R Z6973 u21 21) u70 70) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3569,(R Z7144 u71 71),(R Z192 u67 67)⟩,⟨Z1335,Z4715,Z1335,Z1335⟩,⟨(R u48 Z2044 48),Z5521,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2796,(R (R Z6466 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3769,(R Z7444 u77 77),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z4921,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,Z5707,Z2224,Z2224⟩,⟨Z3035,Z6685,Z3035,Z3035⟩⟩,⟨⟨(R Z905 u50 50),Z3995,Z7613,(R Z905 u50 50)⟩,⟨(R u32 Z1631 32),Z5146,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2361 48),Z5865,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3210,Z6867,Z3210,Z3210⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4339,Z7755,(R (R Z1144 u70 70) u85 85)⟩,⟨Z1844,Z5287,Z1844,Z1844⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z6160 u71 71),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3393,(R Z6992 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z320,Z3635,(R (R Z7333 u21 21) u85 85),Z320⟩,⟨Z1362,Z4760,Z1362,Z1362⟩,⟨Z2084,Z5581,Z2084,Z2084⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6483 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z616,Z3823,Z7491,Z616⟩,⟨(R Z1515 u77 77),Z5008,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2241,Z5734,Z2241,Z2241⟩,⟨Z3078,(R Z6725 u70 70),Z3078,Z3078⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4109,(R (R Z7649 u21 21) u85 85),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5197,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z5968,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3252,(R Z6925 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R Z1199 u71 71),Z4403,Z7787,(R Z1199 u71 71)⟩,⟨Z1866,Z5337,Z1866,Z1866⟩,⟨(R (R Z2649 u50 50) u51 51),Z6288,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3439,(R Z7018 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z379,Z3677,Z7359,Z379⟩,⟨Z1396,Z4806,Z1396,Z1396⟩,⟨Z2150,Z5625,Z2150,Z2150⟩,⟨Z2892,Z6536,Z2892,Z2892⟩⟩,⟨⟨Z724,Z3854,Z7527,Z724⟩,⟨(R u96 Z1547 96),Z5066,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z5764,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3125,(R Z6783 u77 77),Z3125,Z3125⟩⟩,⟨⟨Z1015,Z4211,(R (R Z7673 u21 21) u85 85),Z1015⟩,⟨(R Z1737 u50 50),Z5234,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2435 112),Z6026,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6953 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u96 Z1236 96),Z4539,Z7839,(R u96 Z1236 96)⟩,⟨(R Z1948 u37 37),Z5411,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u49 Z2686 49),(R (R Z6355 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3493,(R Z7082 u71 71),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3501,(R Z7090 u71 71),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u96 Z1245 96),Z4579,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u101 Z1956 101),Z5422,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2738,Z6381,Z2738,Z2738⟩⟩,⟨⟨(R Z404 u71 71),Z3699,Z7378,(R Z404 u71 71)⟩,⟨Z1401,Z4825,Z1401,Z1401⟩,⟨Z2164,Z5636,Z2164,Z2164⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨Z739,Z3859,Z7538,Z739⟩,⟨(R u96 Z1558 96),Z5071,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z5773,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,Z6801,Z3141,Z3141⟩⟩,⟨⟨Z1021,Z4227,(R (R Z7678 u21 21) u85 85),Z1021⟩,⟨(R (R Z1760 u66 66) u97 97),Z5243,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),(R Z6049 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3321,(R (R (R Z6959 u21 21) u70 70) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3542,(R (R (R Z7117 u21 21) u71 71) u85 85),(R Z165 u3 3)⟩,⟨Z1311,Z4661,Z1311,Z1311⟩,⟨(R u101 Z2014 101),Z5462,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2775,(R (R Z6450 u21 21) u85 85),Z2775,Z2775⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3741,(R (R (R Z7427 u21 21) u77 77) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z4887,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,Z5683,Z2200,Z2200⟩,⟨Z2999,Z6644,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3879,(R (R Z7572 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5127,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,Z5836,Z2333,Z2333⟩,⟨Z3181,(R (R Z6828 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z1112,Z4301,Z7734,Z1112⟩,⟨Z1822,Z5263,Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R Z6120 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3355,(R (R (R Z6979 u21 21) u70 70) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z263,Z3595,(R Z7157 u71 71),Z263⟩,⟨Z1340,Z4725,Z1340,Z1340⟩,⟨(R u112 Z2058 112),Z5538,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2809 u51 51),(R (R Z6472 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z586 u10 10),Z3794,(R Z7451 u77 77),(R Z586 u10 10)⟩,⟨Z1472,Z4930,Z1472,Z1472⟩,⟨Z2229,Z5715,Z2229,Z2229⟩,⟨(R Z3050 u115 115),Z6704,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u114 Z922 114),Z4035,(R (R Z7637 u21 21) u85 85),(R u114 Z922 114)⟩,⟨(R u32 Z1639 32),Z5167,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),Z5871,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3226,(R (R (R (R Z6889 u21 21) u70 70) u71 71) u85 85),Z3226,Z3226⟩⟩,⟨⟨Z1154,Z4355,Z7764,Z1154⟩,⟨Z1850,Z5303,Z1850,Z1850⟩,⟨(R u114 (R u113 Z2554 113) 114),(R (R Z6246 u21 21) u85 85),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3422,(R Z6998 u70 70),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3644,(R (R Z7339 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1376,Z4772,Z1376,Z1376⟩,⟨Z2110,Z5596,Z2110,Z2110⟩,⟨Z2866,(R (R Z6489 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3829,(R (R Z7502 u21 21) u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5053,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z5743,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,(R (R (R Z6736 u21 21) u71 71) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z992,Z4131,(R (R Z7655 u21 21) u85 85),Z992⟩,⟨(R u96 Z1657 96),Z5213,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),(R (R Z5984 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3260,(R Z6930 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u32 Z1209 32),Z4419,Z7793,(R u32 Z1209 32)⟩,⟨(R u101 Z1899 101),Z5363,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u114 Z2666 114),(R (R (R Z6303 u21 21) u77 77) u85 85),(R u114 Z2666 114),(R u114 Z2666 114)⟩,⟨Z3452,(R Z7028 u70 70),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3509,(R (R (R Z7095 u21 21) u71 71) u85 85),(R u1 Z41 1)⟩,⟨Z1255,Z4609,Z1255,Z1255⟩,⟨Z1984,Z5435,Z1984,Z1984⟩,⟨Z2748,Z6396,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z501 74),Z3706,Z7392,(R u74 Z501 74)⟩,⟨Z1406,Z4836,Z1406,Z1406⟩,⟨(R u74 Z2169 74),Z5650,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6575,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z743,Z3863,Z7551,Z743⟩,⟨(R u32 Z1573 32),Z5091,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,Z5786,Z2305,Z2305⟩,⟨(R Z3155 u117 117),Z6808,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1025,Z4241,(R (R Z7682 u21 21) u85 85),Z1025⟩,⟨(R (R Z1788 u3 3) u51 51),Z5249,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2465 48),(R (R (R Z6056 u21 21) u70 70) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3325,(R Z6964 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3559,(R Z7130 u71 71),Z185⟩,⟨Z1322,Z4685,Z1322,Z1322⟩,⟨(R Z2028 u71 71),Z5490,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2780,(R (R Z6454 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3760,(R (R (R Z7431 u21 21) u77 77) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z4902,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,Z5691,Z2209,Z2209⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3883,(R (R Z7576 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5139,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z5848,Z2348,Z2348⟩,⟨Z3190,Z6842,Z3190,Z3190⟩⟩,⟨⟨(R Z1117 u21 21),Z4319,Z7739,(R Z1117 u21 21)⟩,⟨Z1828,Z5267,Z1828,Z1828⟩,⟨(R u112 Z2483 112),(R Z6130 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3375,(R Z6983 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3616,Z7311,(R Z268 u5 5)⟩,⟨(R u74 Z1347 74),Z4733,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2067 112),Z5547,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2822,(R (R Z6476 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R Z591 u10 10),Z3806,(R Z7458 u77 77),(R Z591 u10 10)⟩,⟨Z1482,Z4940,Z1482,Z1482⟩,⟨Z2233,Z5722,Z2233,Z2233⟩,⟨Z3055,(R (R Z6716 u70 70) u77 77),Z3055,Z3055⟩⟩,⟨⟨Z936,Z4047,(R (R Z7641 u21 21) u85 85),Z936⟩,⟨(R u96 Z1645 96),Z5184,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z5930,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3233,(R (R Z6899 u70 70) u71 71),Z3233,Z3233⟩⟩,⟨⟨Z1173,Z4363,Z7777,Z1173⟩,⟨Z1854,Z5308,Z1854,Z1854⟩,⟨(R u114 (R u113 Z2558 113) 114),Z6270,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3428,(R Z7003 u70 70),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z357,Z3651,Z7344,Z357⟩,⟨Z1383,Z4778,Z1383,Z1383⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5606,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2872,Z6496,Z2872,Z2872⟩⟩,⟨⟨Z671,Z3842,(R (R Z7507 u21 21) u85 85),Z671⟩,⟨(R u32 Z1530 32),Z5059,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z5747,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3107,(R Z6745 u71 71),Z3107,Z3107⟩⟩,⟨⟨Z1001,Z4177,(R (R Z7659 u21 21) u85 85),Z1001⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5219,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2428 112),Z6008,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6936 u70 70) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u32 Z1216 32),Z4489,Z7822,(R u32 Z1216 32)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5372,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u114 Z2670 114),(R Z6316 u77 77),(R u114 Z2670 114),(R u114 Z2670 114)⟩,⟨Z3460,(R Z7032 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3515,(R (R (R Z7108 u21 21) u71 71) u85 85),Z152⟩,⟨(R (R Z1280 u9 9) u57 57),Z4619,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1997,Z5446,Z1997,Z1997⟩,⟨(R Z2755 u50 50),(R (R Z6403 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3713,(R Z7408 u77 77),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1410,Z4851,Z1410,Z1410⟩,⟨(R u74 Z2177 74),Z5659,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u114 Z2986 114),Z6582,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z3869,Z7560,(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1577 32),Z5101,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2314,Z5813,Z2314,Z2314⟩,⟨Z3163,(R (R Z6819 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z1034,Z4249,(R (R Z7686 u21 21) u85 85),Z1034⟩,⟨(R (R Z1812 u97 97) u115 115),Z5255,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6076 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3331,(R Z6969 u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3564,(R Z7136 u71 71),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1331 u10 10),Z4709,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u48 Z2038 48),Z5505,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2790,(R (R Z6459 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z557,Z3764,(R Z7435 u77 77),Z557⟩,⟨(R u96 Z1450 96),Z4915,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z5704,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),Z6672,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z3983,Z7595,Z883⟩,⟨(R u32 Z1627 32),Z5143,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z5859,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3206,Z6863,Z3206,Z3206⟩⟩,⟨⟨Z1139,Z4331,Z7750,Z1139⟩,⟨Z1839,Z5280,Z1839,Z1839⟩,⟨(R u49 Z2500 49),(R Z6150 u71 71),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3385,(R Z6989 u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z308,Z3620,Z7319,Z308⟩,⟨(R u74 Z1353 74),Z4751,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2074 112),Z5564,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6480 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z600,Z3816,(R Z7473 u77 77),Z600⟩,⟨Z1505,Z4978,Z1505,Z1505⟩,⟨Z2238,Z5729,Z2238,Z2238⟩,⟨Z3067,(R Z6720 u70 70),Z3067,Z3067⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4073,(R (R Z7646 u21 21) u85 85),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5191,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R Z5956 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3248,(R Z6921 u70 70),Z3248,Z3248⟩⟩,⟨⟨(R Z1196 u85 85),Z4387,Z7783,(R Z1196 u85 85)⟩,⟨Z1863,Z5312,Z1863,Z1863⟩,⟨Z2646,Z6278,Z2646,Z2646⟩,⟨Z3434,(R Z7007 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z372,Z3671,Z7355,Z372⟩,⟨Z1390,Z4799,Z1390,Z1390⟩,⟨Z2141,Z5622,Z2141,Z2141⟩,⟨Z2888,Z6516,Z2888,Z2888⟩⟩,⟨⟨(R Z697 u10 10),Z3850,(R (R Z7511 u21 21) u85 85),(R Z697 u10 10)⟩,⟨(R u32 Z1534 32),Z5063,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z5751,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,Z6775,Z3115,Z3115⟩⟩,⟨⟨Z1009,Z4201,(R (R Z7670 u21 21) u85 85),Z1009⟩,⟨(R Z1733 u50 50),Z5229,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2432 112),Z6020,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6947 u21 21) u70 70) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u96 Z1229 96),Z4529,Z7827,(R u96 Z1229 96)⟩,⟨Z1943,Z5400,Z1943,Z1943⟩,⟨Z2674,Z6350,Z2674,Z2674⟩,⟨Z3488,(R (R Z7068 u71 71) u77 77),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3533,(R (R (R Z7113 u21 21) u71 71) u85 85),Z161⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4643,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2002,Z5456,Z2002,Z2002⟩,⟨(R u114 Z2771 114),Z6432,(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨Z518,Z3724,(R Z7412 u77 77),Z518⟩,⟨(R u32 Z1419 32),Z4863,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2182 74),Z5669,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u114 Z2990 114),Z6600,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z777,Z3875,(R (R Z7567 u21 21) u85 85),Z777⟩,⟨(R u32 Z1581 32),Z5107,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u101 Z2326 101),Z5821,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3167,(R (R Z6824 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z1039,Z4275,Z7696,Z1039⟩,⟨Z1818,Z5259,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z6090 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3339,(R (R (R Z6975 u21 21) u70 70) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3570,(R Z7152 u71 71),(R Z193 u66 66)⟩,⟨(R u74 Z1336 74),Z4717,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2045 48),Z5531,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2797,(R (R Z6468 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z563 u67 67),Z3771,(R Z7446 u77 77),(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),Z4922,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,Z5708,Z2225,Z2225⟩,⟨Z3044,Z6686,Z3044,Z3044⟩⟩,⟨⟨(R Z906 u50 50),Z3999,Z7614,(R Z906 u50 50)⟩,⟨(R u32 Z1632 32),Z5147,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z5866,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,Z6868,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4343,Z7757,(R (R Z1145 u70 70) u85 85)⟩,⟨Z1845,Z5290,Z1845,Z1845⟩,⟨(R u114 (R u113 Z2550 113) 114),(R Z6162 u71 71),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3394,(R Z6994 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3637,(R (R Z7334 u21 21) u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨Z1363,Z4763,Z1363,Z1363⟩,⟨(R Z2105 u9 9),Z5582,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2840,(R (R Z6484 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z621,Z3824,Z7492,Z621⟩,⟨(R (R Z1516 u77 77) u85 85),Z5036,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2242,Z5735,Z2242,Z2242⟩,⟨Z3080,(R Z6726 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4111,(R (R Z7650 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5202,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),(R Z5972 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3254,(R Z6926 u70 70),Z3254,Z3254⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4407,Z7788,(R (R Z1200 u71 71) u85 85)⟩,⟨Z1867,Z5348,Z1867,Z1867⟩,⟨(R (R Z2650 u50 50) u51 51),Z6290,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3443,(R Z7019 u70 70),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z398,Z3680,Z7360,Z398⟩,⟨Z1397,Z4810,Z1397,Z1397⟩,⟨Z2153,Z5628,Z2153,Z2153⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨Z735,Z3855,Z7529,Z735⟩,⟨(R u96 Z1548 96),Z5067,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z5767,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3126 u57 57),Z6793,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z1016,Z4213,(R (R Z7674 u21 21) u85 85),Z1016⟩,⟨Z1749,Z5236,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6040 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3317,(R Z6955 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u96 Z1238 96),Z4541,Z7845,(R u96 Z1238 96)⟩,⟨Z1950,Z5412,Z1950,Z1950⟩,⟨(R u49 Z2692 49),(R (R Z6356 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3495,(R (R (R Z7083 u21 21) u71 71) u85 85),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R Z7092 u71 71),(R u1 Z36 1)⟩,⟨(R u96 Z1247 96),Z4587,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u101 Z1958 101),Z5427,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2742,Z6384,Z2742,Z2742⟩⟩,⟨⟨(R Z405 u70 70),Z3701,Z7379,(R Z405 u70 70)⟩,⟨Z1402,Z4831,Z1402,Z1402⟩,⟨(R u74 Z2166 74),Z5647,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6568,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z740,Z3860,Z7546,Z740⟩,⟨(R u96 Z1559 96),Z5072,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z5776,Z2295,Z2295⟩,⟨Z3147,Z6802,Z3147,Z3147⟩⟩,⟨⟨Z1022,Z4235,(R (R Z7679 u21 21) u85 85),Z1022⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨(R u48 Z2460 48),(R Z6051 u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3322,(R Z6960 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3553,(R Z7119 u71 71),(R Z166 u3 3)⟩,⟨Z1312,Z4671,Z1312,Z1312⟩,⟨(R u101 Z2015 101),Z5472,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2776,(R (R Z6451 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3756,(R (R (R Z7428 u21 21) u77 77) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z4898,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z5684,Z2203,Z2203⟩,⟨Z3005,Z6646,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3880,(R (R Z7573 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5133,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2335 101),Z5837,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3182,Z6834,Z3182,Z3182⟩⟩,⟨⟨Z1113,Z4303,Z7735,Z1113⟩,⟨Z1824,Z5264,Z1824,Z1824⟩,⟨(R u112 Z2480 112),(R (R (R Z6121 u21 21) u71 71) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3357,(R (R (R Z6980 u21 21) u70 70) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z264,Z3613,(R Z7166 u71 71),Z264⟩,⟨(R u74 Z1341 74),Z4727,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2061 112),Z5540,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2810 u51 51),(R (R Z6473 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z587 u10 10),Z3797,(R Z7452 u77 77),(R Z587 u10 10)⟩,⟨Z1476,Z4932,Z1476,Z1476⟩,⟨Z2230,Z5716,Z2230,Z2230⟩,⟨(R (R Z3051 u115 115) u121 121),Z6710,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u114 Z924 114),Z4037,(R (R Z7638 u21 21) u85 85),(R u114 Z924 114)⟩,⟨(R u32 Z1642 32),Z5173,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z5872,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3228,(R (R Z6890 u70 70) u71 71),Z3228,Z3228⟩⟩,⟨⟨Z1167,Z4357,Z7767,Z1167⟩,⟨Z1851,Z5304,Z1851,Z1851⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R Z6248 u21 21) u85 85),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3424,(R Z6999 u70 70),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z353,Z3645,(R (R Z7340 u21 21) u85 85),Z353⟩,⟨Z1379,Z4773,Z1379,Z1379⟩,⟨(R (R Z2131 u73 73) u97 97),Z5597,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2867,(R (R Z6490 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3830,(R (R Z7503 u21 21) u85 85),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5056,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z5744,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3103,(R Z6741 u71 71),Z3103,Z3103⟩⟩,⟨⟨Z993,Z4135,(R (R Z7656 u21 21) u85 85),Z993⟩,⟨(R u96 Z1658 96),Z5215,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z5992,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3261,(R Z6931 u70 70),Z3261,Z3261⟩⟩,⟨⟨(R u32 Z1210 32),Z4445,Z7819,(R u32 Z1210 32)⟩,⟨(R u101 (R u69 Z1901 69) 101),Z5368,(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,⟨(R u114 Z2667 114),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u114 Z2667 114),(R u114 Z2667 114)⟩,⟨Z3454,(R Z7029 u70 70),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3510,(R Z7100 u71 71),(R u1 Z42 1)⟩,⟨(R Z1275 u9 9),Z4611,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z1994,Z5436,Z1994,Z1994⟩,⟨Z2749,Z6400,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z504 74),Z3708,(R (R (R Z7399 u21 21) u77 77) u85 85),(R u74 Z504 74)⟩,⟨Z1407,Z4841,Z1407,Z1407⟩,⟨Z2170,Z5652,Z2170,Z2170⟩,⟨(R u114 Z2983 114),Z6576,(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨Z747,Z3864,Z7553,Z747⟩,⟨(R u32 Z1574 32),Z5093,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2307,Z5787,Z2307,Z2307⟩,⟨(R (R Z3156 u117 117) u121 121),Z6811,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1027,Z4243,(R (R Z7683 u21 21) u85 85),Z1027⟩,⟨(R (R Z1789 u3 3) u51 51),Z5251,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6057 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3326,(R Z6966 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3560,(R Z7131 u71 71),Z186⟩,⟨Z1325,Z4689,Z1325,Z1325⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨(R Z2784 u117 117),(R (R Z6455 u21 21) u85 85),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z544,Z3761,(R (R (R Z7432 u21 21) u77 77) u85 85),Z544⟩,⟨(R u96 Z1444 96),Z4903,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,Z5692,Z2212,Z2212⟩,⟨(R (R Z3020 u51 51) u57 57),Z6664,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3884,(R (R Z7577 u21 21) u85 85),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z5140,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z5849,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3191,Z6845,Z3191,Z3191⟩⟩,⟨⟨(R Z1119 u21 21),Z4323,Z7740,(R Z1119 u21 21)⟩,⟨Z1830,Z5272,Z1830,Z1830⟩,⟨(R u112 Z2484 112),(R Z6134 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3378,(R Z6985 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3617,Z7316,(R Z269 u5 5)⟩,⟨(R u74 Z1349 74),Z4734,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2070 112),Z5550,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2823,(R (R Z6477 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R u74 Z593 74),Z3808,(R Z7459 u77 77),(R u74 Z593 74)⟩,⟨Z1485,Z4946,Z1485,Z1485⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨Z3056,(R Z6717 u70 70),Z3056,Z3056⟩⟩,⟨⟨Z941,Z4053,(R (R Z7642 u21 21) u85 85),Z941⟩,⟨(R u96 Z1646 96),Z5185,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z5934,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3234,(R Z6918 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1181,Z4367,Z7779,Z1181⟩,⟨Z1857,Z5309,Z1857,Z1857⟩,⟨(R u114 Z2574 114),Z6272,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3430,(R Z7004 u70 70),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z359,Z3654,Z7347,Z359⟩,⟨Z1385,Z4779,Z1385,Z1385⟩,⟨Z2136,Z5613,Z2136,Z2136⟩,⟨Z2873,Z6508,Z2873,Z2873⟩⟩,⟨⟨Z679,Z3847,(R (R Z7508 u21 21) u85 85),Z679⟩,⟨(R u32 Z1531 32),Z5060,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z5748,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3108,Z6765,Z3108,Z3108⟩⟩,⟨⟨Z1002,Z4193,(R (R Z7667 u21 21) u85 85),Z1002⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z6012,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6939 u70 70) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u32 Z1218 32),Z4501,Z7824,(R u32 Z1218 32)⟩,⟨Z1924,Z5375,Z1924,Z1924⟩,⟨Z2671,(R Z6328 u77 77),Z2671,Z2671⟩,⟨Z3462,(R Z7034 u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3527,(R (R (R Z7109 u21 21) u71 71) u85 85),Z158⟩,⟨Z1281,Z4631,Z1281,Z1281⟩,⟨(R Z1998 u37 37),Z5451,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2756 u50 50),(R (R Z6404 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3715,(R Z7409 u77 77),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1411,Z4854,Z1411,Z1411⟩,⟨(R u74 Z2178 74),Z5660,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u114 Z2987 114),Z6584,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R Z773 u77 77),Z3870,Z7561,(R Z773 u77 77)⟩,⟨(R u32 Z1578 32),Z5103,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2316 u37 37),Z5815,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3164,(R (R Z6820 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z1036,Z4251,(R (R Z7687 u21 21) u85 85),Z1036⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5256,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6080 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3333,(R (R (R Z6971 u21 21) u70 70) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3566,(R Z7141 u71 71),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1332 u10 10),Z4711,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u48 Z2039 48),Z5506,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2791,(R (R Z6460 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3765,(R Z7440 u77 77),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z4916,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,Z5705,Z2219,Z2219⟩,⟨Z3031,Z6680,Z3031,Z3031⟩⟩,⟨⟨Z894,Z3987,Z7602,Z894⟩,⟨(R u32 Z1628 32),Z5144,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z5862,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,Z6864,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4333,Z7751,(R (R Z1142 u70 70) u85 85)⟩,⟨Z1840,Z5282,Z1840,Z1840⟩,⟨(R u49 Z2501 49),(R Z6156 u71 71),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3388,(R Z6990 u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z309,Z3632,(R (R Z7320 u21 21) u85 85),Z309⟩,⟨Z1355,Z4754,Z1355,Z1355⟩,⟨(R u112 Z2076 112),Z5565,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6481 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u74 Z605 74),Z3820,(R Z7485 u77 77),(R u74 Z605 74)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5001,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2239,Z5731,Z2239,Z2239⟩,⟨Z3075,(R Z6721 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4105,(R (R Z7647 u21 21) u85 85),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5192,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,(R Z5958 u71 71),Z2401,Z2401⟩,⟨Z3249,(R Z6922 u70 70),Z3249,Z3249⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z4391,Z7784,(R (R Z1197 u71 71) u85 85)⟩,⟨Z1864,Z5326,Z1864,Z1864⟩,⟨Z2647,Z6282,Z2647,Z2647⟩,⟨Z3436,(R Z7016 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z377,Z3672,Z7356,Z377⟩,⟨Z1394,Z4802,Z1394,Z1394⟩,⟨Z2142,Z5623,Z2142,Z2142⟩,⟨Z2890,Z6524,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z716 74),Z3852,Z7522,(R u74 Z716 74)⟩,⟨(R u32 Z1535 32),Z5064,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z5760,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3120,(R Z6779 u77 77),Z3120,Z3120⟩⟩,⟨⟨Z1010,Z4203,(R (R Z7671 u21 21) u85 85),Z1010⟩,⟨(R Z1735 u50 50),Z5230,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2433 112),Z6022,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6949 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u96 Z1232 96),Z4535,Z7828,(R u96 Z1232 96)⟩,⟨Z1944,Z5402,Z1944,Z1944⟩,⟨(R Z2679 u115 115),(R (R Z6353 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3489,(R (R (R (R Z7070 u21 21) u71 71) u77 77) u85 85),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z3534,(R (R (R Z7114 u21 21) u71 71) u85 85),(R Z162 u3 3)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4647,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u101 Z2004 101),Z5459,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u114 Z2772 114),Z6440,(R u114 Z2772 114),(R u114 Z2772 114)⟩⟩,⟨⟨Z519,Z3733,(R (R (R Z7423 u21 21) u77 77) u85 85),Z519⟩,⟨(R u32 Z1420 32),Z4868,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z5671,Z2183,Z2183⟩,⟨Z2991,Z6632,Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3876,(R (R Z7568 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5110,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2327,Z5832,Z2327,Z2327⟩,⟨Z3175,(R (R Z6825 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z1040,Z4279,Z7698,Z1040⟩,⟨Z1819,Z5260,Z1819,Z1819⟩,⟨(R u112 Z2476 112),(R Z6092 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3351,(R (R (R Z6976 u21 21) u70 70) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z259,Z3572,(R Z7153 u71 71),Z259⟩,⟨Z1337,Z4719,Z1337,Z1337⟩,⟨(R u48 Z2047 48),Z5534,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2801,(R (R Z6469 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3773,(R Z7447 u77 77),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z4923,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z5712,Z2226,Z2226⟩,⟨(R (R Z3046 u115 115) u121 121),Z6688,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z907 u50 50),Z4023,(R (R Z7633 u21 21) u85 85),(R Z907 u50 50)⟩,⟨(R u32 Z1633 32),Z5152,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z5867,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3222,Z6876,Z3222,Z3222⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4345,Z7758,(R (R Z1146 u70 70) u85 85)⟩,⟨Z1846,Z5293,Z1846,Z1846⟩,⟨(R u114 (R u113 Z2551 113) 114),(R Z6166 u71 71),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3395,(R Z6995 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3639,(R (R Z7336 u21 21) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨Z1368,Z4767,Z1368,Z1368⟩,⟨(R (R Z2107 u9 9) u57 57),Z5584,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2841,(R (R Z6485 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z622,Z3826,Z7497,Z622⟩,⟨(R (R Z1517 u77 77) u85 85),Z5039,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2243 48),Z5736,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3087,(R Z6728 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4117,(R (R Z7651 u21 21) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5203,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z5978,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3255,(R Z6927 u70 70),Z3255,Z3255⟩⟩,⟨⟨Z1201,Z4409,Z7790,Z1201⟩,⟨Z1868,Z5351,Z1868,Z1868⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6300 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3445,(R Z7020 u70 70),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3682,Z7361,(R (R Z400 u70 70) u71 71)⟩,⟨Z1398,Z4811,Z1398,Z1398⟩,⟨Z2157,Z5629,Z2157,Z2157⟩,⟨Z2958,Z6552,Z2958,Z2958⟩⟩,⟨⟨Z736,Z3856,Z7530,Z736⟩,⟨(R u96 Z1549 96),Z5068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z5768,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3130 u57 57),(R (R Z6794 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1017,Z4219,(R (R Z7675 u21 21) u85 85),Z1017⟩,⟨(R u114 Z1750 114),Z5238,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2437 112),(R (R Z6044 u70 70) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3318,(R Z6956 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u96 Z1241 96),Z4551,Z7849,(R u96 Z1241 96)⟩,⟨(R u101 Z1951 101),Z5414,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z2705 u21 21) u37 37),Z6360,(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,⟨Z3496,(R Z7085 u71 71),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43208 ok43208)
