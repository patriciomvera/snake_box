import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918823943845543952) (lf 945864778902454322) (lf 57349)) (node (lf 3288719375) (lf 8043735271623384268840) (lf 3288719375) (lf 3288719375)) (node (lf 100949364644900102929432590) (lf 666607514057605128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 945837291111743508) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 95117487743115) (lf 1144006675268616232) (lf 9076743949046417866822) (lf 95117487743115)) (node (lf 65425170161715) (lf 9298276008120105762874) (lf 65425170161715) (lf 65425170161715)) (node (lf 1098997070630109332) (lf 639588114645499916) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 115457138711701987074490430) (lf 909809595080851478) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1220629) (lf 918844286085726280) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 141296774479886) (lf 12684992669) (lf 12684992669)) (node (lf 16779010250) (lf 8707809035685718540300) (lf 16779010250) (lf 16779010250)) (node (lf 3211559) (lf 1126015363751493658) (lf 3211559) (lf 3211559))) (node (node (lf 104464276177038) (lf 6862972500923845558288) (lf 104464276177038) (lf 104464276177038)) (node (lf 127008023060679) (lf 141303619682354) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 78072305451022) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 135247849914404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 129749620686898) (lf 4630618117)) (node (lf 3288719401) (lf 8855364991469339918380) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 74769341120520) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968363702) (lf 82467935698966) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 43433863553039) (lf 819750800632234030) (lf 1062960569982451786) (lf 43433863553039)) (node (lf 8120639543) (lf 9371927886321861476428) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 675616912335618060) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105593) (lf 2550431770) (lf 2105593) (lf 2105593))) (node (node (lf 47832447049751) (lf 1135019267223158860) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 8657338394) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 7453160223793056235534) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 115454224154660) (lf 3457327) (lf 3457327))) (node (node (lf 3557072901) (lf 7600770212876601507868) (lf 3557072901) (lf 3557072901)) (node (lf 99135754527527676485877768) (lf 141300532576326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856700463) (lf 9002956941965119864846) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342703) (lf 6979731494) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134925950981) (lf 878297595452440606) (lf 945866977925742660) (lf 40134925950981)) (node (lf 11879653521) (lf 8043708253324154880046) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 1062924286098194440) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 1071939182068531222) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 927828394321764490) (lf 927840490224205876) (lf 1108015258624950376) (lf 927828394321764490)) (node (lf 4094124059) (lf 141296371531784) (lf 4094124059) (lf 4094124059)) (node (lf 1777753) (lf 891789696731217932) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 115454224154650) (lf 3211529) (lf 3211529))) (node (node (lf 118757323341960) (lf 981902379597906006) (lf 118757323341960) (lf 118757323341960)) (node (lf 96718788214909369626001440) (lf 8657453092) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17181638864) (lf 78067876003854) (lf 17181638864) (lf 17181638864)) (node (lf 3506497) (lf 137447141163044) (lf 3506497) (lf 3506497))) (node (node (lf 89464347826477860678582308) (lf 7822338307344378200092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 120410282221707) (lf 1157562557281550418) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 9002686729286012026900) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 1107994367903711270) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 1134996726899245086) (lf 137447141605444) (lf 221195)) (node (lf 33538661720085) (lf 9150666024534118629430) (lf 33538661720085) (lf 33538661720085)) (node (lf 1089990970819895490) (lf 1071931485487398920) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 114852675792889672658419804) (lf 1062931982679687190) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 114908697043081) (lf 981891933365026870) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124077) (lf 1157554856002420748) (lf 4094124077) (lf 4094124077)) (node (lf 2040025) (lf 76972793675788) (lf 2040025) (lf 2040025)) (node (lf 3277083) (lf 6979878938) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 1144052854756982908) (lf 15944730714125) (lf 15944730714125)) (node (lf 5167980613) (lf 141300800765990) (lf 5167980613) (lf 5167980613)) (node (lf 958501) (lf 78072305205262) (lf 958501) (lf 958501)) (node (lf 3342667) (lf 1107994367903711268) (lf 3342667) (lf 3342667))) (node (node (lf 4094009381) (lf 7822194193255813709854) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323595) (lf 630578719186059272) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662547) (lf 1125981278890655764) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 1071986461069115430) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 981874338628845584) (lf 1098987168514752562) (lf 155655)) (node (lf 7449468943) (lf 7600842279266732589100) (lf 7449468943) (lf 7449468943)) (node (lf 131405666967751) (lf 666607518621007880) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528440148023) (lf 891794097059708948) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112711552835723) (lf 837764099630121004) (lf 1098987168515031110) (lf 112711552835723)) (node (lf 65424633159703) (lf 9371864833728054919240) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 639588117464072204) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310388927) (lf 9224281846451064619030) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980840616371454885892) (lf 963880282359513160) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564735) (lf 1157555955648282638) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 8781713105571002810380) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 135247849914394) (lf 3326247) (lf 3326247))) (node (node (lf 270367) (lf 7527109330774125920272) (lf 270367) (lf 270367)) (node (lf 1035945575462789314) (lf 141300532297796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091597) (lf 1125977980356034574) (lf 139104396091597) (lf 139104396091597)) (node (lf 3318163) (lf 1108015258624950308) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 954852741669879836) (lf 137447141605426) (lf 1006706695)) (node (lf 3288702993) (lf 9372026947921477763116) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 909801896485879816) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 1062931982679490582) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81605370723237347941498886) (lf 927837191689322542) (lf 8781713139655863271498) (lf 81605370723237347941498886)) (node (lf 12416639157) (lf 9298239990318203011150) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 9076473701182937939980) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 111055640756250) (lf 3227907) (lf 3227907))) (node (node (lf 14429708439) (lf 981897979403911246) (lf 14429708439) (lf 14429708439)) (node (lf 12819292319) (lf 17247535130) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 9076473702282449567758) (lf 6375989279) (lf 6375989279)) (node (lf 3277107) (lf 134148203528228) (lf 3277107) (lf 3277107))) (node (node (lf 30239321546759) (lf 9371657643955939688476) (lf 30239321546759) (lf 30239321546759)) (node (lf 118761216090310) (lf 111057654333473) (lf 118761216090310) (lf 118761216090310)) (node (lf 1648386740299874350) (lf 1071934784022577166) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3457393) (lf 135247849472038) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490069641) (lf 837759151492251678) (lf 1098989367538040900) (lf 13490069641)) (node (lf 32439284441139) (lf 9371873826633658515502) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 891787497708077064) (lf 16174948497) (lf 16174948497)) (node (lf 1702429936633724986) (lf 82466727837718) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 9346855575561) (lf 1080962877555081268) (lf 1108019656671527016) (lf 9346855575561)) (node (lf 3959840795) (lf 141296371826696) (lf 3959840795) (lf 3959840795)) (node (lf 5973385289) (lf 1062926485121433612) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 137447141064730) (lf 3375377) (lf 3375377))) (node (node (lf 32437673631771) (lf 1144031964036055126) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105535) (lf 141300532297764) (lf 2105535) (lf 2105535)) (node (lf 1990851) (lf 909805195020763150) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 6979878948) (lf 3211591) (lf 3211591))) (node (node (lf 12349472937) (lf 8855364982673246896156) (lf 12349472937) (lf 12349472937)) (node (lf 981896882577490058) (lf 141303753916520) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 111225898279995991730552880) (lf 945837291111399444) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244411) (lf 1098989367538040870) (lf 3244411) (lf 3244411)))) (node (node (node (lf 13624254603) (lf 810740302842593320) (lf 1099009158747635780) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 8043699252721969889338) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 8781541966586139164680) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792886373586534460) (lf 891795194289618966) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 936845489248256136) (lf 1144014371850010678) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094074909) (lf 78073982828558) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 1125976880844259340) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391773) (lf 135247849619482) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 9371648630159615164432) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899512325) (lf 141303082745894) (lf 4899512325) (lf 4899512325)) (node (lf 16577781959) (lf 1125977980355788814) (lf 16577781959) (lf 16577781959)) (node (lf 3440975) (lf 1062960569982205988) (lf 3440975) (lf 3440975))) (node (node (lf 59926403915789) (lf 6863008537417445982238) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756332400842) (lf 5534662808028219293704) (lf 129756332400842) (lf 129756332400842)) (node (lf 2007157) (lf 1098959680723795988) (lf 2007157) (lf 2007157)) (node (lf 3506559) (lf 1126030756914511910) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597579) (lf 1144003925214478352) (lf 1062960569982206002) (lf 1597579)) (node (lf 131404458745999) (lf 9371729710346070769708) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 675614715459846152) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775538359) (lf 9002956945263654748180) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 774704907479523466) (lf 954857689941966892) (lf 9076861042636729712710) (lf 774704907479523466)) (node (lf 104465954168982) (lf 8043708269816829296716) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426781003847) (lf 8781289767206029213708) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061708850118846) (lf 1071939182069088278) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 117110136348821) (lf 1135017068199903304) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 82472029437974) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 666610812592488462) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 1099009158747635738) (lf 3522857) (lf 3522857))) (node (node (lf 24741763391493) (lf 9371864802941729341456) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729259987013) (lf 129749620391969) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168844) (lf 9076689875064563744782) (lf 138554573168844) (lf 138554573168844)) (node (lf 3473761) (lf 1126030756914511908) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1543626759) (lf 1116982328255512604) (lf 1108019656671526962) (lf 1543626759)) (node (lf 7583703057) (lf 8043618181331607306286) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 1071931485487136776) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 1125982378402201622) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 96217938927759) (lf 1080959579020197934) (lf 1071972167417921618) (lf 96217938927759)) (node (lf 12416622761) (lf 9372026973210245202010) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 891789696731136012) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 130849265975322) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 1144027565989544014) (lf 10134659209) (lf 10134659209)) (node (lf 17114325151) (lf 141301337702426) (lf 17114325151) (lf 17114325151)) (node (lf 778273) (lf 78069889187854) (lf 778273) (lf 778273)) (node (lf 3424565) (lf 108856349179940) (lf 3424565) (lf 3424565))) (node (node (lf 1324087980348203014) (lf 6862972507520915324956) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 118761216090248) (lf 1157555959674814538) (lf 118761216090248) (lf 118761216090248)) (node (lf 132507191861423) (lf 8781713106670514438158) (lf 132507191861423) (lf 132507191861423)) (node (lf 3211639) (lf 6979878950) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1138699) (lf 918823944785068062) (lf 1062964968028782660) (lf 1138699)) (node (lf 1378133375436873746) (lf 9372026949020989390894) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1522263958689046546) (lf 1071931485487251464) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204578857179) (lf 945838390623125526) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 82209907429036952849055752) (lf 837769597188259894) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665754) (lf 76968028749836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 1125976880844144652) (lf 14564384969) (lf 14564384969)) (node (lf 3522833) (lf 115454224252954) (lf 3522833) (lf 3522833))) (node (node (lf 50029859659795) (lf 1144034163059310682) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515697) (lf 141303082745892) (lf 1515697) (lf 1515697)) (node (lf 893033) (lf 1071934784022020110) (lf 893033) (lf 893033)) (node (lf 3424585) (lf 135247849619492) (lf 3424585) (lf 3424585))) (node (node (lf 3959808045) (lf 9372026939125384740892) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 1157560360003092588) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057660081) (lf 81368424153108) (lf 132507057660081) (lf 132507057660081)) (node (lf 3375485) (lf 1098993765584617510) (lf 3375485) (lf 3375485)))) (node (node (node (lf 24740152582155) (lf 918826693899681832) (lf 7748542346939895201862) (lf 24740152582155)) (node (lf 134152768102548) (lf 8043708259921224646714) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327135043605) (lf 945830695518486536) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606975676) (lf 1071939182068793366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422724115) (lf 954865386523361338) (lf 3422724115) (lf 3422724115)) (node (lf 8389107741) (lf 141296773939214) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1062926485121695756) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359007) (lf 108858631045146) (lf 3359007) (lf 3359007))) (node (node (lf 103364630315148) (lf 6641539514444890226704) (lf 103364630315148) (lf 103364630315148)) (node (lf 5704818693) (lf 141304022384678) (lf 5704818693) (lf 5704818693)) (node (lf 66528037642313) (lf 945833992576712718) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277139) (lf 115455700910116) (lf 3277139) (lf 3277139))) (node (node (lf 103365905588364) (lf 9371783745845017919518) (lf 103365905588364) (lf 103365905588364)) (node (lf 129756332400780) (lf 639585917232857096) (lf 129756332400780) (lf 129756332400780)) (node (lf 68727329169461) (lf 945837291111596052) (lf 68727329169461) (lf 68727329169461)) (node (lf 878288798419763216) (lf 115454224400434) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 2483101701) (lf 774708756574732316) (lf 1062964968028782642) (lf 2483101701)) (node (lf 1071961176731410574) (lf 7527172396562072010796) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 936862535504150670) (lf 74770146344968) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775308983) (lf 9076870022348193775636) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 918828892453732493) (lf 1116987276527599660) (lf 9224480031222948347974) (lf 918828892453732493)) (node (lf 135252682399894) (lf 9298113888429124780108) (lf 135252682399894) (lf 135252682399894)) (node (lf 65427317907479) (lf 666609715228344332) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056889) (lf 9003083047152732979222) (lf 1056889) (lf 1056889))) (node (node (lf 47830836371475) (lf 963882481382768716) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243487) (lf 1107967979624341526) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 675618011981463566) (lf 6376087639) (lf 6376087639)) (node (lf 3260715) (lf 3355754532) (lf 3260715) (lf 3260715))) (node (node (lf 2751766533) (lf 6198817663272125448220) (lf 2751766533) (lf 2751766533)) (node (lf 57729259986953) (lf 141303753916484) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399170220) (lf 8781559984283183562766) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3211631) (lf 4563812390) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4764917767) (lf 878294296917508126) (lf 1062958370958917700) (lf 4764917767)) (node (lf 16174686383) (lf 7600959373956556062766) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 74770146443272) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410180837560) (lf 891795194289356822) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 113810124955787) (lf 819754099167117364) (lf 9076870056433054236754) (lf 113810124955787)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 972895731106496662) (lf 1125976880844062732) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3449251) (lf 3355754522) (lf 3449251) (lf 3449251))) (node (node (lf 14563860617) (lf 1117009266760155220) (lf 14563860617) (lf 14563860617)) (node (lf 1056831) (lf 141304022384666) (lf 1056831) (lf 1056831)) (node (lf 106390194915959185433296928) (lf 78072305106958) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375425) (lf 129749620244516) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 7527109337371195686940) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360156401674) (lf 1157554860700041298) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1144046262788341934) (lf 675621310382129172) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3408249) (lf 135247849619494) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5033271307) (lf 963859941058854942) (lf 129749620686916) (lf 5033271307)) (node (lf 64325524299827) (lf 7896134305132256542774) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 891787497708224520) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144052860663316666) (lf 891795194289471510) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 97316511015049) (lf 954863187500105782) (lf 97316511015049) (lf 97316511015049)) (node (lf 16778756283) (lf 76970377617420) (lf 16778756283) (lf 16778756283)) (node (lf 16711885013) (lf 1071933684510408716) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 134148203626522) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 1144046257687216240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630403) (lf 137447141048353) (lf 1630403) (lf 1630403)) (node (lf 958573) (lf 78068681326606) (lf 958573) (lf 958573)) (node (lf 3195211) (lf 108858631045156) (lf 3195211) (lf 3195211))) (node (node (lf 163831125213194) (lf 6420241643651337650206) (lf 163831125213194) (lf 163831125213194)) (node (lf 59929625468997) (lf 1157560360539963508) (lf 59929625468997) (lf 59929625468997)) (node (lf 1153054011731607728) (lf 81370840072212) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3473789) (lf 130849266532390) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42333143932933) (lf 981877088682983464) (lf 9224281872839343685702) (lf 42333143932933)) (node (lf 31339772796967) (lf 9298140900131284402234) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 1098953083654569992) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827243729007) (lf 7748524306153106620438) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 5570224147) (lf 1080966176089964602) (lf 5570224147) (lf 5570224147)) (node (lf 16980091067) (lf 891790796242821134) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 7453376395475658784780) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490079) (lf 1071967769371164698) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 8855148803294062952464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834057990151) (lf 141300800766002) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941613) (lf 1107963581577969678) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 1126015363751493668) (lf 3424597) (lf 3424597))) (node (node (lf 129754989961356) (lf 9372026940224896368670) (lf 129754989961356) (lf 129754989961356)) (node (lf 61028197556239) (lf 8707502788712033533960) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664330421) (lf 1107966880112853012) (lf 139104664330421) (lf 139104664330421)) (node (lf 810737552788455440) (lf 134148203774002) (lf 810737552788455440) (lf 810737552788455440)))))) (node (node (node (node (node (lf 90117) (lf 927831143100301328) (lf 108858631045170) (lf 90117)) (node (lf 4228243495) (lf 9372080988917983051816) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300615) (lf 666607514191822856) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 81370840334356) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787531) (lf 783720904101576748) (lf 9224317901636362715206) (lf 112709673787531)) (node (lf 30239992635415) (lf 9372062984415078187066) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497172) (lf 639588115316588556) (lf 134154714497172) (lf 134154714497172)) (node (lf 140204578889967) (lf 8781559988681230073878) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 46731190509573) (lf 918844288233209928) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091053) (lf 1062927584633036814) (lf 16980091053) (lf 16980091053)) (node (lf 137453652033738) (lf 8781596011980690964492) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227943) (lf 129749620686874) (lf 3227943) (lf 3227943))) (node (node (lf 10671538318) (lf 7600842263873569800208) (lf 10671538318) (lf 10671538318)) (node (lf 127008023109831) (lf 135247849472033) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722466349) (lf 1062927584633323534) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473751) (lf 137447141605412) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483200005) (lf 900809546141335580) (lf 130849266532402) (lf 2483200005)) (node (lf 3288719377) (lf 9371873825534146887724) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 74770146426888) (lf 5436465229) (lf 5436465229)) (node (lf 9150697582724241866934) (lf 909809593067192342) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603750407) (lf 837765199141748782) (lf 1071967769371410506) (lf 25840603750407)) (node (lf 3825639465) (lf 9372026965513663807564) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 675616913275142156) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 3355738138) (lf 2105585) (lf 2105585))) (node (node (lf 10256632915856606773254) (lf 1144026466477916236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325087) (lf 17247289370) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 7748308128972945932302) (lf 8523604055) (lf 8523604055)) (node (lf 3522863) (lf 6979633188) (lf 3522863) (lf 3522863))) (node (node (lf 10773132750418941878276) (lf 7895918118056491204636) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 99135754527527676485861384) (lf 1157554859894734918) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438094895) (lf 9076743918260092289038) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375473) (lf 129749620244518) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40134926016521) (lf 810737553727979550) (lf 111057654333508) (lf 40134926016521)) (node (lf 16174686377) (lf 8855364992568851546158) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 1071931485487153160) (lf 14027432081) (lf 14027432081)) (node (lf 69827243499579) (lf 1098960780235407382) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 927837190414786698) (lf 954862087988478004) (lf 1099009158747635816) (lf 927837190414786698)) (node (lf 4228341811) (lf 1157533965012746248) (lf 4228341811) (lf 4228341811)) (node (lf 5973401685) (lf 909804095509135372) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 6979633178) (lf 3211535) (lf 3211535))) (node (node (lf 118759605059732) (lf 1080981569252753494) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564861) (lf 4563697697) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 78068681310222) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 108856349327396) (lf 3522881) (lf 3522881))) (node (node (lf 89464347826477860678582280) (lf 8043699236229295472668) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416439435) (lf 141303082745960) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 9076473705580984451092) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539321) (lf 945866977925742630) (lf 3539321) (lf 3539321)))) (node (node (node (lf 5033385995) (lf 1144003926154002462) (lf 1071986461069115460) (lf 5033385995)) (node (lf 64324987297813) (lf 9372026953419035902006) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970954113218) (lf 1107960283043233800) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792889672658419772) (lf 1071939182068645910) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114910844559497) (lf 1080963977066709046) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124061) (lf 1157555955514064908) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1062926485121548300) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 129749620391962) (lf 3293467) (lf 3293467))) (node (node (lf 85837127663781805736280084) (lf 1144052856904466556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 42336097181701) (lf 6979633185) (lf 42336097181701) (lf 42336097181701)) (node (lf 565285) (lf 1062927584633077774) (lf 565285) (lf 565285)) (node (lf 3457357) (lf 1126008766681628708) (lf 3457357) (lf 3457357))) (node (node (lf 3020201997) (lf 9371720695450234617886) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 630578721601978376) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846348531) (lf 81368424169492) (lf 16846348531) (lf 16846348531)) (node (lf 3408255) (lf 1108015258624950310) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 1080953530431176720) (lf 1107994367903711282) (lf 155659)) (node (lf 61026049777679) (lf 8043564137036567134252) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 9002677715489687502856) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826975031351) (lf 9002902902068126203924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95118293082253) (lf 900814494413422636) (lf 1107994367903989830) (lf 95118293082253)) (node (lf 93696104730989123407757334) (lf 8855365006862502707272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 7305550241306580729868) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153061709118619886) (lf 945838392099880982) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12147990677) (lf 981894680869027912) (lf 12147990677) (lf 12147990677)) (node (lf 4228341815) (lf 1157560353694859278) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 9003074034455920082956) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 137447141605402) (lf 3424553) (lf 3424553))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 270365) (lf 270365)) (node (lf 1035945575865442498) (lf 141300800766020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091565) (lf 891790798524825614) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375457) (lf 1126029657402867748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 963859940924637212) (lf 1099008059235991602) (lf 1543577607)) (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 945830694041714696) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 1071939182068449302) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 81605370723245044522893318) (lf 954858789453594670) (lf 9003074068540780544074) (lf 81605370723245044522893318)) (node (lf 12416639145) (lf 9372026966613175435342) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 76968230076428) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 115454224138266) (lf 3260675) (lf 3260675))) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 108856349040666) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 78067741704206) (lf 8523603999) (lf 8523603999)) (node (lf 3309875) (lf 135247849373732) (lf 3309875) (lf 3309875))) (node (node (lf 1324087980348211239) (lf 6862963500321660567580) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 972891882211819656) (lf 141300801011786) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192058063) (lf 1098956382189453326) (lf 132507192058063) (lf 132507192058063)) (node (lf 3482023) (lf 108856349327398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261177481) (lf 878304192522305566) (lf 1107996566926999620) (lf 110512261177481)) (node (lf 11289668611578937106450) (lf 8855419035764380090414) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8855378520966094717072) (lf 909801896485994504) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204713140443) (lf 82467935797270) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82208726765350394861289480) (lf 1116991674574110772) (lf 1126035154961088616) (lf 82208726765350394861289480)) (node (lf 8254873651) (lf 639588115115261964) (lf 8254873651) (lf 8254873651)) (node (lf 8120901717) (lf 1071933684510392332) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 4563812378) (lf 3408145) (lf 3408145))) (node (node (lf 50029859676187) (lf 1080983768276009050) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548473) (lf 6979616801) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 945833992576598030) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 129749620391972) (lf 3227975) (lf 3227975))) (node (node (lf 11812544648) (lf 8043735265026314502172) (lf 11812544648) (lf 11812544648)) (node (lf 981897982089117834) (lf 141304022384744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279994892218925104) (lf 1098959680723697684) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277179) (lf 1107996566926999590) (lf 3277179) (lf 3277179)))) (node (node (node (lf 13624270987) (lf 819747502097350696) (lf 1108016358136594500) (lf 13624270987)) (node (lf 134702859460757) (lf 8855355991966666555450) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158341) (lf 7748542312855034740744) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245805) (lf 909809593067536406) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 936845489248239752) (lf 900822190994817082) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8389107765) (lf 141296773840910) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 891789696731480076) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473693) (lf 137447141310490) (lf 3473693) (lf 3473693))) (node (node (lf 10537304204) (lf 6198817656675055681552) (lf 10537304204) (lf 10537304204)) (node (lf 5704884293) (lf 130849265991713) (lf 5704884293) (lf 5704884293)) (node (lf 8121098345) (lf 78069889384462) (lf 8121098345) (lf 8121098345)) (node (lf 3457359) (lf 1071967769371164708) (lf 3457359) (lf 3457359))) (node (node (lf 90673421238059478307602444) (lf 8043600158137004769310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114362968260748) (lf 639585915622244360) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727597867093) (lf 1107966880112754708) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539327) (lf 1108019656671526950) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 13020446858) (lf 734173611149213724) (lf 1071967769371164722) (lf 13020446858)) (node (lf 104465417232526) (lf 7527109346167288709164) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405532717199) (lf 675614717875765256) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204444672215) (lf 1071938082557460500) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 918820095555379338) (lf 963864889196724268) (lf 9076870049835984470086) (lf 918820095555379338)) (node (lf 135252682408119) (lf 8855365009061525962828) (lf 135252682408119) (lf 135252682408119)) (node (lf 47834326425623) (lf 9002650696090946486284) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105473) (lf 1098960780235964438) (lf 2105473) (lf 2105473))) (node (node (lf 116560313417877) (lf 1144024267454660680) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228309039) (lf 141297310810134) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 666610814739972110) (lf 8389369933) (lf 8389369933)) (node (lf 3162411) (lf 1108016358136594458) (lf 3162411) (lf 3162411))) (node (node (lf 3020234789) (lf 8855364976076177129488) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 141303082745924) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554573168812) (lf 7748542316153569624078) (lf 138554573168812) (lf 138554573168812)) (node (lf 3490145) (lf 1108019656671526948) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 1134996726765027356) (lf 1126035154961088562) (lf 2617368583)) (node (lf 11879702701) (lf 8855274920576303972398) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 1098953083654012936) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315284696) (lf 82465922514966) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 113810124972175) (lf 1116988376039227438) (lf 1098993765584797778) (lf 113810124972175)) (node (lf 1515701) (lf 9298276025712291807322) (lf 1515701) (lf 1515701)) (node (lf 135804116164759) (lf 1062926485121351692) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 134148203511834) (lf 3326211) (lf 3326211))) (node (node (lf 12416376981) (lf 963886879429279828) (lf 12416376981) (lf 12416376981)) (node (lf 516153) (lf 141303082745882) (lf 516153) (lf 516153)) (node (lf 761945) (lf 891790796242763790) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 111055640870948) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 7600842270470639566876) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1157560357721391178) (lf 1663051) (lf 1663051)) (node (lf 131407143362735) (lf 9003083042754686468110) (lf 131407143362735) (lf 131407143362735)) (node (lf 3252619) (lf 129749620391974) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 927831144039825438) (lf 1098993765584617540) (lf 1006739467)) (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 1522266157712302098) (lf 1098953083654127624) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204578660539) (lf 82470351716374) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 79724190736521) (lf 900819991971561526) (lf 79724190736521) (lf 79724190736521)) (node (lf 12752224443) (lf 141296639623180) (lf 12752224443) (lf 12752224443)) (node (lf 16711885015) (lf 76970377658380) (lf 16711885015) (lf 16711885015)) (node (lf 3178773) (lf 6979731482) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 1144034165206794330) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105529) (lf 141303216980004) (lf 2105529) (lf 2105529)) (node (lf 958569) (lf 1098956382188896270) (lf 958569) (lf 958569)) (node (lf 3457353) (lf 137447141310500) (lf 3457353) (lf 3457353))) (node (node (lf 1342104577880981514) (lf 9372080982320913285148) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 42336231399437) (lf 1157562559026380908) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731837136) (lf 891794094777729044) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3391869) (lf 1108000964973576230) (lf 3391869) (lf 3391869)))) (node (node (node (lf 24740957921293) (lf 927833893154439208) (lf 909835983359918150) (lf 24740957921293)) (node (lf 134153036538004) (lf 9371873833230728282170) (lf 134153036538004) (lf 134153036538004)) (node (lf 102762974726248130400632852) (lf 8781596009781667708936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060609606910140) (lf 1098960780235669526) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5570207763) (lf 963872585778118714) (lf 5570207763) (lf 5570207763)) (node (lf 12685107381) (lf 141296774037518) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1071933684510654476) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408159) (lf 1107994367903711258) (lf 3408159) (lf 3408159))) (node (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827780) (lf 17247535154) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 66528037642281) (lf 78072305303566) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293523) (lf 1071972167417741348) (lf 3293523) (lf 3293523))) (node (node (lf 129754989985965) (lf 8855364983772758523934) (lf 129754989985965) (lf 129754989985965)) (node (lf 1695823) (lf 639585918440816648) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 81370840186900) (lf 139104933028053) (lf 139104933028053)) (node (lf 756694357259911184) (lf 6979878962) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 4630585349) (lf 783715955829489692) (lf 1071972167417741362) (lf 4630585349)) (node (lf 1071961176731410574) (lf 7600977387255553949740) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1071971074416656526) (lf 74771354304520) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140204310323383) (lf 82465788215318) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171471) (lf 1135001675037114412) (lf 945866979402203210) (lf 1171471)) (node (lf 1515577) (lf 9371900864724097204300) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 666609717644263436) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056881) (lf 9076870023447705403414) (lf 1056881) (lf 1056881))) (node (node (lf 47832446984211) (lf 981896879892283468) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341871) (lf 1107967980363235350) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 675618012786769934) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 4563714084) (lf 3309867) (lf 3309867))) (node (node (lf 29140078338053) (lf 6346391615862070296604) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745221) (lf 141304022384708) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 9224281842053018107918) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 108856349179942) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4765048839) (lf 774708756708950046) (lf 1098987168514752580) (lf 4765048839)) (node (lf 11879686313) (lf 8855337970971087274030) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 74771354402824) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 909809593067274262) (lf 2056315) (lf 2056315))) (node (node (lf 113811198697611) (lf 837768497676632116) (lf 9224471030620763357266) (lf 113811198697611)) (node (lf 2039993) (lf 141303082745889) (lf 2039993) (lf 2039993)) (node (lf 1108004270019068054) (lf 76968364376076) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3482023) (lf 4563714074) (lf 3482023) (lf 3482023))) (node (node (lf 14564139159) (lf 1135023665269669972) (lf 14564139159) (lf 14564139159)) (node (lf 499745) (lf 2550431777) (lf 499745) (lf 499745)) (node (lf 1777873) (lf 1071934784021938190) (lf 1777873) (lf 1777873)) (node (lf 3408193) (lf 130849266090020) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241189) (lf 8043618171436002656284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486237360290619402) (lf 1157555960211685458) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1080995317645164718) (lf 675621310516346900) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3424633) (lf 137447141310502) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1812062219) (lf 981874339568369694) (lf 130849266532420) (lf 1812062219)) (node (lf 29140480991253) (lf 9150512902146787754038) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056162730178) (lf 909801896486141960) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135045111048782010) (lf 909809593067388950) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 114908697059465) (lf 963870386754863158) (lf 114908697059465) (lf 114908697059465)) (node (lf 16778772667) (lf 141296639967244) (lf 16778772667) (lf 16778772667)) (node (lf 1777877) (lf 1107962482066243596) (lf 1777877) (lf 1777877)) (node (lf 3326231) (lf 135247849472026) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957988797898440714) (lf 1144046259834699888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1663171) (lf 17247387686) (lf 1663171) (lf 1663171)) (node (lf 892997) (lf 78069889286158) (lf 892997) (lf 892997)) (node (lf 3244363) (lf 1062958370958917668) (lf 3244363) (lf 3244363))) (node (node (lf 163831125229578) (lf 6862963501421172195358) (lf 163831125229578) (lf 163831125229578)) (node (lf 59928551661581) (lf 5460866824533992112136) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011597390000) (lf 1062930883167944724) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3506557) (lf 134148204068902) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42334217674757) (lf 1080956280485314600) (lf 945864780378947654) (lf 42334217674757)) (node (lf 31339772698647) (lf 9371927876426256826426) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 1107960283043528712) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457138711704186634747966) (lf 891795196571336726) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3422773267) (lf 1116994973108994106) (lf 3422773267) (lf 3422773267)) (node (lf 12685058221) (lf 1157533965415399438) (lf 12685058221) (lf 12685058221)) (node (lf 137453652033738) (lf 8707754992490189996044) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522847) (lf 1107996566926999578) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 6862963493724590800912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468216364308684806) (lf 141301337702450) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 7584194637) (lf 891790796243107854) (lf 7584194637) (lf 7584194637)) (node (lf 3473749) (lf 129749620686884) (lf 3473749) (lf 3473749))) (node (node (lf 1062952877965025420) (lf 7822338313941447966760) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 9002650693891923230728) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982863572) (lf 1125981278890770452) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 819744752043212816) (lf 135247849619506) (lf 819744752043212816) (lf 819744752043212816)))))) (node (node (node (node (node (lf 155653) (lf 954852740864573456) (lf 1062958370958917682) (lf 155653)) (node (lf 3154436111) (lf 6862972516317008347180) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967755) (lf 666607514997129224) (lf 131405666967755) (lf 131405666967755)) (node (lf 69827109511255) (lf 1098959680724041748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95118293049483) (lf 810742501865848876) (lf 1062958370959196230) (lf 95118293049483)) (node (lf 65424633258023) (lf 8855355999663247949896) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915848340) (lf 639588115450806284) (lf 134154915848340) (lf 134154915848340)) (node (lf 140204578889919) (lf 9002920917566147346454) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 46732801187861) (lf 927851485340483656) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 1157554856136638478) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1062926485121990668) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 130849266532378) (lf 3260711) (lf 3260711))) (node (node (lf 12751986838) (lf 8855220860888101011472) (lf 12751986838) (lf 12751986838)) (node (lf 963883583378350274) (lf 141303753916466) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 7315497005) (lf 1071934784022282254) (lf 7315497005) (lf 7315497005)) (node (lf 3391835) (lf 1071986461069115428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 918823944650850332) (lf 134148204068914) (lf 4630683653)) (node (lf 7583703087) (lf 9298140892434703007788) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 74771354386440) (lf 5436465225) (lf 5436465225)) (node (lf 9372058511608756486326) (lf 945838390623027222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 43433863667727) (lf 900815593925050414) (lf 1098989367538286666) (lf 43433863667727)) (node (lf 8120639541) (lf 9372062994310682837068) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 675616914483101708) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195139) (lf 4563697690) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 954876381639639118) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325179) (lf 17247387674) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 675618016410648590) (lf 6376054815) (lf 6376054815)) (node (lf 3195187) (lf 129749620146212) (lf 3195187) (lf 3195187))) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 1157559257941311558) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648386740367253550) (lf 9224317870850037137422) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3408241) (lf 130849266090022) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605864921497911300) (lf 878300893987373086) (lf 1062960569982206020) (lf 79791760605864921497911300)) (node (lf 16174686353) (lf 9150512897748741242926) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 1107960283042988040) (lf 16174948553) (lf 16174948553)) (node (lf 1702429936701104186) (lf 1107967979624366102) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 927837191354310794) (lf 963869287243235380) (lf 1108016358136594536) (lf 927837191354310794)) (node (lf 34638576115739) (lf 909801896485855240) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401673) (lf 945832893064970252) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 130849265991706) (lf 3244303) (lf 3244303))) (node (node (lf 118759605059720) (lf 1117010366271782998) (lf 118759605059720) (lf 118759605059720)) (node (lf 1564857) (lf 8657600548) (lf 1564857) (lf 1564857)) (node (lf 1892547) (lf 78069889269774) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 111055641018404) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678565896) (lf 9298077833243826683932) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 981897982156300482) (lf 141303619682408) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 111225898279995991999184976) (lf 81366276587540) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3187075) (lf 111057654333478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 774711505823563816) (lf 1099008059235991620) (lf 614411)) (node (lf 93089501971846011145191444) (lf 9298276005921082507318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1125974681821151240) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658288700) (lf 1098960780235522070) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 792713258540826760) (lf 1116992774085738550) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8389107771) (lf 1157560353560641548) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 1098955282677383180) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326235) (lf 130849266237466) (lf 3326235) (lf 3326235))) (node (node (lf 85837127663781805736280076) (lf 5829873768000938803216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 17247830054) (lf 5704851525) (lf 5704851525)) (node (lf 16577847527) (lf 1071934784022036494) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 945866977925742628) (lf 3490125) (lf 3490125))) (node (node (lf 7315234853) (lf 7600842271570151194654) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871693) (lf 8707493781512778776584) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 945837291111497748) (lf 16577880275) (lf 16577880275)) (node (lf 3441023) (lf 1099009158747635750) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1161938600137375748) (lf 1116982327450206224) (lf 1126008766681628722) (lf 1161938600137375748)) (node (lf 91277957943850287122137102) (lf 8855220876281263800364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 675614713312362504) (lf 131405666967695) (lf 131405666967695)) (node (lf 1684412239320891446) (lf 9076707892761608142868) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 112710479126669) (lf 918828892922937388) (lf 1126008766681907270) (lf 112710479126669)) (node (lf 135802102669463) (lf 9371873840927309676616) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 639588119879991308) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118619838) (lf 9076743922658138800150) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14295474325) (lf 1080973872671359048) (lf 14295474325) (lf 14295474325)) (node (lf 4228341807) (lf 1157562552718147598) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 9076861010750892507148) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 1099008059235991578) (lf 3457321) (lf 3457321))) (node (node (lf 270353) (lf 7822320286348798918672) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 141301337702468) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 8707754993589701623822) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408225) (lf 1099009158747635748) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 981874339434151964) (lf 1126029657402867762) (lf 2617319431)) (node (lf 3288670225) (lf 7527109347266800336942) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 74773770305544) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445145505848) (lf 1098960780235325462) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 96216999387275) (lf 963865988708352046) (lf 9076870052035007725642) (lf 96216999387275)) (node (lf 1515703) (lf 9372081009808703979598) (lf 1515703) (lf 1515703)) (node (lf 135804250415255) (lf 76969169600524) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 6979616794) (lf 3285391) (lf 3285391))) (node (node (lf 118209782210711) (lf 1117005968225271886) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 108860308766746) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 78067875921934) (lf 778333) (lf 778333)) (node (lf 3326259) (lf 137447141064740) (lf 3326259) (lf 3326259))) (node (node (lf 1324083581899038726) (lf 9297933718055750565916) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 114362699792520) (lf 1157554860163170378) (lf 114362699792520) (lf 114362699792520)) (node (lf 140203907735759) (lf 1107963581578412046) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506545) (lf 111055641018406) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13490266249) (lf 900809546275553310) (lf 1126010965704917060) (lf 13490266249)) (node (lf 1378131176279400466) (lf 9371927869829187059758) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1728595) (lf 945830694041829384) (lf 1728595) (lf 1728595)) (node (lf 140204713140411) (lf 891795194289373206) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 82209907429036952849072140) (lf 1135006073083625524) (lf 9224480053213180903534) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 1157503178955145228) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 1098955282677268492) (lf 8120901705) (lf 8120901705)) (node (lf 3457297) (lf 108856349179930) (lf 3457297) (lf 3457297))) (node (node (lf 50031738724379) (lf 1117012565295038554) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 17247830052) (lf 1548465) (lf 1548465)) (node (lf 1597603) (lf 78072305188878) (lf 1597603) (lf 1597603)) (node (lf 3293511) (lf 130849266237476) (lf 3293511) (lf 3293511))) (node (node (lf 12349415560) (lf 9298113862040845713436) (lf 12349415560) (lf 12349415560)) (node (lf 1679437) (lf 1157555961956515948) (lf 1679437) (lf 1679437)) (node (lf 132507192107217) (lf 81366410887188) (lf 132507192107217) (lf 132507192107217)) (node (lf 3309947) (lf 1126010965704917030) (lf 3309947) (lf 3309947)))) (node (node (node (lf 111060205011083) (lf 837761900606865448) (lf 1108019656671526980) (lf 111060205011083)) (node (lf 103366442524820) (lf 9298077849736501100602) (lf 103366442524820) (lf 103366442524820)) (node (lf 46734814781461) (lf 909801898499457032) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245757) (lf 945838390623371286) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1543675923) (lf 918836589504331834) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 78067741761550) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 945832893065232396) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490077) (lf 909835981346619418) (lf 3490077) (lf 3490077))) (node (node (lf 12617752724) (lf 6346391609265000529936) (lf 12617752724) (lf 12617752724)) (node (lf 46734412128261) (lf 141303216980006) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584161833) (lf 891790796242960398) (lf 7584161833) (lf 7584161833)) (node (lf 3195219) (lf 1107996566926999588) (lf 3195219) (lf 3195219))) (node (node (lf 130304007577741) (lf 8043618172535514284062) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 639585916293333000) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727597867061) (lf 81368424267796) (lf 68727597867061) (lf 68727597867061)) (node (lf 734172510832263184) (lf 108856349327410) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 872488965) (lf 878288799225069596) (lf 1107996566926999602) (lf 872488965)) (node (lf 130854635831471) (lf 8043618180232095678508) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405532684431) (lf 9224047651573859532808) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672183) (lf 1098959680724336660) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 918828891648401546) (lf 981879287706239020) (lf 9224444002425929318470) (lf 918828891648401546)) (node (lf 135252279746710) (lf 9298086866831360507980) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426781003799) (lf 9076437672385918910476) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056895) (lf 1107967979624923158) (lf 1056895) (lf 1056895))) (node (node (lf 1237015) (lf 927853684363739212) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 141297310908438) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 675618011176157198) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 1126034055449444378) (lf 3195179) (lf 3195179))) (node (node (lf 29139809902597) (lf 9372026932528314974224) (lf 29139809902597) (lf 29139809902597)) (node (lf 57730333745223) (lf 141303216980036) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957301805228) (lf 909805197034340366) (lf 131957301805228) (lf 131957301805228)) (node (lf 3514795) (lf 1126034055449444388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 1144003926019784732) (lf 909835981346619460) (lf 4764852231)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 1107960283042971656) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812229816) (lf 82466727821334) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 113811198713999) (lf 1135002774548742190) (lf 1108000964973756498) (lf 113811198713999)) (node (lf 16711622837) (lf 9372063002007264231514) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1071933684510310412) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 135247849357338) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 981901277938794580) (lf 14563860629) (lf 14563860629)) (node (lf 516145) (lf 141303216979994) (lf 516145) (lf 516145)) (node (lf 729121) (lf 909805195020681230) (lf 729121) (lf 729121)) (node (lf 3391803) (lf 115454224252964) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 8855220867485170778140) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1157562556744679498) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773255855) (lf 9076870019049658892302) (lf 140203773255855) (lf 140203773255855)) (node (lf 3309943) (lf 130849266237478) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1812045835) (lf 954852741804097566) (lf 1108000964973576260) (lf 1812045835)) (node (lf 31339638579237) (lf 9371864822732938641460) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157846519826) (lf 1107960283043086344) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1144052860663513306) (lf 1107967979624382486) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 97316511015053) (lf 918834390481076278) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451705696443) (lf 76968230133772) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777879) (lf 76972793577484) (lf 1777879) (lf 1777879)) (node (lf 3211543) (lf 129749620244506) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 1117024659922944112) (lf 50031738707987) (lf 50031738707987)) (node (lf 2105521) (lf 141303619682340) (lf 2105521) (lf 2105521)) (node (lf 860229) (lf 1107963581577854990) (lf 860229) (lf 860229)) (node (lf 3490121) (lf 909835981346619428) (lf 3490121) (lf 3490121))) (node (node (lf 163831125229612) (lf 6420223629252828135454) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928551710733) (lf 1157559260625666158) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011731837104) (lf 909808493555646484) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3416479) (lf 1126015363751493670) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42333143965709) (lf 954855490918711336) (lf 8707773038774536716358) (lf 42333143965709)) (node (lf 1098981675520925844) (lf 8855419042361449857082) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762974726248130400518164) (lf 1062924286098735112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153060609204256956) (lf 1107967979624628246) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1812127763) (lf 981886984287633466) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 78069889245198) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 1107962482066489356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440927) (lf 1126008766681628698) (lf 3440927) (lf 3440927))) (node (node (lf 17044242358287) (lf 7526983229984559317008) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 108856349179937) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 1062927584633176078) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342675) (lf 1098993765584617508) (lf 3342675) (lf 3342675))) (node (node (lf 129754184654988) (lf 9371873817837565493278) (lf 129754184654988) (lf 129754184654988)) (node (lf 61028197556295) (lf 7453124191697502322696) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 1062930883168059412) (lf 139104933028021) (lf 139104933028021)) (node (lf 774708755769425936) (lf 129749620391986) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1409392645) (lf 810737553593761820) (lf 1098993765584617522) (lf 1409392645)) (node (lf 130854635823246) (lf 8043699245025388494892) (lf 130854635823246) (lf 130854635823246)) (node (lf 1071971074416623758) (lf 891787497707880456) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204310192311) (lf 82465922433046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603766799) (lf 1144008874291871788) (lf 8781596046065551425610) (lf 25840603766799)) (node (lf 3825655861) (lf 8855419052257054507084) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 8707529812508821061644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105599) (lf 9076897045045469675542) (lf 2105599) (lf 2105599))) (node (node (lf 30238650327047) (lf 1080976071694614604) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 1157560354231730198) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 675618013994729486) (lf 8523604059) (lf 8523604059)) (node (lf 3326251) (lf 108856349081636) (lf 3326251) (lf 3326251))) (node (node (lf 3557138469) (lf 6420178592157042720796) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 909835981346619425) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 945833994053369870) (lf 69826572574799) (lf 69826572574799)) (node (lf 3285391) (lf 111055640870950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 878296495940796446) (lf 1107994367903711300) (lf 1122313)) (node (lf 11879686289) (lf 9371846805035894243374) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 891787497707978760) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979483) (lf 945838390623109142) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 113811198828687) (lf 900818892459933748) (lf 9224480037820018114642) (lf 113811198828687)) (node (lf 1531963) (lf 74769206878216) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 76969169682444) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3514795) (lf 108856349081626) (lf 3514795) (lf 3514795))) (node (node (lf 12416360585) (lf 1144030864524427348) (lf 12416360585) (lf 12416360585)) (node (lf 466977) (lf 17247289380) (lf 466977) (lf 466977)) (node (lf 2105561) (lf 1107963581577773070) (lf 2105561) (lf 2105561)) (node (lf 3440961) (lf 134148203626532) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241161) (lf 9297996768450533867548) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1157559258746617938) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788145326) (lf 675621311321653268) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3449251) (lf 945864778902454310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122891) (lf 1080953531370700830) (lf 134148204068932) (lf 122891)) (node (lf 64324987412517) (lf 8855401025763917086774) (lf 64324987412517) (lf 64324987412517)) (node (lf 981902380739748034) (lf 74773770567688) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144052310303523002) (lf 945838390623223830) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 114910844559503) (lf 963877534855512118) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548349) (lf 1157536164304470028) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 76970377756684) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 111055641018394) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 1135043456478969976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1728707) (lf 17247535142) (lf 1728707) (lf 1728707)) (node (lf 892965) (lf 891790796242862094) (lf 892965) (lf 892965)) (node (lf 3260747) (lf 1071965570347876388) (lf 3260747) (lf 3260747))) (node (node (lf 1417261) (lf 7379472335485979164702) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 630578717038575624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 1098959680723779604) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 135247849914406) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42334217805837) (lf 1116985077504344104) (lf 8781596043866528170054) (lf 42334217805837)) (node (lf 65424767508519) (lf 9298239979323086733370) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154915848402) (lf 1125974681821446152) (lf 134154915848402) (lf 134154915848402)) (node (lf 115457138711704186634616894) (lf 9002902903167637831702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5570256915) (lf 1135009371618508858) (lf 5570256915) (lf 5570256915)) (node (lf 12685058205) (lf 1157536164438687758) (lf 12685058205) (lf 12685058205)) (node (lf 14698561738) (lf 9002902897670079692812) (lf 14698561738) (lf 14698561738)) (node (lf 3178789) (lf 1071972167417741338) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550765582) (lf 7527046280379342618640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762355195910) (lf 17247830066) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7584194605) (lf 909805195021025294) (lf 7584194605) (lf 7584194605)) (node (lf 3539285) (lf 130849266532388) (lf 3539285) (lf 3539285))) (node (node (lf 1433647) (lf 8043699242826365239336) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 9076437670186895654920) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135043461982863540) (lf 891794094777991188) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 837759150552727568) (lf 137447141310514) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 90119) (lf 963859940119330832) (lf 1071965570347876402) (lf 90119)) (node (lf 7449468967) (lf 7527055302971760164908) (lf 7449468967) (lf 7449468967)) (node (lf 114912858300559) (lf 666607516205088776) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511223) (lf 1107966880113000468) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112710479093899) (lf 819749701120606252) (lf 1071965570348154950) (lf 112710479093899)) (node (lf 65424633258007) (lf 9298077857433082495048) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 639588116256112652) (lf 1761367) (lf 1761367)) (node (lf 140204578824383) (lf 9076707893861119770646) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 46732801122309) (lf 954873083104755784) (lf 46732801122309) (lf 46732801122309)) (node (lf 9298010295745849426076) (lf 1071934784021995534) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 1107962482066784268) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 134148204068890) (lf 3309863) (lf 3309863))) (node (node (lf 12751986830) (lf 9371729694952907980816) (lf 12751986830) (lf 12751986830)) (node (lf 1035941177416278210) (lf 141304022384690) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 68726792233005) (lf 1098956382189158414) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539291) (lf 1099008059235991588) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 927831143905607708) (lf 135247849914418) (lf 4630814725)) (node (lf 3288703017) (lf 9371927868729675431980) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 891787497707962376) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 82470351618070) (lf 2039929) (lf 2039929))) (node (node (lf 81604190059559036492267526) (lf 918829992434565166) (lf 1107996566927245386) (lf 81604190059559036492267526)) (node (lf 8120639529) (lf 9372081008709192351820) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 675616916899020812) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 108856349065242) (lf 3219847) (lf 3219847))) (node (node (lf 12282224791) (lf 963883580894396494) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 4563673114) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 8781325797102559870990) (lf 8523604047) (lf 8523604047)) (node (lf 3227955) (lf 130849265991716) (lf 3227955) (lf 3227955))) (node (node (lf 25841275035655) (lf 9150296715071022415900) (lf 25841275035655) (lf 25841275035655)) (node (lf 119310502125705) (lf 1157540566511796298) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648379043718479918) (lf 1062927584633618446) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3441009) (lf 134148203626534) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11342585993) (lf 819744752982736926) (lf 1071967769371164740) (lf 11342585993)) (node (lf 8855234388183685070992) (lf 9298086850338686091310) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027399313) (lf 74771354501128) (lf 14027399313) (lf 14027399313)) (node (lf 1702428837122097210) (lf 1125982378402283542) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1187857) (lf 981883685752750132) (lf 1126030756914511976) (lf 1187857)) (node (lf 4228341787) (lf 74773770280968) (lf 4228341787) (lf 4228341787)) (node (lf 8120901719) (lf 76972793561100) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 135247849373722) (lf 3293455) (lf 3293455))) (node (node (lf 118759605043336) (lf 1135024764781297750) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564849) (lf 17247535140) (lf 1564849) (lf 1564849)) (node (lf 1892515) (lf 891790796242845710) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 115454224400420) (lf 3227973) (lf 3227973))) (node (node (lf 101166882300040) (lf 9371864809538799108124) (lf 101166882300040) (lf 101166882300040)) (node (lf 927853687049044106) (lf 135247849914401) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 111225898279995991998988336) (lf 81367216111636) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3219847) (lf 1071967769371164710) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 783718705078321192) (lf 1108015258624950340) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 9372062982216054931510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 891787499989942280) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672121417788) (lf 1107967979624480790) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 936845489248256140) (lf 1135007172595253302) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094074925) (lf 1157562552583929868) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 1107962482066341900) (lf 67626206978123) (lf 67626206978123)) (node (lf 3375389) (lf 134148203773978) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 7895909104260166680592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734143692805) (lf 129749620146209) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911047) (lf 1098956382188912654) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 111057654333476) (lf 3359055) (lf 3359055))) (node (node (lf 7315234829) (lf 8855220868584682405918) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 9076428662987640897544) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315731) (lf 81370840088596) (lf 16846315731) (lf 16846315731)) (node (lf 3473791) (lf 1108016358136594470) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335435) (lf 1134996725959720976) (lf 111057654333490) (lf 1335435)) (node (lf 131403519221903) (lf 9297942734051098345516) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717255) (lf 675614713446580232) (lf 131405532717255) (lf 131405532717255)) (node (lf 1684415537855774774) (lf 945837292588253204) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 112711552966797) (lf 927836092177694764) (lf 8781713137456840015942) (lf 112711552966797)) (node (lf 135802505322647) (lf 9372081006510169096264) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 8707502790911056789516) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153061709118554302) (lf 9224317875248083648534) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14295670933) (lf 1117002669690388552) (lf 14295670933) (lf 14295670933)) (node (lf 4228341791) (lf 82465788272662) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 9076897039547911536652) (lf 8389369941) (lf 8389369941)) (node (lf 3506473) (lf 1126029657402867738) (lf 3506473) (lf 3506473))) (node (node (lf 29140078370853) (lf 8043699229632225706000) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 17247830084) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127393965) (lf 8781541969884674048014) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440993) (lf 1108016358136594468) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 1108016358136594482) (lf 4764803079)) (node (lf 7583703081) (lf 7600896323561772761134) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 1062924286098178056) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955257345633878072) (lf 1107967979624284182) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113809185431691) (lf 981880387217866798) (lf 9224480033421971603530) (lf 113809185431691)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 76970377560076) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 129749620129818) (lf 3293443) (lf 3293443))) (node (node (lf 117659959279767) (lf 1135020366734786638) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325167) (lf 141300800765978) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 78068681228302) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 4563812388) (lf 3391797) (lf 3391797))) (node (node (lf 1324087979945549830) (lf 9371720694350722990108) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 118760746303624) (lf 1071967769371164705) (lf 118760746303624) (lf 118760746303624)) (node (lf 140203907735727) (lf 1125977980356329486) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539313) (lf 115454224400422) (lf 3539313) (lf 3539313)))) (node (node (node (lf 109962438246537) (lf 900827138461597726) (lf 115455700910148) (lf 109962438246537)) (node (lf 1378133375302656018) (lf 9298239972726016966702) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 50033618231379) (lf 74773770420232) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067032763) (lf 909809593067290646) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849072136) (lf 1144013272338382900) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 675616912134291468) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 1107962482066227212) (lf 14564384981) (lf 14564384981)) (node (lf 3490065) (lf 111055640870938) (lf 3490065) (lf 3490065))) (node (node (lf 32437673615379) (lf 1135026963804553306) (lf 32437673615379) (lf 32437673615379)) (node (lf 2105533) (lf 129749620129825) (lf 2105533) (lf 2105533)) (node (lf 133056343589026) (lf 1062927584633061390) (lf 133056343589026) (lf 133056343589026)) (node (lf 3342663) (lf 134148203773988) (lf 3342663) (lf 3342663))) (node (node (lf 101166882300040) (lf 9371927859933582409756) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458688581) (lf 1157559260491448428) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507191877809) (lf 81367216193556) (lf 132507191877809) (lf 132507191877809)) (node (lf 3342715) (lf 1071972167417741350) (lf 3342715) (lf 3342715)))) (node (node (node (lf 1155085) (lf 900812295390167080) (lf 1126035154961088580) (lf 1155085)) (node (lf 134153036562613) (lf 9371864826031473524794) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158293) (lf 9224281838754483224584) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067180221) (lf 82470351962134) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1812111379) (lf 927843788759089210) (lf 1812111379) (lf 1812111379)) (node (lf 8389107757) (lf 78073982910478) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 76972793823244) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 945864778902454298) (lf 3522845) (lf 3522845))) (node (node (lf 12617752716) (lf 6420178585559972954128) (lf 12617752716) (lf 12617752716)) (node (lf 5167947781) (lf 141303753916454) (lf 5167947781) (lf 5167947781)) (node (lf 7047028777) (lf 909805195020877838) (lf 7047028777) (lf 7047028777)) (node (lf 3227987) (lf 1126010965704917028) (lf 3227987) (lf 3227987))) (node (node (lf 130304812884109) (lf 9150422816960100646942) (lf 130304812884109) (lf 130304812884109)) (node (lf 129756131049612) (lf 639585916427550728) (lf 129756131049612) (lf 129756131049612)) (node (lf 66528305913909) (lf 891794094777843732) (lf 66528305913909) (lf 66528305913909)) (node (lf 734173610343907344) (lf 111055641018418) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1409359877) (lf 756694358065217564) (lf 115455700910130) (lf 1409359877)) (node (lf 130853696299150) (lf 9297996777246626889772) (lf 130853696299150) (lf 130853696299150)) (node (lf 1071971074416656582) (lf 74769206820872) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905775440087) (lf 9003074038853966594068) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 918828892453707914) (lf 1080958479508570156) (lf 9224471024023693590598) (lf 918828892453707914)) (node (lf 1107989974287310998) (lf 8043735291414593568844) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907527) (lf 666609713080860684) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056893) (lf 9076861016248450646038) (lf 1056893) (lf 1056893))) (node (node (lf 30238650327059) (lf 954875282128011340) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341879) (lf 82467935756310) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 675618011847245838) (lf 8389369885) (lf 8389369885)) (node (lf 3244331) (lf 1126035154961088538) (lf 3244331) (lf 3244331))) (node (node (lf 3557105701) (lf 9372080975723843518480) (lf 3557105701) (lf 3557105701)) (node (lf 48933166964745) (lf 141303619682372) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371571884) (lf 8707773007988211138574) (lf 138554371571884) (lf 138554371571884)) (node (lf 3539297) (lf 1126035154961088548) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617434119) (lf 756694358199435294) (lf 108858631045188) (lf 2617434119)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 1125974681820889096) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315055288) (lf 82467935780886) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 96217938911371) (lf 1144009973803499566) (lf 9003083080138081812562) (lf 96217938911371)) (node (lf 1515689) (lf 9372081028500401651824) (lf 1515689) (lf 1515689)) (node (lf 1108004270019068102) (lf 1107962482066145292) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3416479) (lf 137447141048346) (lf 3416479) (lf 3416479))) (node (node (lf 12416376969) (lf 1080980469741125716) (lf 12416376969) (lf 12416376969)) (node (lf 516129) (lf 141303619682330) (lf 516129) (lf 516129)) (node (lf 663585) (lf 945833992576516110) (lf 663585) (lf 663585)) (node (lf 3350935) (lf 6979731492) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 9371729701549977747484) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486230763086635018) (lf 141301337882706) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1144046262788341966) (lf 9224443971639603740686) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3375481) (lf 134148203773990) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 954870333990141982) (lf 1126015363751493700) (lf 106507)) (node (lf 33538661834789) (lf 8043618185729653817398) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 1125974681821003784) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052860663513274) (lf 82467935895574) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 114908697059469) (lf 927841589735833654) (lf 114908697059469) (lf 114908697059469)) (node (lf 137451705696443) (lf 141296639721484) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 1062926485121449996) (lf 14564368585) (lf 14564368585)) (node (lf 3227927) (lf 130849266090010) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 1135039058432458864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153025970829459632) (lf 135247849357345) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 860197) (lf 1125977980355772430) (lf 860197) (lf 860197)) (node (lf 3539273) (lf 945864778902454308) (lf 3539273) (lf 3539273))) (node (node (lf 163830319906826) (lf 6641584558137745408030) (lf 163830319906826) (lf 163830319906826)) (node (lf 44535388872717) (lf 1157562559160598638) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107209818288) (lf 945837291111481364) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3441021) (lf 129749620686886) (lf 3441021) (lf 3441021)))) (node (node (node (lf 42334217707533) (lf 963862690173468712) (lf 9076707920249398837318) (lf 42334217707533)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1071931485487693832) (lf 134704738771155) (lf 134704738771155)) (node (lf 2089087) (lf 7453376400973216923670) (lf 2089087) (lf 2089087))) (node (node (lf 3422740499) (lf 981891933633462330) (lf 3422740499) (lf 3422740499)) (node (lf 12685107357) (lf 141296774184974) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 1125976880844406796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473695) (lf 111057654333466) (lf 3473695) (lf 3473695))) (node (node (lf 86440483642843358226989070) (lf 7822131135164449013776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 47834058006599) (lf 141300532297778) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 1071934784022134798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391829) (lf 1108000964973576228) (lf 3391829) (lf 3391829))) (node (node (lf 1062952877965025420) (lf 9371927861033094037534) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 43435743043599) (lf 639585920856735752) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 1098959680723894292) (lf 136905641074869) (lf 136905641074869)) (node (lf 783715955024183312) (lf 130849266237490) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 1108000964973576242) (lf 2483134469)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 74773770223624) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9372063017957968363734) (lf 82466727739414) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 43432789811215) (lf 810743601377476654) (lf 9076743951245441122378) (lf 43432789811215)) (node (lf 3825655849) (lf 9298140910026889052236) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 9002677717688710758412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105597) (lf 9224480004834669281302) (lf 2105597) (lf 2105597))) (node (node (lf 47830836371463) (lf 1117004868713644108) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819325111) (lf 2416189466) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 7305586271203111387150) (lf 6376087583) (lf 6376087583)) (node (lf 3506477) (lf 111055640772644) (lf 3506477) (lf 3506477))) (node (node (lf 3020201989) (lf 7379409283991684235292) (lf 3020201989) (lf 3020201989)) (node (lf 99135164195684672269221896) (lf 1157536168196784198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826572574767) (lf 8781596013080202592270) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309935) (lf 115454224252966) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133315338245) (lf 783715955963707422) (lf 1126008766681628740) (lf 40133315338245)) (node (lf 16174686381) (lf 9298077843139431333934) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 74773770321928) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979451) (lf 82470351699990) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 783713206245908618) (lf 918833290969448500) (lf 1071986461069115496) (lf 783713206245908618)) (node (lf 4094124083) (lf 74769341095944) (lf 4094124083) (lf 4094124083)) (node (lf 1108003719927611542) (lf 76970377641996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 111055640772634) (lf 3547567) (lf 3547567))) (node (node (lf 14563844233) (lf 981902377450422358) (lf 14563844233) (lf 14563844233)) (node (lf 401441) (lf 3355738145) (lf 401441) (lf 401441)) (node (lf 2105553) (lf 1125977980355690510) (lf 2105553) (lf 2105553)) (node (lf 3473729) (lf 135247849472036) (lf 3473729) (lf 3473729))) (node (node (lf 57727112224777) (lf 9371783744745506291740) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 1157560358258262098) (lf 113813212455051) (lf 113813212455051)) (node (lf 1144045712428351662) (lf 675621314945531924) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473785) (lf 108858631045158) (lf 3473785) (lf 3473785)))) (node (node (node (lf 5033287691) (lf 1116982328389730334) (lf 135247849914436) (lf 5033287691)) (node (lf 64324987412501) (lf 9371909859828724056118) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771796639938) (lf 1062924286098440200) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2072701) (lf 82470351814678) (lf 2072701) (lf 2072701))) (node (node (lf 97316510998665) (lf 981884785264377910) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124085) (lf 1062926485121409036) (lf 4094124085) (lf 4094124085)) (node (lf 1777865) (lf 891789696731332620) (lf 1777865) (lf 1777865)) (node (lf 3244315) (lf 115454224400410) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 1144050655733727352) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 108856349081633) (lf 46734412161093) (lf 46734412161093)) (node (lf 958533) (lf 909805195020779534) (lf 958533) (lf 958533)) (node (lf 3293515) (lf 1098987168514752548) (lf 3293515) (lf 3293515))) (node (node (lf 3288703013) (lf 7527046288075924013086) (lf 3288703013) (lf 3288703013)) (node (lf 100344827939109294114897932) (lf 630578717172793352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846332147) (lf 1107966880112738324) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 137447141605414) (lf 3359103) (lf 3359103)))) (node (node (node (lf 86321394720907) (lf 1134999476013858856) (lf 9002956972751445442630) (lf 86321394720907)) (node (lf 34638307680295) (lf 9372026955618059157562) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551708308) (lf 5460875833932270125068) (lf 118761551708308) (lf 118761551708308)) (node (lf 115457138711704186097745982) (lf 7748542320551616135190) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 5570453523) (lf 1144016570873266234) (lf 5570453523) (lf 5570453523)) (node (lf 16980091061) (lf 78072305164302) (lf 16980091061) (lf 16980091061)) (node (lf 16779010258) (lf 8707773006888699510796) (lf 16779010258) (lf 16779010258)) (node (lf 3309861) (lf 1108000964973576218) (lf 3309861) (lf 3309861))) (node (node (lf 105014031999119) (lf 9371720687753653223440) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762757849094) (lf 141303082745906) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 68727060930637) (lf 945833992576860174) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 134148204068900) (lf 3359063) (lf 3359063))) (node (node (lf 3288719399) (lf 9371864816135868874792) (lf 3288719399) (lf 3288719399)) (node (lf 100949364644900102929465358) (lf 9224011622776840503304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004367540) (lf 909808493555908628) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 900809545336029200) (lf 909835981346619442) (lf 900809545336029200) (lf 900809545336029200)))))))
set_option maxRecDepth 524288 in
private def p34274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7125d3c4f3174d469e11884350b9546961758668a3471ee4533c7d50fa5297652e87d7969a158c5c747318e621ef43eb4a5d8d3a1a8453386a314b94686351869f0a7e0d541a781f1233f0fac2cc519d829a190459c4b5195c2078c5a8519b80be0eda8ccc2cb225303fc89451978d461a7c2c8519588aa1dc600687710f3a1aaa8c9c5650b6d46462b3838aa31f1c5c3b74b93978629962aa8b9292fb0f4c0f180c912f91c263848a6506f9295e2798a56a31b2d4c5ca518b89620e2a5a9c56316a5462634e8540937b0c8c0c349ad937a0b9417089ac937b26ac17789bca30f1ae439e438b86b20e2a1d5c43f075546163748166a3070d240c341eb85c207aa3bbc5390eee11d28bfc53922fe19f28c0c539226a45fe3ef878aa2fb0bdc0b6517b85ee0c7c1ab517988ba13f28bbc351068a084a8bac5df0a9d45ce17982d2a2e31d241be45db8d46176a39dc73b0681117622e845f0bce14028b4d169068145be1418deaa2db178c30f516b859609423ddc6bf0f2d1ae635c87ba8dd314e437487d50f19099618582648f27023c0b747778f1a1c7e3ea87768d7b1af43c9853883d714342c181eb07be1c7c3b2c7950ec9055e0e88156a2d31ce43efc7e10fbd459e1de84fc8dab1f1c36a51639ef213bc7b7426585be0a74124834122c609928b2c7d50e5d458e39787d50e75458626e8636a2bf05748aec76f0dbf1ecc36f515b968e0d5a8acc23b05f607c28abc5e30a9d455617d826ea2a705748a781d8a2a30c7c169514f8dc245363ce87188d5b057437086ad0e32076a883c3b7220e07628a5c75b0edd45263c487cca28f02ac89e874aa28b2e3422a51438ace153a8a0c0ab227f1c0c89ec7b30d891a0634a85230d0144ee2b2854e8d4f1d243538759076d44e634185650c4944de2b38f7ca26b1a5434051338faa1ba2896c69b0b92449e1a087a90f561cfa891c0050006057437086ad0eba0eea3e4c7b30f911dfe3f0877e8ecf1f843b35121a20e293a88ed1090e2943ee2b28622a1ab1c1436cc79d0db12f66351869f0d3a2ab42cf8aa894c329841bd474d8f121d325eac3bb179f441c0ed4bbd80ba08140ed4bbb81de007452f800d221a1b7a52fc0ef14bd1ad635a871c9773154c5de4bb78e361ac600686af8d621aba5d1c3bb220e43b25c0d0fb06f52d5635a870895e71c241bf8a658d6a1d3a2acc69f0d3a0d3c1a485590bc644aa361c7c70d85298e88e81b08e0312c4097455986921564351869f0d3a0d3c53283490d3e1a741a78701170129863a687890e0d1c061f98af306920d4c14985590d461a7c2718b5509f2103c1de90d50b222e8c01d8701177e2984353874906f62ee45e44a618d421a7c3b6845308ca2e642358bd90bbe17ea380c03b0d461a7c34e82850e021a9c3928251057a195c2a185b903fa06c438386b10e9a0dfc1bd849114c62eda380c03b0e021d240d7837f06f612445308bb697472e8c2a88ba096ab0d2434f869d069e2d5427e4bb987222e62530c6a30d4215d42bb8a6096f711545bbcb8d06fd2bce34f869d069e0d245798b7b16ab179c8954af3970a15645bb8b55089a2c942718af309f92dde351869f0d3a0d3c1a48a6594ca16da579c3f30826103c5798b7700662e96248837f21ae2e363a487c70ed92d5634f869d16a92e0616986588eb71ecc3ad45598d3e1a742ac8b55a1e6196256dc56316a91b7614282508ab3156489085df0db91f162aa8b968dbb2e042a98b7c8da71b743e286d28ab31a7c34e834f06921564532c5432255298e1c88b8c94bf05840ad4a5d8ad6298a52dc285092244a252cc24f224e114a3b9c7890ee518a63ce87708ab3448c27e8353069244842ef85e3052615645df8bbb177a0a1452d8a590c522eda52dc6a30d3e0ef42c88bb894b31a8c350869d14ce29842ce8a5a8ab30d241a9829321aa13f41ad84e30d461a7c8968559166e2f545328bcf0b220ef452c8adb059244a252ccbd90d461a7429e84b7174a124452e8a5f0b3a296256dc487071529962a88bc48ab313f486a912d06920d4c14984e314ca1ab438c85530ab2157c5ca8adb178544c601d81ae95b71a8c34f85910b260f940ee8b2915b60154897c20703ad2996350869f0e521dc41268a6508a544b61428bd90abe2e62890c69f0d3a4482895c2d30cad435607f90d4a253115412891278ee61e2439551258066082c0d851238d3e1a742f39121a1e6195a084c0ef02c200740844a658bde17c4532511f835e447638086a70e4a094288dd0dd0e492c761418b1c8dfb1f1437e511995c20f4c5c9511784ba093a87cd0f917994456350869f08f617ea889c79d0e5144461dc910f801a1d6c886c7b30d51442e06980670185442686e81ac949f01941dc4a0f8d461a7c5278a0ea20f1c6c882c7890ebd440e03183baa2030fd487fc3bb21fb0dfc87dd0e90eb143e62ad8b94a1ef14fc258838b025e106c05c8012949f1a8c34f85830b0e293a87acbad0ab62e2a507ca0f0afe2832879c349069e0b4a878c067002543be86f81daa1db01840ed50eb8e36076a874c7c70e911c5e3d98716a1cf079c1ea8a1ca1cb12c42314bb98ab22ee2871c20721b243860d890df8e2a43763e38700a1b70fd41bf50d980c2081c0ed50d781fa115286ac0fb1661434e01d81b0a1a310c411785750b91433e1aa83530391) (ReplayFast.packedGroup 6 0x29d44dd8a791586262a528ca511665264e1d985010d3e28941da8992944b285431f8a24949b2b9c1ea8bd284371a7c2a1869d069e0d2489583b3150e0d24575834f043527ce2a1869f0d3a0d3c1a4912b149a019c57589f307660d3c1a4821b85ae1404586821b059e13cc5384a8ba2420762526c3b303f525fe4bf8a218b4616843f0497f8d4628dc2ce8a33136a190c4bf4a1b966a13cc5eb49f5966a0b3c5eb49f387661a8c34f853f06aa0d3c543806703ee0fac2c8421b8d3a0d541a48b0915d62c341fa84f315f615a410d8b0b0cf21f842d08a4c81072b9c351869f0a7e164c1f68bd307aa020a4f2c6a30d3a27d44f9859f13c9264e2798ad30d3e14fc1f58b2907a6012c366c63d1529020e02586a30d3e2a4c2ce8a1b0b022a52040c6cd0d461a7c52189f3155202744c9808301022a4c2c38a20950f14fc5c9856708312a1651c8a8d0b3e2a2a50cca87143216045424bc581ea05d401886c58156003488686c497271a8c34e83550692084c2de4b878d3608bc2ba85ca96cb169c1db91050f3d075614282cb0362437c0ea43af8892091407443ad875a14ec1d74b51887e15022e4c69b0b912c9622380e6963b08942e34af185e2199a55cc12b055a280a552c4d1087215023c3c35f08560f7a37dc539154a05f21cfc4c906be0e7a27ac17909ea1e1c37d4ab1831a01d428a8166955b062c176807302cd2a3e12e82631bdd29be2f0835d08f61182501c4d50285271e02380be936f14fc1aa834f03ee0fb44b44659936e19621f4c69f0d3a1a8455c87e107d215cc8678a0287d30fa45e2856116991b4636887450ead258e3d686cf8f2a1b3a3e9c231086a03321f4c69f0d3a1f4c1f486a115721f8429f853d075246b454747d3a3661f4c34f869d12c2258c044c08900250fa64c389c700d21f4c29f8abb07d1271e4e38a5386b2004a514c517163a27dc33449c78fc21a7c34e8961113a29bc55d8581138d289e1a9834f04da28a2511c51705e219a40b189f78fb61bb63ca86ec939f17742a74987a1e6261a4dfc9f7139e26fc0a989a893ef27dc4f8814b14f5261e4c383590d3a288c4cb88ff0025288e34f869d0bbe195a4f1c35908220f2a4d7c3590bc243924cbc9af059e0b245c34987930e01ac0fd899693a7054c59c46598d3e1a7432c49b78d3e1a7428084fd0bce195a35fc6bf0df526be59c82cb1649265e4c3806b0d461a7c29f919f00d614fc1f6804b0d2644645d64987869e05bc351869f0a7e0d541a480e7236601b44b483c1077e2ac410c89970b26261a4cbc34f02de1f8434f869d132e274c2c089ae932f460c29f835501ce1f8434f869d136e16044cb8a53155a01cc0508acc936f1f8434e8a231422278c51385a102962cd24c3c3550692086429f80e70d3a2b845828bcd0412261c4db8073142125a6351869f009616643498968956f15cc1538a55a24e172a4fbc14d029227da4e3c9c70bba2a220fdc53f07d60d541a78a5503f528de34e8a37136d2ac6351869d170928de34f869d14a629348ce8a3692ff053459c49698d3a0d541a78ae103ee2ac44b4807d12fd2ac603a8077135d29fe5b28bc9050a2df2528cb2f07aa2b4a4fcc2f10a2e19948d1862a93a30d3c1aa81f10d461a7c02585990d262d424cac07d15c1256e2f091148fc31a7435187e112b2256c3e989d100251c363d5870c8fc31a8c34e895912b6004c351869f0d3a0d541a4806714fe084c8c18a5113f202744ca80830102012c2cc86930fc22da253fc69f0d3a1a8c55b834f0692019c0348af10ab20b5c2808b0d14fe19045584b858ace16da3f0c6a30d3a0d541a4809b04261f82555d18706811f861028a508e671f8439946e98dd205924e8c6a30d3a14fc1aa834f07d60f0403583bf1562039c0b79183155626544e889f9013e052c5754b7f80d6004a5b7c12b02892c761788166958317b48d2472f8e5e2b045c48399171d2aee351869f0b252a9e29c80cd0d761e42552c6f10f151b3603391828d771aec36647878d7e1e1a551c7a30de31f843784aa189e213b45974a2b8c1e1c943d8c7c70f611cc6350869d145509a6398826895131a8434e85690c4129be350869d06a60d2414882930bba15a4515c4b50c3d1c16382911304991f4e02591970fa528a6350869f0a9617f23e9d1b10d262e4a397cac1073a1cba349c6a30d3e1a7434987d3156d287e276919893ff13c48cc49c796fe2f441a983491541264608885fa8fa7160c51546938d461a74349472f87262e8235bcb85163a2dba349c57f0b0e28a213ac5ed05d609a4317872f0faa1ee20e7c6bf0da1012e8cb91b1232e1a743508aa50d3e2a9c3518aa306aa0d4c1a78a1f0b022f0c2b88573151227fc0e7803d0096264456189c702de1a8c34e8aa3132210d48cb869f154e287c2c08abb05de08ac349806f012a09d406880690d9629bc35b87d30cc52a865508b68a36b09fc8964aa185262a6e1428a5c94ab1a7c35191b30b3109d6350869d154a1a7c5538353069e17a42f685eb14aa2a6c08782748f531aec3d44a6f8c761a7434f8aa7069e0d2416b850114de190455051b386aa0d3c0f851b186aa0d3c0f94ac382be07742c0807301322b82560cac115852b263df87538f561d4a560cac107222b228d7c7510f7a1e9a388c6bf0e2146b62b887d6a35716845e651a98ac6)) (q (ReplayFast.packedGroup 6 0x26ae1bf8995a1d21c524c9caa1174e2cc24c7c6a30d3e1f84557863f14e9262e351869d15091ece01d8a6121a51d263a4874a8f371ecc3cd4989a21e0eea4c1c9831679261602a8a5e9307158c5ae498180c625fe27983ba92f706c4357c00d0d5e1c1a05dc03b017525a63a587998cf21d263d9879b0b511c760f181d88d6f01945d143e987d22c4c35b828716b51b3638e86490e6e1f3a349c37f0cb300343a487c70d4916ce3e3917087db15545cd404b8096151c2a2801287d31adc142828916290f061428a62877f151c009421b8cf216a20fdc6a30d4229145218571147107de3e3879883ab0fcc1dd40bb95e606c205cc48706fd02de321864107d1020e2a88a6481030194883404b8a861a8c34f869d0a7e0d541a783490096026c0fd82190106195c32a89bd010201a41e183c101ce05bc2c881f712d20fb4351869f0d3a150c041865501020f042c881fb21f10206041855901022d82041c3550096026c1a481fb04321a8c34f853f069e0b5c05c8593010601a4073816f016e0efc1e1896903aa02ec10489970cb102de1a7806902de026c1aa853f01ce0d2416b918304321a8c34f85b307821a4c104897f146e086c4c189b3145e02dc0398ae68d270d3c0b78b3513ea1a4c4d589db029628522d9c34f02de026c1aa853f01ce0d2416b918304321a8c34f896903aa0fb6104821b07da290c5238983158626ca1f6c59d130a027c4f3421b941a167450441d5869e05bc4fa8ae30d26284c4d5807512f5020e351869f0172164c1a7834905ae0d54025809b03f608640408b2f01062ec45da806d175a08240ea82cf141e021c51640b98096026c351869f06aa0d3c05c808300d20efc1f640b98b660d3c1a482d70096026c8c1835503f6086434f86cd00d205bc4c08a37043625fc4f28a47148202e4517421b8d3e2f5c4fa821a92ff28dc351897f0b3a292a4c0c1fb009608248c646cd869e0d2416b83550096026c0fd821901022ec4036808503a916ce351869f06aa0d3c28083c100d20fb62c881f683f7012c04d85430d461a7c34e853f06aa0d3c1a48a87172616cc03483bf0786039c0b785910caa07dc16b8969017607ec10283ed0cb328cc4d88a35158626021f6c04b01362a1c34f8b9307861a742a18655132d07ee56b81e716d102ee04d9183017608145038a0b13b228145078153166502ee34f8b7107da2c8a05bc1d10c7e291a040c3550096026c1a483b3150e086405b80510a861a8c34f869d00da02ec2ac86570caa0af427181fb07761d7c3c4871b03b2076c0ee82090b262f342be808083f70fe45b640bb86aa026c1a4821907660d3c16b8501017607ec5178a710412286a0fdc3b30a02026c8c183f9143627b40528a3081770ecc280809b23061a7c34e89f504120fe44f28a49148e290405cc63f13a5012e351869f0d3a0d3c1a4804b016e1964033806b017205bc56e8b2f16c2156416b8501176a07ec4df82cf0b262eb40f380ba83f71964035806703f5196602580b70a861a8c34f869d0a7e0d541a7834915fa01a41df83c301ce2b340b78aeb0b2219540fb8b05161a0b5c4b481e707db0b3c05dca250c7a285a05bc3f30766020c03380af017202ec02885430d461a7c34e80b70b260fb42ac86570caa2b5c5b482bd09c616f61ea81e715150fb61d9834f02de26dc29f83ed0d461a7c1a482d70a0219642de86cd131626244dc8a6b158629b24c5c3b314a213cc52646cd8d461a7c4c545bd8cb214fc1d983ed0d3e07442de8a3f0c7e29e232cc3b30a021a7c32c8a51149a13cc51246598766140429f83ed143a29e22dec3b314a20b3c52640b787660144351869f06aa0d3c0ee81f70b220f341db875f0f121c6c0ec82bd0cb2265a041c53f150e106a025c6a30d3e012c041806b016e164c87a40b780d6150c34f869d069e0d240ee80b7225601ac5d8834f00ce05bc1aa834905ae08540eacb2f176a0b3c280869f03aa2d84103821b946218f451a41d58d3a1f8451b85a114e502de351869d0aca159c2de8b6117662e7c0fe855900762ed40ea8b7881072bdc2aa8b00809701442a186a30d3e1a7429f83b313e6164c10d806707da264c04186570caa0af427180b70096293c3af87890e3607640ed86930b46167c549469395c6079c5e640b7869e05bc351869f0b260ecc1aa834914a20854351869f0b261a4c1d98051016e1b344c78ba3141e1674570807d1369263e35185a30b3e2f644e4858713291b36351869f0b2614fc1f689d0816f1a8c0ec871b0f121d7c1dd80b70b3a168c506469395c60f545e640b78d3a1f8434991ab1421020e4c9834f00ce05bc351869f0b2614fc1d983ed06920b5c28089bb14d2286c041897f015a02dc4c740838d461a7c2c9853f07660fb402586cd010529a602586a3153a29a4548859d13e926ee1d98501069e05bc351869d149a294416784f314e229d44dd8a7b142a167403e8ae29327019c351869f0b26150c34e85bd03fa02b405b898f0ab2195c32a8ad716462da415e84e307aa4484876498f87660d3c0b789b70a7e0fb434f834905ae14044c98a79143a263c31e864314d9263e351869f153a270c54f8ac3131d28765098643143929e61d985010a7e0fb45738b3917a6439c0f38a1302a6277a4c9c3b30a020d3c0b7853f07da1a8c34f8a4d1326294416784f31317) (ReplayFast.packedGroup 6 0x2d1a29ec5df0bba14f45cd453f96ba0d4c1a4829315362dca29ec67917310226044855f15b50226351869f0b2616442a581fb06b214fc29e808907d514f62ee85e10bbe28f434f86a30b2207ec1f2872f177e14f45e0472f8d3e1a8c2c883e50bba177c51e859303ba07ec2aa8a7f0aaa2df42aa80ff17962f34572853d8cf2261a1aac7a90fcd07ee5c48bd10a7a14fc1d48bc5082e28f44c5872f07ea07ec5c7856306a91cbe5d58b9f07222e2a0fdc53d0a7e0ea45e28bd1082e28f44c5872f03f62d2429e853f07522f145e88417147a262c1048afb15ee0e445804afb8a7a14fc1d48bc517a2105c51e898b0e5e082457d8b49a216468251ecbc523190d561aa8353069e0d245a6915b07222d2251dc06907ca0f1a510c76b0fcd262e351869d1316288451d859d14792e8602b81d697132e245d04bd1869e1a8c34f859306aa16441f281f0979b015c16587ba971315545c44bc9805e2e4a5e2c04b0d461a742dc4bb58b6a1a425d9c2af0c6d2ec626d84d522f12eb617b816e974f0cb40c34ba3809a0adc0a34af795ee15025c9c65906f529a607d8a68970f0c9c51f4b79846e03aa5b8c00921c129a61648a68965303fc5944b6d85ca19945b4ca670e752d865db81d896b70c8c1694b3d8b7e10ec2ed4b39850e03dc1284b358512346a599c18501892cc62b38386965f0a140d54b29850a0932591c46b1bd12c761ea83d119a52c56126872903ad2c4e26d8142961b00dc0d74b0b8726307a584c491149528b6079802d14592c168b4867e95fb1d6c1dc4af18b7609140614a6d94da1d822c2c2c9140915f600d8c208af701942be857b0b0a169c0eb86b50f412bae88986aa95cf2b9c00d80171ba12b9e612802518012b8e2f3845f09461502570c65d0caa0be433a4add855e18d256bc1d915a71ca4127429991b60a5614c834505292b3607d82c90db92b0e0128dce9583138c1e68a4e942f07f450b44f58a3e13d255bc4e3090e2a72557c3a30ea61e32554c0231bc52a8632d867506861a4254fcfaf040a35fa54ec5e708c5035606a8090952b079c65e46a787ea1a9c86d4a938876175a548c3bb151b452c2294a878cee183a508c4ef14212a16363871a94f31dc4228457d80ca15f253ac5511e9129ce11b821494e30a2401b81b08afb0edc5b287610afa29b635a81d694d708240eb4a69850a2812532c6f90681297e1f981730189296e35c87e494a3081401981b0949b43840eb4a4b80760df2524c76b0f19291e2698634948b009c00c8c3a948709741264a4183e6227251fc2ad052518363068577035d28e610281d6946f0e7460e4a35806a0fdc87e83b694671b643554a3180521ac2517c6b10e560932516c017001928a62ad8ff2944b177c32e865b0d0e19b41ab47b98f72299c3324a2380720df250ac55114292876606801b1c6d286e07f8f2e942f19dc2df4a158aba156c7a44a13890e0fcc1c54a118776452c3ea4a0f89de1f548a58a4e93f303fc03289f8937f26fc1be45b38b661a924fcc4ef05920eec128872d0ec107562df84e303a91f5627790d68f8f171c3d4878c8f7b012407447ab86ba43da27ac18909e91e761178ab68f2f062c8c241eb845607aa3cac69713f11e460c58a2884eb1a5c13a445d86ba11723c7c18b14451e2634d8b1c873f10ac1cf47878a1a1e1a3aac69715e11d1634c8ac08c5f1a64317462d8d3218b20b2c18b02c9058e0c5816282cf062c0b3467d8d2a19f233fc6950cfd19ee34a867a81970634065462b8d3218aa331c6970cc503460c680d0819b063406645c58d3617122e5c69b0b95199634b86648cd31a5c33446618d2e1982333c6970ccd171e34d85c68e471d1439146ef8e8a1bba39bc7950ea91be63ca86f8801b1cdc006472d8e6e1cb2372c7370dc91b6e39b86da8dc71e24371476b8f561daa3b1c7ab0ec51c863d587208f031ef43c047798f7a1de23a8c7bd0ea11e163ea87848e6b1f5439a46e18f3a1b82360c7c70d8114e63cb85388f1b1e4429c478b8f1e14e23a0c78d0a711cfe3c5853886831d041a046b38e7e0d02006c6b300191a96352800c82f306240bc417b831205ea0bbc18902ed033e0c680ce82fb06240be443188622e1a506c6a122c11f4e0c687d294171a6c8d3473180961cc21d5c4d707550f1e1ad83c68bb31a8c2ec45d78d46175a2eac6a30ba9174e35185d288bf0d7422f445b86ba116a504c69b21a10e261ac8388870b0d641c2438786b20e1a230c35d08c1118e1ae8462878b0d6c1e243cb86b60f2a1e4c35b079119d634f86748c731a8431c46918d3a1a4231bc6a10c6d18d635086348c671a84319468f8d3a1a3a346c69d0d191a2e34e868a8ce71a7c33946718d3e19c23c9c3010f251cf61a0873d0e171ef438547bb84a21ca40ec4743868214e43dd87428e731ce41a04a0786821d143a14a0584a2076c394d14d0e5127d62b38415071527ce271845293db034c05f49e78776452c22a49e58aaa155c2a88f4a843b03fc52d4217842e0d1c10e49db80b62f124ecc0ff08a1274e2f3854e93a300d487f475f8c9245243af46ab8d5600324e4c4570bf526fe8748724937713c422949b989e211524dbd14103611b1e3c486c6936b13c486b46a98d5200323c1c76b0f561e0a4d9cbc90aaa2e623e5c79d0f9526c61a9834905250b5e1a4834f05ad))) (q (q (ReplayFast.packedGroup 6 0x26e607e89b88e770b7c39d4a3580be28d23c8c2f10f21472e11891d2a36708948e54a8b80ca2a2a88cc0f3223127de17789f68f1f1a5c3c750fd886a46ca0e6c51721f9072e0e683510395442e035910aa273178c89c4b378bc62cda8f0c03b03591d5628b8754a3bf0cc434651dd8662060254dc4dd1535476e15d8a6c9577134c55d4a7b857629ea5d1c4df1745476615b8142a3af10f407351d5868e0d4414851d3886a03344b191b2a3a313342b8862ca39f08cc10951cd85be0a7435951cb8b4217228e4c235238f0c9c10951c586a20d3413651c385c208a450346698a2e19a252ac231086a29528e0c5dd227617628c9c06309de464a8dfc2c9050a23428dec565139d46ee2f284af08c546e620983caa36f181c05d51b38462171a3e3c231086a1f1a8d8c06907ca0f228d6c0f70d611bae37580d0a3570fe410482d6a34f17a431c49978a56265a8d2c7b90c5d46863c58781093d467e35d86b2a33b1a0c3108b95227125fe1038a688ebf018c16684f312fe19e43af4ddda33a37742368f4ea33b11ac2378dd08763460c1d84a3980ba28e24cfc18b031a06244b28049133d466e159810f158f136c0a34abfa3362b1c0dd8abea33706e40df8b62a33308242d34b57970609745ab519780b603ec006519381fe46528c6d19117122cc28c3c0610019461601d800c9423018c5085183871210e41c5517f8282135426d845aa2f70bec1365171800a00040ba8122a2bf0c0c11981f08e5f1cbc0ed49b9937213c48af5161879210dc1e5515b8bbe19ac32d45bd80ae16f28a6c43b0bb1452e3b083baa2931c9c3b7824f08a6094c2328112a25707d44465121886e179c54e8b4708c144662368452a22b1a0c8c943c18016001c1e0510d89260a0c894510b88220302883c16302f21bc437350ff8a560c740bd50fd85e219925e6caeb04a107e621e8bcc83eb07d41a681f8a1f300d41fb8692a1ef08c421a85c8a1eb0cb42d78690a1e7134425b50e7813a0c640be50e5885e14343c549bb81fa26ea870c4d7099e0e22868c32b0c3a1a42867c06b08220f1a6b7cbb90bb23076224804e97b3104c1e34bd7892611425eac44701d10ec61d88388979f2f3c5ea83f907f63ffa5ead01307ee401a5e9c331030d2f462f68e64979f35dc6b683f51add2f3611b80b501cd2ed61978bb497970cac3464bc5870e2e241c54bc3855a0a42548c4ed15212f062b385ba977f1b943b04bb9888a17625d5d00307263fca5cfc4ed08a92e6e21b841a9733011c0a34b978c4218945cac4d30c712e3e2488a10971713e454e4b8989a229625c0c3f9077518465d986110a9d04b6194812d03012df611d82f505b52dce279864894ef15a453b4b5d8eea11425a9c05d00192d4621d85b1047217625a6c5970b2611042ec4b49888a174a36dc12506fe1b6c3a74b47899e0d5a59bc5650d06187a580c5551bb12bee27c83c895ef0c8c0c24ae5850603dc571c6af035d2b76180816c95b716dc05a85b89577186456e4a858b022a1255ac4d30c6d2ace267845709752a9625985e508bd2a6e15c863883831c44503827f03811cee185829d0e7527de28b807d0b0e05944fb866695130a942f6862a950b08ac2e34a83825a0ca40c24a81865618743464a7f8606163c3394a7d89c20aec0a34a7b89c2050a53bc4b5071529b62708638944b178c89d404b8096289252ec04b15c529660258b50947b012c5524541809645ea1abc04b0a810b6e025835685b30b2c1678dc684e70b641a182da84e309cc1a58270944f00d41bd4a0b89c60fcc1e549b390fe21ec2c08864936314ac18e917e932f0c7433f49938fbe19fa4c7c45709f9262e2a5912a930f05943e986eb8d761baa4c1c5c912b71ea43df47e1850600dc53147d7859e076a041c2e50e85012e02580831786156c5c747c581ee0a0c12647ab8962118a04cc16d01311ade27982cf0d6d1b4636883a0815301740544731a1d20dea397ca8501551ba61fb80351702466a351c7b70fbe19f2350c18b05da01f4374469f82f21afc29c40838096020a34ec065179e14f21f6c1bb03590ede0e4804e8097012c3eb40b780ca2f52044c0ff14b1012e1db804b016e019404481fd0d461a7c34e85530b2616440ee83cd03ae1c6c8828a4f09c613bc32a85df166d0b5e03282d6816f02dc1f6404b816e0fb41db804b177202240fe86a30d3e1a742ef8abb0b2219540ee83cd09c6293c0328a6c8097179c02585530f89012e1ae804b12b6289c2a743b797a215545c542d794da0eda05bc63b17a2140416b872f016e263c2b58730816f1a8c350869f016e18f453e856b15011cbe31d82d717a2140439787e08e631a8434f8ab30c7e29da397c56b0d421a7455a80b715051b360ba80aa8ab3104451d453f8d9a076a27dc1bb161902265e8808887d3115c23e4353841600cc0d6434f90f622042cf8866869322dc2ce88b0811302242ac8982811302245cd8555179502265e28089172a2f145a94275854a09d216aca670e8107ee50589630fa502260fd8089136507ee31d834f06920b540fd8bc500961a743018679136229741f483530f56265c47f43538c760d3c1a482d50d3a13ec4cb899314f502261a9808903f62a241a48731052114f603283b6811314f4044872e8a7b022451e89870bba14f429f8b98930f02245cb472f8ac2) (ReplayFast.packedGroup 6 0x1554791828321c644dc7be91291ece01a48c653358aaa331a999c01b004e4cc62aa8c2ca2af0d6c8ab532fa642009c981532d840a2812995c2c90fc308143f0532985ea0b4a993c66b0ca94c8699092d6877f0efc5e24fdf8aaa3f7a992c5551ac14c8e2aa8fbea64303fc972425382be094a8c8c40f23214c7e1648bbca63b13bc857531b80c6161293ac03724e9094e1298112a633006c61b4b7f86b62dfa98bc41107154c563358596a6270a1452853118722409a987c555201d4c362b192a2a61700cc68f52cf8cd6164a5aec56326052a1e2ef92ce94f31ec4543436596ba00e4249836514f14c2610381ad0aea169a983c5631d594c1626786228247062409146458d2a1a5c3224b8d89da0fd490a46598cb22d761b88369171919660308b5d06cb0d9432c53038aaa3d6232fc46522261f2c127865f0c8d4c060108cc0a0f313c483c52ff8e0e0d4a97ec66b0b214bee2af85631e794be62af8ed8a5ef13bc88152f5841214fa5a6c66b0cae2d341a386908a7f19e429f52f38aaa389a978c5550ac63cda977c5551da54bb62aa8f36a5d7156c2aa9020a5d32bac36e52e786621a42972c06105922f32971c01b18694b8612081c893b31db44ec52df8ac64b762aa8f80a5b708243eb52d98aaa3e0a96bc56325ab155479152d38066016c892c6af224945768ae8984a5a315547ec52cf8cd61802966c28522492d4e0198b52a59715547e252c987a6335a850c55521413b0e2aa8ec2a143156c850512989de0b244fc8a1322514b1e2af8f7f8aaa3dfa962c5551a994b0e2aa8f66a58315542af90a4a57f018c02d8d92a57b05d40ae52bb8ac63d9295cc56323db15547b84a8d89de2a348f652b78ab63dea5e6c03705062f3295ac20903b54ace2b192b18aaa3ab2545c3d303c62a2a92dc0370506496a957c06505962f3277bc5551ded4ab62d18648a4b70b2c92d52ab8aaa3c2a954c4ed059602da953c77f0941022612d846d01114a9610386b69f2b157c7ca4f158abe3c52951c5551c7d4a8601982cb00ba49da781c5551e054a7e03283baa53b157c749529b80ca3bda7e6c4ef1f994a662ad8f02a42f08f490b4aab955618aa3ebc0610fad4a5e1678bbca52b0a1c94046d980b600c40ba86d90d5548de02e9236a4cb016c018817524ca1aaa36cc6d902494a4e38b81dd0ef14a4689a928f82fa4a3635f87ea9f27177c7c9528b89e60ee2944c47f0bfd4a1e1658ec8a4af188c92b861ea50b0c943485283856a2ad2940ce2f05063b1a32fc65f04a61802871c03705920a0c871497b806e0a0c4bd527f80c2436401b8bb6a4fb097c7af527b896a27d2936c1bb006649b291bc033246d49e619785b50d1d49de5db8bbca32f00cc8cb5275850628ba564cac907412efe0328bbea4e705d4164872ea4e30f9c1ab526f83ca075a936c6af06a549ae2058356977f293c5df815ca48b49141285269868e07ca933c4ef0eea1d843ea848707160fcc88152378d6248da932c6e102b9498e16490d8a4c3482c1e4525f89520e9c1c44bc5a19e10445e2525d8506449292dc20714c549660f28778a4af0cac3475255837a06b28f6c06323d948b627e865ca297018c1fb922d2295494e157863893a30fdc4e84a5f83fa297a915c1e50e530b243bc8729222d288e16581da8ef3018491544738ef211ca32cc0390cb2288a928d24b197d2f5e0108bd6a49f079c0ec40b987e602e2926c6830cb9492e00f801d1ba140ae131902a97af009464b4b8d94462e345eb524984b6327a029c0530d61491e3e2911b09f549160ae86e30e55451e01a914706f5490e24d82870db5490679780231bd948fe1fd820b13b548f601c8e329587009c561523b804e00946e6523980720fec10481750e5d116e23b845aa46f1c6c51c5235a27a02aa919c03b0d6148c601a805b0d6148be77582c91ff913ee14184fa93730b344dc522d806a016c006522b85920762505c74f0eea282a8a2c493228a288a914c3911859489e248837ca44b3cdc0de8f18a44711b46005221805e0e4c1bd4a2b850e28aa5bbc03916ed1dc627780630ee147668ec804ea43f00640118c069837018460d4b7789262ddc5eb4afd865a06123a3cafd0e8d288e2498a22a43b05b4048521b847e091404a521989fe0f2a90bc2fb03e512162678484a42b124c01c8b7aa35b00e48d6521385e609ba908c3e701c20252907c2f905a5483618f82daa4170f8c1ab52098592093a903d16106ad481619585bea40714ec24252018d0619528ffc32d0b7d47f628986bca3f734d469d83f51a65345668d82c91a2947e6242845ea3ef0fd46cb51f5846e03a28f9c32f0d1d07be0f781ed05b547c6078824ea3df1a0c31051ed89de0ee25ebc0f917ad463620790d7a31a0f1a505d0d714160dfa8f5c2cf21b11f1612e87c4a3d30e4452551e7894e117a890c37f1416115257dc4f915f644841e5511189de018c88851e580c20b245759116a3c7094432482770cee1892044c2cd09e202228e9c4f923622b825aec0f90072124c8c38b5c8ee31dc422941c1853e07028a4c0ff229129560c68a548f8f06343e350f980be43e2397c05d0e5d2b9601b8ae48db700e436d49b1831226c2350c5150d4129a60308a688f3b1a643ce41eb885a07aa8e6c30b2399470e0c691c292ff01844bf50e5831a43925c7c063171d)) (q (ReplayFast.packedGroup 6 0x62c0c4899d031a2594023899901be267c04d85370a6a0cfc19e83370a6200f438587bf0c5a269c30887570e22070c1039135080226a430a82968c230e8430883770c32268a385c70d0ea6070c1d08611040e0ddc89a89a30c3a26a230dc189031601fc01e80df133e06344b28047133214dc29a833d0d721d4438589a10c3618444d486030c2a269c2bb862c8e17062c0c48813102a06344b280af815e004a2d5c813102a15dc2d5461b8ea21ae403f818b031226740c68965008e266406f899f01360ab429b8535067a0cdc298803d0b46184430191350fce1dac2008377134620f430c862d134d184614b83a10aee2ecc4d3429786ee268c09582948433062c0c4899d0a6e14d419f833d0aea08640e181c5040e17243d687370ac60e8a10cc57510261c3c38587370f4e0e848d98a0906ea26842cd859f13520cac34784170d22186c8ab40df80fe14dc19f818b031a062401e80df107225944cf804726ae26644d28575043226848eb81f9047a26744cd82970e161e9c50485cb0412079c5654297867e0cf40e181c5040a078c56542198aea06340c4818b12ca14dc29a861113520cac14b91b3141226742cd823704310a5e19582ad0f5a1cdc1d08377134604ac30e82968c2315d429b8535067e0cf42ce85c90f5a1ebc39b871123520e8a1aac537067e0cdc298859d0b9204b61aa867e81bf20e4096807f031606340c48965102a267c409804701c2037c4cc87f10aea15dc4d285ab934e17642d584e10c211fc60c5807f031206344b280df16c6471c4ce820515fd04b63f8818b031201fc0c6812d1072268c26a80e106ad20f62bb89a70c322ad2096c965025a259a3f8c4870fe201fc0c581891072267c4d0837715f201fc0c4818b107a204c40a827700262cac5ba806926362e7241ec20516bd20e6194812703011fc6156807f070a0e2c1c685692696267a1b6c1c30e221f0a0f5c44107d5021e0438b4f03c62b7a03fc07f03370ca40abc2ad0247049c14840a7847a07c203fc12300fe029c0698b66814f0ab4053816a824701fc033816b00fe0ab403380a782620a441a1816e810f07940f38ad4810b0c040f8407f831209dc0428087008e01240ab8131021604340f5805100fe029c4ee89e10336277c1af8ad915ea2c5c5938b43003e048a0cdc44326f20d3407340a78312029c0f18ad115962b3c0cd89d70322048a0cdc19b0245029e0c5818d03122c7c57680a7161d07ae0428087008e055c085810d026201240c4827703d60db442b8839109e21140c78b1f15da2c3c5a1806106ce048a1b6c189010a021c0ab81eb008e042c09882ad0026210c41b91d5031e150458f8b3f05921b5a0abc087010a05ac03f80df02ae0ab42a0818906da074436bc8491096004a1b6c18903d720ec41e801282af05b4043816b01be01fc0c483430426210441f8012810f021c0b58087031a0624042896d04ee04c40858157239225bc0e88bad12e5055e0c4818d12e225b40c5896b031e2c7c5768b0f00c2029e018812301ea45c436b913d0dbe055c0534087831a06243f887ef03d625d4043801283d706340c481eb146625ca0f5c085079a0254028806f031a06244b682ad04ee07444b791c912d64df4098810b021a05a44b8897726aa063c4bc8b1f15da2c3c0f5836d02454df60c4818d12da07444b791c912d605b417e937d12e10216180938102de02145b3c18d03121fc43f7801296072d9c1028b02a7030c04045816ea6ff08dc109537d831e2c7c1648b3ea6f70bdc1695379811a05ba8d1d1a30c5d048e07a8031024505662778158a6ef0d7c7f4535788924d5a5d9c4e117654dd617e935a80a700cc0294a3385ee4542091ca3302454dce0348012a6cf0ab49b34b6f855a2dba9b8c31902f54836154920c95a70b245698778a6df03f4358536d840e06b29b5c2c90e361cac3bc87b1833a093a306c7b121ba43a401d8491050a18345845369959a0184575536789aa2dba9b2c10f02854af602d80f525794d8e69b8d9309e636927f4cfe922c7458c27784f12099458e82b84f320813fa67758edf09da3b727eacfcd1d6e3aac2768ea89f9b458c27984f11ec93afe7f48ec509e63f1a369c6d31faa3b042798fc28da71b4c27884ed1d7d1b4e7e68ec88213261436981089bcb0ef42804b238eb2086e0fb821a88df2c8c7d78fb708de378a591d363164637929b1c47108da3f429b0c185017d4d7616f935ca6bf11242ec535d85461ce29adc10b02d94d6605981828e471c8c3f55357848a039a9aac32704720b6a9a9c4ab028d4d46267920697930e645e4534f8bf60bfc136534d8b0224721dcc05907a60ee29a5c32905254d268b09188a68f17f42fd862305fa0aa4088826ca68b13849a1c2bb0c6d4d0645e88c106ee231299fc1e911153f3e10282091f9d4cf645888830b0222d299dc06919554c1e2aa930686cb03e41b253398ad23e02890c74f0eea44828f2c0fb23c94c6e07d931a951b03f454649d180be2742930c06924c11ca607d87288f8f1a6c3e34a558d3629524d8c69513614cde1ad89d2a45703ec91551d38bce474a3c8c6970f21497e2b4925ea497008492551b3884e46ca1dfc35b00d60efa2d2c69b0d2a1692997c2b304dd4c1e32c9306a253081402e897a8cb344a407f8658a6430d648785129a65e4c840138021266a) (q (ReplayFast.packedGroup 6 0x9748114fe59fca09747d253e1845e089c44b53df915224ac2cf8930a77b003c1e58929277a2f3a9eec8d7034a22a29edc2df05d623f287dc5af04292a8e551817c9e7b43ec79e4d679a8215846b353d99fb206fc79353d7814210029eac8e303f61fea9e9ce59092239729e8ce671c8a097474e53cf90e221ec3f9800f012a21942ca80770b062f92622c287050631129e6c12127854f2e9e58c12a7874f0c55e93cb981a06ec60753c3a44a4f0c71993c9837e394a9e1c1b927854f1e22b8600a78b24142238802a78706f41428f80a44b48940dc81bf1f4137666e681bd1bb14f061e6800f03ba063c03b8587012a165c66453bf91ae230412488eea77b237c463824911e948a62ab8c4e987b06ec61d83911879300e0dd8c02984f309c9148c24987330e461153bb878e13f29dbd3b7175630e29dcc44906ad2eae5d58399073a3fb29dbcc231e620e6479b4c3998724ed60dd8c4ea767052470f53b190ce063c44153af88860d5a6e1c283050a370a9d6c55718cd4eae447837711254ea6411882b06ee209a9d3c7630fb139467268e55092239429d2c44706ad4e8e7d885571e354e7e443808b103d0b0e161852b273d4e261559388a743090c70a539f85920b2c946c179251a19f29cec69b045e1ce29cdc5250a5625229ccc4c109b6138446c88e5272f17bc152862aa72b042c1365393825e4e4618f8a3ea71f0fb481353838a964e0a9c6c54b08f2117a19ed1c5067a08529c5c2ad27130cac1495387846a084a9c2c64b0b214e0e26b84d108bd4e062a3835714b217342c8864b0b6d4df6598936588120d5a902c00f0a8e04bc5c382ad018a0a4c9028db4970f2e1c097534f8ac23a7296ace450aae3a523f8c1b900321fc293ac1e3003e2edc5d046cb885e144c066866714ce1b2a932c205040e472a926c54d001e024c90bc10d22f148060e5800f008e0adc09c81c906ae08ec21b8094a3af003c1f183c7087a024a838d071110946e62a5827105664d3a8d4c00f11ea052c36b51a3875a45c48d48c25184e0e448d151a9a2e206f478d839d2347243c2b9890ca2e321ec43e857110dd45064968377121d44f647f85a3114543ee2af8f2ea1d7097c79c50d59bb6079c64b50ab874242aa6eecddd1e8e3dd42388dd6a1573d041648eb6a057003c0fa82f52055420e1028d76a0f315e40f483d5225540b6279902ca0e322440828818a05b0b3c47a502b812608f40f950258e361b8c0ad5011801e025c6788d0b08e2327215cc2b903913da617a81f09c2b0adc0e44df39be6096c13190249be7385412e8df29e1f13343a2c2a50e8a17b48d14eef869a0d2c0e4458b8606162c11f81f29ddb10b42e54e179c2e096c8154e179bea097470b4dc1869a0b4a674c423076a0ffa656c2330429314e17a82d3068e07c2619c25d1175302e43f858110f5301607f824e97b34b5478d4bb3976640b41678ed497670b2c1648f0e975b3fd41e99010973b0ddc1cf4b7596ea33a41648cb896eb0b3c1658cac96cf079465f83d119852d8e5878caa96572cac5afc2c919c52cee56f8ad48f1f161c3c74b2391da2cec5918adf1a152d3e0a48b4386822cfe3768162967723f42c388ec96572c3c7574b27813a206a591c8fd11f617ac4784b1f90520d7c4124b178ac63f52587c1e303ca32ca57fc07300ea223257cd27103e12bd657a81f488e7146422784c308e61e2a57ac591047e07c2579c56322c52bb60078093242e025a56fc1e315b33d2c1e98f6895ab33c4568c56319912b3e419858710492b2e6e08de9050637da55ecc3f18f60a14627407f80fe2afc59d81bd157928ce15385730c59278611880ce93bf0044007914293bb00cc53881752281275e1c5854308bd25be09784db12dd26a601b81b1134f435409249a587f22c8c1dd49a3a15609747b449a1860a05b24cfc99f184630cc12f8c00933f267c62982631809267e12e825b1815267663c8c2d04ba313a4cdc5e324992666280846292f33c041658ed092ef2bcc8f049758872111488a49039202240c2a74973968e0e124b8c06b237125be156814692db081c42549678e562ce24b2c00d0ec20eec052884a90af0b2c425484f80d62f62425c6b121d52116164923890830814441483d83c6075a40ac2c903a51c26869803b0e111fc601d86af23c11e9e1fc92f68f0b078c04047698bb2165239bc0ef004a0032387c70f17791c461028a688e1f437c528470d81ea4992385c5e324011b4607b927485af081c1fa82d68c37000c0008a4c8b570adc50145378c6e2ad429ac4d908bd14c626a84db08bd13de26d93648803357c6b283f51ab90e8616782cb1d450cf61a2834304d90cde34790fb0d190a5e159810b0285086632691de8387043450140df899a010c2bb86d1019d02be0578eed20f241c2057c0af210613cc77740af89de13b477a40ad876a141c3a0878509ed01fe0cd80df00fe062c0c6818912ca205440980af015a004a06cc377074102be0c5807f031206344b280471332037c06d80d91026267c40a809b0a6e14d419f833d0a6200f44ce8219134a186c3b485ab066e180c0e18297015d070e409881501360e843ab87110386081c20080ae8b570ab441e85ab0bb2268c4d0859b0c230ddc20043378312062c03f80df031a25944098815066e02be05789a0866f186c3b487e500fe) (ReplayFast.packedGroup 6 0x195c343868529a3176429d8636a99f13f432d54cd8186061aa65c0430dd5532627e9326a98f134c25c43a989ba0ea2a62d48b187a30faa61c4950512236a616c5631859397e72b85551cbd53062b18e68a97f42d42aa9054a97b3d5ca5dc55720f552e671e85571d152c2e3058b0b0d0152de98a866b0b2611041ab866b0bbe13842fd4e2b981231740dd8c3a99fb38c43418e2a93bb082c4ee4cfb89f20f1266fcc8303ce353a658ccb119fa337c67d922b198152d6500825f04ba325a8c6c06b2319086e95a820904361c52a59c5e508c54576278915d137513de15984f6a47700bc1c983f51725394e72985551c952aa691d8aa91e3543be0058009040e43bc9b6511d80ce034c9b050df8076437a51cc205147200cc88e54b1846a0c9c10a54afa95e03ec07b8e2aa95f398c07a8ed6a1bf4db486f8ba0a95b0a140d74afd81822bf4061513b86ba179489d54ab89222dea518c0191461379e0dc81bf1bcd3dd67ba825f1e6952a60df8df2a94f390c71a825f1b7152963f287810941528e08a81848d03182c34054a188661d026c8c377013e36421fec377084a0ff254cc4ff0789273621989c58a4646024e0c9cd1382143c28889c4938327344e085171531273628685130a2a27324c6c42b085e2632a4fc18d0d7952762f9847c88df11bc4cf51818d2a4602a4dc2ff28f952660c48776a92f233c4608843113e506618c9418a92b063ca45549389c20d5aa48c2430391523e41d90e70fe9523630592d48f0f109434a85270f0d522e6048c27073a0e4c7ac4c09984a3d240de8f1a980730246018c0097bf0d340b74bdd97ba2f8c0dd8bde8eef10ac2868776960b1a545825489a06e155c7a1548784860ae23a1c04f028d098621584c90a1a1ddc13087428f0f1434264878d0ec61e1a93fc0f524fd52166a281b917e549267bf93d918853dfe0dc81bb18ed38467bf8f4e9bef37c46fb846b1bd933966eb8e1104ba37c2340c3170d012c2e585849e940333349248ce493fb33fc0f28cc293271a54188899326b927ee4fd85070a1a28024fdc9fd0a0a27eaa41d2ed1e5d52060c78264a8ff1a54291860b230151f615a85f504dd51ee18e867ca8f340f401d8fb8a8ef4f8c1e354758a7612e2a39c44106ad4c9e2ef9326971b03e45c6547180d62bea375c2290dd52eee02a8bbaa8df01a456e843d078d2b760498add01294f1e2f0864f278d51b68e2920ca8d7150c2ff54698872111c0605467880e0f1a0acc18b03120562a32c5470712460ca31c4df06ad47d621e91f488a312442285461a22a16fc11c91c68b0b001400182830b09313e16480b686e30dbc1b88a8c98270e4451b8c4f0cb2304aa2fc00500062b5e1658ad6a8bb0ebc074945b8886165206ac06701a926a614489a8980f009400d855518112f6e60380250042006c5ed4c07a8b6301c00a8c98a8b7007400b8be09703017c5c05459846607cc51d81f0a8af05cc243812e93c701ac4f154558ad212bca29c45f28a3460c8708356a89f096c80e846d1ff1513616f82490e76512e39a82d088df11bc0dc8ddca89314ec1f547978a2201cc1768796a88f052c0b154458452145c3754b7d86422df25eac04917a94836179920ca887192c8b65441886e0d5aa1fc4dd0c6950f60348afaa60b13649824fdb8aaa3f6aa1dc343069a084aa1cc56528394ad602e92b4a86f0fdc513537386b64dca8f3c5e508be12941ab447988f2479aa1ac3fb132b265451351f5816a47d25d0c207174150ce1548293068609baa14d429035950c612080e496171e043f24a37946e0e445854a37946e3bc2a17c5bb282e2e12a16c34d06a209baa15c0d7012539de73b8e87096241da73bc4af096639da9a8d35108c150a60508044a84f036c0605425a3064622a11c4f908c12f5611b8bd4a8430cc40c24eaf8a463aba9fcc52327f1507e37881788dd72ab403986eaa83b1a0c2dc4b6d8d2e0c3c5b6441b8292058a1e1c16f012a0f0c033841a85170a7c0d2828aa83710cc4e54611884a18421b6c57306da28caa0cc52b014a168c9484723a26a1c8c106516f856e071a551d1b3014a0c645514dc3862a14a40be4dbb9b8645bc6dd5417865e1a32759c25b04be3aca8afc59122be1652a0ac5571de1504e87b896313c1443e29e8065221d50462f0847b08bd19a61788668a81f1a542cf842d230150360c5851705aa1d52a05c24317711dde264835f0eed4de61829378959315c456491d0a81308c42b8912ca80f04a40c25405859640faa01c5f30c715006187817a8baf16242eb4eaf8c0a19f2587c5f30c692a5e5878cab03ce3aba4e5c09d0446033a4e1ca971396270428289c29397141c28689ca952f144428a850b152d4e5e2659396a7ff0624214809f27f54ff6227851923414fee29486faa1cb052429286a08ea30aec2708144873f43943a8839e8c67138431953f98c1619f29fbc42d0b8d18462908610a7eb184c52349e1886a27829f9d3f11eb6079c66053f183ca078c67d53ef89aa0d5a2ccc3cd0b0e0d7c2cc8cf09d9f03fc07e8ecea7db0fd410380b6949b019452653eb81fa46529f4c0fb01de373a9f3c01b00422f72515ca2b16714f963248a1703b5462e2b3918aa55b13b407f82cb1522114c3b787170f924ab40ed53e389ba10e41ab516f850e45ba622cc4518713f967f281bb2186))))) (q (q (q (ReplayFast.packedGroup 6 0x227c44187f7278222d22e9c54b0cae151c312831f05a60d348b682bb052213841ab81150c06003ca0881c914fa174c10a85f5009e02fc9f1898d0cc220fc3fb809f11511986330809d0142214a4c6cdb119220f6c6c246618fde2044a0c93c48beb031c21e8447278a213448994191149174e4ba8c1d0be90ec62a3916d0a96195c312831f2652165c270800f07620b4c1a685f50bb610ec22480c128c10ec631d854722da152c32b8625063e0aec1489329085610cc270866105a6165c2a5800f0a8e0bcc17b8601012e11fc09883b1075a222c488882300fa161c68444338576152c2a3890310a2223449082ef0ba617a454d9213086519862a391db22d910be0078a93277510ae217854722da0aec270842b0c7118c626484c5126517d62a3941d222a084c2a0c40d06ad10ae2a3854b0cae189418f93290c0617a42a3838d0712152c32b863b262a15042e9842b098a251c449858720720e5482c45d3924624844cb87e314ce07349bd8824885710ac286851308d224ec086917c8a8320ec430885910c621442c384c50a462e44330442f8a8e45b42a586250576195c18f84e10c7217a41c683890c06003c31d842f05b607242a0920d05ba0bd498a8097086611a42e9842b1076204c43093f300fa161c1c88d04885710ac0c4939b136222744b085870cc1174e2a3838d07120e3c26293f3112511a62898515106510ce428892310e222fc446818927360c741518227160910be2a3854b0c4a195c18f8dc087b30f6c5b38bdd0747010c3fa41cf8c060f3c34183a3166e18c415d81cf0a8e0e2415a863b0cda51f42fa8469283a08d4027842f0c9e174c57c83d9122e214440089231236132421985051361174e438887512d627ec43b888108562632217c54708d2507411a821f0d06180c31d85d3085e2be4215887512d621dc440850d131b13244e245f58d06151c16d8327167a50722e9c6830c06151c31d821f08d250741ec8235085d11a62e78356885f214448c892311da21c445f81890a4a264a1e7c603039e151c1c485df08be0ad42f4863b085e0f3c34286150bfe17ec15494430cda1934148826d0262040409a939506ae270c2108469120e1ffc484890f1216063434c847288d328dc58f83fda35205340a4885a879f151c1c483a30bea11a44998855122e263449e84c50a4a51ec1ec89b10fce174c21d83cf0ed60ff4492446986be13242348851123220044918189139917d6858839120f90f66215835f1266201442a8937127a13140c6852528f627143f383d90f5243f2217ca1520c50e8e48089070ffe213448489130a1a06342178525098646020e7c5470712177c22f82b5025e073c89c86250c461a1431883570bea0e8c469884d121204843bece910aae39022fac2bb025e524402787508747108415d800f056a1d4c1d181f501260c0416d823b009e31846348c1318e50e8e15d800f012a0e8c2fa804f0ef72f7c0e44753807a1d421d1c3a3020229ea2fac1cb184e49249e743a385761d441d1804f043e07221d1c00f012a0aec31d8a7b0ea2044c02785f504d607244e0823505a60e8c3fa8805101e20043f6807d0b310e8e1d18753103226b440d882f1066204c2c08077013a1b2a3a9c6eb15fe222441d814919690e8e490888d288a20920e7c5e915da072c01e82b7268a52440e485ff2372087c11d8101021647040e78917111a200441284330a221baa0e7c42b039e224440288290a2a1baa0e7c42b06be143426484750efa1dec0e78753074653240688aff00ee2062a64c80b0ae220329e6c69b0d3225528e0c9011116241c3ff884d1046242448685110a4a130c2c187c695db04bc2a38389009e4d142ff91b905660404085814515da13040fa879723824a0c469884d279a2422941caf9163e1454215835f1122532c40251c1825e214448c93cd11a92be6a458af9037e06e47d84af98c2e31723cbc86f10e221d441b87f310ee21f440b88650856149434c8796856b177c33585fb15f20ad4543c43b2925176633f89970a46216215aca87296e2be411f85df0cd617ec15a94c905f60b6ca698325264e176422494e30a8e470494154e395f22a1ca5b823f0bbe19ac2fd82b505f60b6ca6985d9064a53842df935e8bb3177c3358a87296e0bec2fd82b515f208fc16d94e10bb11e1e2a781f110e221cc43a886f110201bc3c354d38cd6177ca6954e1865e0c8432b45d9a96e2a1c17d85df0cd617ec15a8af9047e0b6c2ec86870b7e15949939283a50653822ecc5df0cd617ec54382b5296e0bec57c858d0bb2003c57a93950125185e61e8c268bb352dc57c8a8705f6177c33585fb056a08fc16d94c90a9e176429d86370d0a185c99394e185f6117c0f88a3b09f9172e11785ca92d706240c6896aa9bf0c7c1494af98cd6177c2fd8af92689533e19880c49bcf3b4c2aa8eca95a703ec5694af98cd6164454394b705f6177c2fd86311bb2533c57c4dd987c20d5a601cc031bce3762a67c5df0cd617eca6494cf0cb6195c3099178a9bb20bc9d488231036209c2d08575210d536e04e8da8a9b3237c46c94d78a0a11caa6ac8351036506441354cfa9aa52daa64ca87296e0bec2ef866b0bf60d6c1ae94cf299253561a39328a9930ad416d832529914a3e295928f0cf5198634b842b0a261d045338660a943063426294a0a9a7) (ReplayFast.packedGroup 6 0x480c33e87ef02021f8c8998ab1021a204a03fc0490762151c8b6854d00fe13841e7835706aa14bc8bc43cf8a8e152c31283b100fe0c9c907865c86ab1014203821680ff151c8b683b1057601fc3368a6c80ff151c2a5862522a201fc2a3916d076201242e98603001e4f8c1c484e106ae510421d843d017e107c5c5949d079e01242a5835708761084a20854722da4f8c1d882bb0c4a180c31d86390cd60d5408a828f05b608ec900816f0ea6252447f8959113a248c49e883509861a6c872475388561d4c478814910511d4e3a989b1098618c448447538a22143441243cfa7360624436888110ee219c437887510f621c418784c50a1a503a1aac43d08760aec8ea8753039207cc02793ce80ff01242a3916d150e151c024916d0a96189415d807f022a0a4418f93e307120c248ea81b30762174c9cd81892936180c31d83550a7610dc21e86392806013c33583cf057207cc34a947b0cc21f7c2cf843286ab151ca49916c80ff012400783550a8e45b42e9807f017e10f4a4945d38a8e2a1ca0e43558092151c8b693e30711073e086848080ff151c8b683b100922a1c0d9939b0312526c15d8603001e18ec20f807f0792107432794770a7610f4027863928060ae434a831d28f6073c3f487df0df210cc873859f10150ae64918913127a032e1af8af880ff01242a3854b0c4a0ef48a8865c8093151c1d8854b0c4a012403cc65d05f24542024c54722da0ec4a4d854b0c4a180c007863b0c9e01e41848343068e0a3c19385bf018a012436b885910c6214c421883f0a46168c15c88370442264c583820516d5012615d81c9273606242a385bf293601fc4a488ff1262233c44088b705be0a8c11080a506aa4d7450383410de21d5c3679401029220d44d0816f0ea20434037803d127a032c408804926f2244c5ce892286ab065c577407f83121a54a3d87e90fbe1be403f8433014a168c1aa8d511aca35dc45d886d04ae06d412a87388867227c43385d3045e089c458858b11050d5605285a328020b246bb407f91de230443988a904424d7203cc3b10c9e151c8b6949b0576152c31286030c760a4408a807900fe06249cd835508661a5418e947b0fd21f7c37c817d0136518410b94d5292e0c1416d821f0ba65064477935d10e5174e451935d10cd10ce47f88cf106a220418782df060a0a8c2e9858b26aa10ca2e9c931031244544ac939d0de205f404d80a5042e22da1aac07f0762151c8b682bb0c760d5447f8835060a0b6c11d8235086722741d5c1d1116d0d569cd85470a96189415d8291022a180c18e947b0fd21be40be809b239253544d081658262072a03fc54722da0ec4a4d82bb0a961894301800f0c761b5c42c88631026214c42183110a460c1433e82db0fbe01fc41b823b046a20ec0e8883e80ff087c34a831126ba063403f83550fde091442e40798a8e152c312916d05760a4408a83b10c9e526c301800f0c76057c219807913f6148c1d585d30dae0c4433e87e70d76059429781128ba7180c2a3863b063a51ec0a487e911de1be4a0c817d1146026ca3082168a5f138415d9402875718ec301811513f6148c2198547071645b42a58625001e10ac36b82e3062219f43f187e722661aec0b281010262058c28a851110a20eac42a416590a6003c2a38a7d174600f402488370fde0304214822d28c2085c06780a1107d01e630183b10c9e151c2a5862522da0aec14881150c7610cc270838b1292218c49880790986500c49e40798c9e23fc0a4830f0c760b8c2a3854b0c4a45b415d8291022a252429281790de61cd416886f50f0244cc378818b04ee180c24f84a101fe0de429789230a2a108c88381650e7e01e402b8b2104b628ba297c547075245b2219c4331292218c47f893112261494187814906ee13140bc84a10f021bd2219c43313f614bc47585d3109927ee42c88f30ba70524215452f801e131429786d710a60c441bb94a50cf914be262842b28f605243f288ef0f020ddc25043b18a8e45b415d854b0c4a180c31d8657063e0a4408a84e1076251041c585d326f60ea421989fb0a5e24444a38861125e13141bb94a528f527ee409882b08664ea4411947b098a5292219c52d086514be2e9854722da13841d894410716180c31d8517075227ec219c52f0a46149c219890893f7151c8b6854b0cae189418f82bb052213841d8944107160ea428b818b0ba61a5408a86030c762734a3d87e314ce469c0e649cd90b2214c217884c8ba7151c2a5916d0c4a0aec32b831f052213841d8944107160454301894910c62584498852503121a5c16982f7106a145c2178913075310fc1d4442f898a0ddc21292a70e7d0ec62a3854b0c4a195c18f8dc1076110ae9cd831d25190ec61d8859b0a8e45b415d854b0cae1954312831f2652165c270920d042a174c217834906ae4f8c8c1843d085527162c1858712ad270e70b8ddb21d63e1a215c1c9009e19842fa859f124610ac46745f58bea229a330c87b121a225ca4a88c88ba7151c2a586250cae0c7c1d8859b042a45b415d93290b2e13841ab863903921754a088a7d069210e421e804e86934f7c1a485a30b422562219c92710a624c426289b08857220444e8961278220421d8c54722da0aec2a586570c4a0c7c994859709c2003c31d842b08660ec416982f7012e174c31c45f590ce)) (q (ReplayFast.packedGroup 6 0x2344a32900b0926407c22f8edb0292207c08689a0823301240518fa900f2152c31d8295022a2e1c15694df0526195c1848edb00c21d5c0a4814f28ca402c5c381151e7e3ea49cd811928f61fa437c817d040a1fc440d8c550262268208ccb871f5222dc41a8207040a268481792051af204d42a040a380f2012408c80a3079e4e4c15e854b08be4e6c31d829505ea23a446d80f728f61fa437c811f21fe095424994650e3e3f0212ac71f1fa5047e9cd863b052a23a4a3d87e32266299c18e88db05ea03dc08f88d9057a152c22f81890a9a151c030817508563f4c7bb8da321c6281485c81fd03fe16fc12a8413117245e4179935b11be052c40f442b80c20af431d844f04a2237c39587270c9e1b8c9b7871711ce056c28782f10eaa040c9278166879f152c08c845f009209dc09783cf25aa0a0c33e804904ee04bc940411b80c203fc01d936f26d5028e2a5811908be01e49cd80490c76046c0518277062a04bc94083d71c8a395440882c900c207f447988ff11e2130ca3d87e50f02128401d884b004e39d21ebc121059223ca08dc0fb01fe3bfa051c1190a961974051854d22f1028e03c80490c76028c08d82c911a223fc14a831d022a2e1c4088f2b004e3ee208dceb5004e3ba2051c079009218ec0518ec7023644a4102842b1c5e2e1c45b411b8a961974024811908be3bfc76384e300f24e6c00785470c7634f45e28ef30236500437c87e928f623a414a8b87018a22dc20982071e25046e47f910d0855028e9cd82c900c2234447f8251052a0c74a3d872b022a2e1c3f486b111461be4051817c823301e49cd80490a9618ec08d81190cae0f5c09788e911b651ec3f287e90fd61f7c35c86f911a213dc45c82df063a1a540c482c921fe026c414829b056e45dc5038201086520a627b88b909b62c3c47284c7054a3ad412e862a87af152c08c865d09c6195c08d846500f2012431d8295022a2e1c15684db05262c3c1848343068e0f5c3a9881185921d5e47f88a3040e081494747539e560b242b08feb0cd63f8c0f981e511110f5e9cd8189085605e44a488b711fe257c37a86f10d32131c35c8781093e03fc22987750e5a093416f82a50e7218ac0ff825d1e5504660249393057a046c03c939b009218ec14a88e911b651ec3f486f905ea04641eb90ff1d8e1c7e02e932c87af046c024829509ee22e41eb8f2b04b609746f58feb08f63f4c33ec6591f710f5e03c817500920a5446d811911d20c749cd81890c7601848718a0503fa07fc1eb425584aa095c58243d7852a09445e6872521ba2c3400782a3032a2c146aa82dd05d20b9c05f8887273e029a17ad39b052a23a4a3d87e90df20c7472a817d0136081403f88a0823701e40c4804904ee0c54097811b1292048472a827907ae0bd444e867d27a213dc467467d9c8a07940ef8b1b0c7617a433e896105de2da433142f59caa003c17a9329068a0d1c19081f1116e069410288811a5227b40e3467d9c8a0be433582d31d2e0d1c0f28a408be34d3c72243d78a5e23fa1d8c11104e1046e9cd854b0c7651ec3f286b907623954722811b04f20b0c32b88f30ac23a742f988fb098e18aa1d8c28303a73cac2b18fb882370af49cd947b0fd21be43f58695062a062472a8e45085605f413c806101f6026c102803309ee01fc44f8257140e077c73a81d3004e2eda03fc32128760b4a03cc04910c601e442a83b10be2046c42c863b052a211c18b93f90fd6182c34a84db09ee210c1eb828300fe174c7e043d7852a211c14e8b191caa391412b8a0703fe077c0da883f107620dc15b8b7c80ff216414a88470c160a0c2498f2b07ae096c12e8dbb08f601fa08dc2bd10b218ec14a8847062e4fe43f4860b0d2a148c5c18e670236136c2e9900b092612341eb8b8b153a0d5c76d901509c6193c2108bbf23fa21822f8c8590c76218c02483b1052a211c18b93f90fd6182c03c88550d2a152c00786570dae13dc42182df053a09245c18fa91e7e281c10f81df036a20ec41b858b22de011c42e82310fdd174e2a3918306ad14be1648e2e876301e442a88630d2a216429180490a96003c2a3863b022a2e1c097883f04ee0ab426d831b29be195c32e86d7161e138c42f8605098e3abc3f287eb0d721e0424f83b11f52081c0e8902f107611d62c585b8876303fc22987750e5a093415282df0c562d5c12e8a0703fe3caa03cc86310b201242a5846508be0ec403c865d10b6113c9c883d790b204bc423860b203e0f3e7e982831d190ec643188590092152c31d865710c20ec415d94df025e211c18b860b27f21f8c53383cf0bd217c49098842879f2184232854b00fe180417981cd04da042c40943b190c2119442c854b0bf6217c2f58605272601fe8188feb052a3a74141884680f3216426188630d2a148c007863b0c9e1b5c188807910be181475787e30fca1fa4899871f0d724e5c42182ff08ca46e41598101021609bc40985e90cd6062c17185110d7a059c23a842100de0f5c1f8885080f34d14024c54b001e151c31d86030c4a45b41d8804900fe216443185230d2a0f3c42a84c300f2193c36b83110cfa1fa4270944106ae2144210843d0a1a527c3f740798a9601e21e7c07f10c6216429180490762151c8b6854b0c4a180c03c84d90be6526c421800f0c76193ca2086d706ae214418882df087a) (ReplayFast.packedGroup 6 0xbac14e80708403216402483250ca624fc051851f0c9a251c284863b091a236c18a82a10ba601c416e82eb05e223149ca882a80e31a5c0c486650fa21f743788a0702f6087c04d820100e1174e34b818905660adc462887705d619943e887dd0de2281c0bd8221044e026c45691cf112512361928bc2853325142f688c48147052c16982f7105501e6159921280e30b6ca1d88ac809301240518071053201e414a88db050e0a14729407980f20a644a4831d00e24e6c024854b0c7604545c3812f115a0ab4a6f865711e60b240e8817911261be42c587e91286167c33f43ab91fe181447d42998146012414c829508ea4d142374299814601242a58b87025e0ab4a6f82930cae0d0c1a382990cd607cc9a285d3091a18141d588fe891b23ec0e888b28533012409782ad05260d1c18494df170e045403880a300f24e6c0c48633286619f414c81c70be61a5430288fb116621f4164848c8be7062447f88b712be22041648699091b0884a0f935c8533028c0248633025e50cc33e946500e204c414c81ff092210ae215825b04ba382a215d27d1ba50a66098863483ff33947ba825b19c901c6051807927360624024863b00e20a64248842b170e04bc15694df05260d1c24685f3286619a479a901d03fe04c46f882630cfb233c30288ca83ff3e7c79a81c7189a07fc0dc88808cd3012403c80a300e20a64215812f0be650cc15682930a96537c0c4939b170e0d1c246863b08be18d4098810d038e19a478c8ea303fe23fc0a488348cd319a42b08fa68cd306240ff88ff106a22040a481b9183107fe30288fb116621f4465820703fe264a31ac54b0a6247e22f9c04900f2028c0388299085604bc15694df05260d0c1a3848d0a96195c248866b03e6174c2a5800f0c6a3ce480c81e308be14c41ab94110be6338a31ac54b001e07940f38f35197a117c2988357282217ce90e80e112dd174e44e8605113112362a58657092213843198b0f0cd6117c80c855d1e6910ae248849b0a96003c14a8e351c92397423a803b17162a7422f846f1c3e396c27184d9057601841ab8635161e504432b8dbd22fa395c15e8023177603bc2ad89651946398468d927128550a6603880a300920a6414a842b08ea047c23744758c0a1824474446f92be182c472442b852a09544748605268a239214cc071014601e49cd80490a962e1c09782ad29be0a4c32b865d06120d0c1a384e328ca3cc414c88b70c0a22cc319866b200a07cc0f2888285333e6c08a8547040e0814803817d1ada16fc37a840d07e6104c1ab87811ffe130409a8139093a01941dd8def189228b43b04071814601242a5854700e20a645c3812f115a0ab4a6f865711e651947cd81d1040e224c23a9006853325242a3829511b6181c12a894507120aec50642559cb20a247cd411f8a8e0e2426e85d280e3252405180490a96151c0388b8b04aa047c5c3812f115a0ab4a6f82930cae23cc1a1834706ae0744449858b03e607c42dc89431476167c20390831f4909a608085e90be617dc0868947118a20ac14e82eb04d2073212ac2550a9604d414c40719292028c024854b00e209541e7c1350a620a6626d813909c246e449981cb118a17fc237887684ab0a5446d860709c22512038c0a3009201c412a8b87052a236c14c8b351ab10a66038825500922e1c2a582991cb62744271807f0cb90a660248255170e0a5446d80a300f20a240ba8eb884ab01c44a480a300f24e6c024863b115a095418e8d59040e265c3f486f902fa0454144829884ab01e445680a5013a249c2158806823f09544a44071814601e4024800f013601c408f83cf170e12321e7c00912920c749cd863b052a236c3038117128a396c0be82bb142a1be431a8e610fd24c9c33f82d189c64402038c09b00f2252418e80a3273601242a5863b00c243fc37986f70df21cd435d87e90cfe166c13d8b87052a236c303894500e2085419094e111e6526c16882df118901c611b82330472201c449894300e21f4a13dc00f0919047e08f80a30092003c13d83cf091b031405f842b887a0d5a1e7c07912920c7434a80a327360624024854b0c7607f45c3829511b6181c4a282bb0c6a17a41e785790cd60ad432b894729c217dc9bd88c510560a7417486690fa21f743ef8a070cfe087c2cd8214879f0f3c50a8fa2879f00ec14486a91cc21c5c937427b801e3c6401d86a50d2643741f980c503fa2e1c5388e34823f028c024811f06ad095614a88db0c0e4d0c4a2411f9292003c2a39469121204641f980c10886112448c8adb12860d8c2ce8ff68233003ca3489090002249c1bf8437087a1d3c48c80bf16aa0d8c0fe8b871cae29c47cc40a380f24e6c024863b01463ea479f8119025e399c08f811d022e048413d894928f61f9435c82550ba6402c1e7806102ea35e4246901506ae19f421586928cfb003c2a383f307ea0304817862d889216da246c00f08661a4c1f983c7275e0302219cf3f0857009c7fd43cf8092028c76d42558a8e130426f84e1071224244a2900b1ff60e44316411f8146012476d804900f2028c08c812f1cce047c9cd863b11d251ec3f286b911b6152c0ba8d7904aa207c0a588df0c9e5194473900b0a2e124c24689b1203e108417ac53106ad095600782f726b605bc16988b9068a0c849cc89ed0289047e46d854b0cae))) (q (q (ReplayFast.packedGroup 6 0x3b3442388d10292207a24bc63b050e239c34b881f142a5032246c10d02da0d2c589448b8c06108431d848d0ba639347278e1d16223924719848b092e019450a80fb26d60b2437188fd281a056a2e9c2851cbd13de21b843b0b21123614a800f108e234424688d7176a10f445087fb017e127604e8d14891b211c187848d1a2a02942e9448d908e1494007809b28d205f446986f5098a0ddc3c0849c88e3180c14a85470222460c0388049001e0cf415f884708e2123424884f711ae17cc06080c50886112406b915f27e607d444345f39a3e08142e9c09f11421fec197937e89ef0a540078bb5087a228405f82051a3d123619e8295001e39e424688d306ee235c5da843d114202fc1028d22891b211c0079469088e10e42468d2288e3151c088918308e201c2246c7fb013e235a088c0710092152c2a38111025e518c1c4835709c214c4311833d079e11ac238d4c3093652f2235c54b0a620cf415f88d309b613842358e791cda0e44745446b91b2152c248844f1cd2237c235864b0bf639f21e7c5470a961384311838925aa152c29883cf210240f4983900a879f152c2988493297d0cf6728833d1f82124c7e9433d892a126c7de42bf850a0a249e94299840e349a14bc00f042a085c11b80c082c74f2c14b816282230ab4088429783724f22100c2071e45058e9e58e33037a38fa088c0490656152c2a38291052618541ab813509be14c426d8139071246e40e585ff017621f4434887510de267c6ee85ef1be6513c1ce8e048177152c2ff80bb1bba522c48340bb9806152c2ff80bb117a52a44cf40bb8a9617fc9db8af904b6230c465847108da15dc85940718a96044403883cf06ad01c60248111025e0cac15682930d0601c442c832b0526180c30a8945017622b418c84210d320624007820105b6071c16e8877054e18d43598a070d761f0c14b894302c6474414c946912110a5e9af8bb9100e242402189ca840322b410081cb10ee0a5c14cc269040a08249ec426984d206f40df8d40852f003c06e80be84fb08141048fd884d335340dc8d608403072c456854723062164007887702c617445a4843b1212249c0628617014a2fda0b1c877128a250c2b98c77040e30fa05dc42104ee003c0fe82172962085411b8239013651a40608877043e201c4a1890907e60a9c06f84cd008602ec1b6407180920444097832b055a0a4c3418117115a01c40518119823209f46ac4119840a08247d240a3801e1232038c85900920444097832b055a0a4c3418117115a0c640988615128a18ec08c88f30c9a194ca368947127e231428482eb0bda147c05182a500e1046601e8421128a1a6442c8189061e0b2415f81d1112645ec46282a502320b6c10f80e30d66201c35d89ca823323144a2854b0606251c2fe85ed1d66372a08bc2690429044642c81890092152c2a3820111e6174c08c86850d060a4446d86230222047408b84e114f61d44a1283570202108414c828304920f5c46282bf293613dc14b865b128e117c499882b09c61a5c2878ec11d7a058c5bd9145226614a431887408533003c14c8fa5067a085445682091ab2123606d80be867b3e9400780e304d202fc45682091ab10a660078299042a22b40d28205040e21dc4e38d768533003c0718269115a02fc102827d840e35da134c0e3001e085c11a9469009d04462e9804902321a1414888db0d06216410088f3061e044471a8e491cc6081c4568215195a08d411b8239112621dc403894303ca078414f81bb14a9044610088f30592080447985470a9604642e980490d0a0a4431188db04922314a4d894705ca1a5c3418859061e062431d8e1d04f204444158cfd0a2e081c4568215067a087c0808b428223062417e826d04de0b6c08885e9043e24cc2878b6c8233080447980490c760a5446d848d128a0a64325826902320b2433441198c760804246894500920a64325826911e6251c1728697023e138c14a88db0ba6216418781891cce38d47248e5904fa387c0a785f302321bc439c821f036a072443b45f381360814456832f176a084c11b8927013e201a08cc0611c9200ec733829511b621642a58d1b1b861a4c5d28119231214d472e426991e6251c172829511b621642a5863309c229ec2f481010be609a449986010a1e0a5c332882b0fb6052459f45f390b20a5446d8283050e0f5c7634299852a236c4798859127e0a643ab867c891b0a5446d85d3040223cc42c80490be61234325893f05321d5e0a99294891b189c14a88db11e6152c4a38757118a17f412485ed09191d5e4a38859052a236c31388f30a9613dc39a89330bf620ac2f58149252a3b622f9c6270ba608044798859009219f432587570be61cd49d9882a8be7251c313854b0be623123abc29511b623cc42c8249118a1cd441581490cd11cd62a582fd04da2644137467d852a236c4798859127e0a640a986699c3a0a147174635844208bc45690fb128517ce2fe8bd08ba70aec4a2820111e601242a58547055a0acc46d8623118a092414c864b128e17f42f68e65091b3e9c1449030853323cc42c893f02a63b6c70f82891d710806024864d128e080424682bb05660a62246c0490c9a251c10085e9242623142f691db1289080642c8049064a194c49f80a30a3e19344a385090c7608044a282bb0522236c18a9173118a) (ReplayFast.packedGroup 6 0x6241a2835106960acc8bb869111720f9c4504333852a073c29d8145068a0d441a582b322ee1a4419981890242228447288b907cf0c641f38887031e3cac1028d5487cf10840f881f30af20f9c2e6859111c619343ce82df11a10cce423883f188a069479581bf1fb90b8e0b180830a8e04448c1853b00e201240079469054a0cbc1718b37081a083c2d782950182036c22180d7028a072c8af834b03e6073c2458121109a214c199883a8917235c469888706670ddc9f8948a839f21ac090883682c7020c12a81110092003c0e79469054a0cbc1718b37081a16bc06080db1d2a058c0e59170839f020c12a8049039e0cbc10b8213166e16d411a82371c8a39546948e95037620dc439809f0fe5073e0e7808304aa122c73383330a5e228a245c0830092152c2a380ad8d0a02b2199ce55040a34a2171c54b0a8e1a4410a91d50c450a9600780bf087a03120e7c0490a960c9404182550a8e4b54056cbc30c45020e12a85470222460c29d842100e201242a5863b022a04bc19582ad05261a0c30a808308c602b432d82e322e61a5c2fe833310b6253446381890a4a131c54482a50bda1f043ca86bd105a143c0e78934866714ec210800f0a321424199848f098e130c24b848b28d2111c3738217101a1bc487388b2891f062428485190d2e14e43c593fd0dde1ae42458a8911861204080810d103a0bc4a23448b8a1224e4465848105d60404086944710610cce42f8843098e0bac54485ed0f7102b600791610656108431d864d091e02b421d8439087a107c9e68497013602fca588cad042a045c04a8595069a19d40b785e909161464246833310a221343f7883b106e139603b849980862f72246c50b0a0e2092199c1890f161bec35c8333061e18ac47d448b90b623d448d889521ca20b2056c48f001e45842108297018a122c22484450b160254056885b1252242c404891b112a0ddc04f8077191502b600780c508fe02b442f8851109a214c3f786990a0e063421740ad892e02b434c88fb2282054c596448b88fe003c8b084210916111c24684c7129a217c47d88b3125a247c4aa8153076a168477c448da79a1264246885b1252252c457856b1545123600780c5015a2144429885d0fde20fc1da85a101423662245d3cd001e031423f84970932122c0568851109a214c42e883f0a0e0ed42d08baf085d02b60c480ad11de24540a9830f0a0e1a7a056c189091a228c45381530159126600780c5129a217c459848d1259123e0079161084210dc21f844108860a5c2478497898e1314487448fa79a003c062847f092e253442f848f1259125e00780c508fe122c24b884d10a621743f7883f0ae20ddc0508d8a892f123c4778803115224ac4828153013a15c469c448f891a228c3fb8153013e47ea246c1890632029437d91fb09d213946c9448b90b624a4485894b091a22ba1dbd4dd102d0b8e29d84210a96196c4a7895d22e6146434c84c70bfa0b8c21b843f08820a5c24742e390c20624490850727fa11f449d4083809204bc19582ad05261854341811504aa04442108071001e18ec325865305c60edc24584970106057c27e83c706aa475c21d8439087a13dc0fa93cd0932218447e892121ca226a24cc15f13821264292885510a221343f7883b00ea166224cc18b0a72503435f933d291e161c9a64497891614ec2108a59086e1104221829708fe4f3424785f3031214cc24b8939093224b22f9c8550fde143c0c689cc892f06242998497126e12644954533920e229448287ff0a1e0c649ff4497831215c424b88ab11521266287842e892f062418c8aa3124a200c287809d0df5123e430895d122224bc4ab88b5091b15c45514083891604bc15684210106218449d883312ba24840c485250a1a1cd434c878b119a1ae49cb4083891604bc15684710106149423f885f1026214421d84390e6a217442688430afe15c43a2408388e21a5c2a585fb0a8e460c210800f09fa0ecc1e38355087610e421e84f7080e12342478497020204c40e5849910a2247c453891d11da22fc0c48319054a0894041449988e21a5c2f993db093214cc2bf806f0cce07d43ed85f516061af22f9c6971196230c42188bd0bd65262299d3db093215fc33393a707b9126634b885d12aa243449b81890bda1dda24bd46f02d5123e0898825103a20bc2bf89c2891b152c2fd812f055a46e439a942d22aa04040988825104645bc94187968917131c261893888ff1494290885288e3143c2898916876f14ec2a583b7021e17f423e43b78a7611fa171c0490ca6192c097832b055a0a4c30a8683022a095408880710c7611345c58aa505c611c424588131066062429288310d3214ec210849f0efe1edc544873f103a144c8cd810f238a209452c8443076d122e2a58547021a4d1c9014471801e131c2628831121e0434223843f15ba05aa171c1150a8e460c210847105c6122c2928149061e05e437986f514ce1e0424f8533098e441c4ae8101039a17a4901448b8316108442f88610d32131c28b91a10a42214c21b843b087210f420f885110ba21343f7809b0afe15c403a81fa88e3062c42488fb11fa149434c84c70a2e468212ac0490c0609549c5812e84ab180c2a381112306108403880490a960a54238844d17162a7422f84e30c96194c245849b0932123c246849704aa)) (q (ReplayFast.packedGroup 6 0x1d542f685eb0fda1fe41d888048917112424541118092003c0888533887643d4297c0c317a5125e03b80a116ce323a183c07716ce0c1a133c8070fea200c3ff821986ee4fca088c5e901b20aec14d834b06a20124973859b0842125c33581f30222201c405880d0fea131c11582190ae60adc3f94219930618ba088c4970cd6012410c85e901b2012497382b30b360d2c1a881f30a5e063415d93cd05360ab429c84c70a66044447188f9112e232430482df061608a455541118a5e0a6c15d8539098e4f3421082310ad6182431587bf0f861ea42e490fd0ae2099c44281111175099e118818d04ce222416f830b140d099e13385830adb23b421f88ea8ad70adc4354539a79a23944aa88fb1132099c46545338a66238c47c889711920924304818f1e7d14ce26385730c5e256c87b452f831a0aec9e6829b0842250c479889304620b8429788c504ce0ab446d426785c208c40c68249239a1cec3d4916521fa0794133452f8576251414d82a90562236c43b830b093b15cc896449781b20aec2a582b30bf911ce44b8895111a224434d850708e5122e2a3843d053202c42dd43338b2a255c40789210666226a23fc30b2899036602480d917a50f9e11d81c8866701dc2c193f3060f34342488d008533151c21e937f0b75044618591c281b314ec31b80d900920cc414992e70b36151c8c1842102e6026c20680ad03920b6c16e80e303fa43d4058811111b6251443b8943100e0a8431a8573066606341f34111a79a1084088829911ca2554406829f045e0634183856d07cf44b4a09828124490db635d876b0f5203341ff83d521f90c1e496800f060e15d4487843f078e247c1b68fa91f963b1c03080fb076a0b24356436d831a08bc14f81bb037a3cfc4f0827f233d0a6621083b70532235c1b6892a876f0a9c3fd880b0c1215cc1178bc71fba46d4813429988420a6421f83b711a60db448643b7845a0ddc06f4299801e0f1c14c88d506da247214cc18d0a42131c210863b04aa0edc32584fd089a0f9c30488e30532239a1f3c4c72342127c289877f12ae1edc51943b791be252c1b6c609066715cc183cfdd1f0206e4a094111a79a108431d886b10fa21cc43d87f3098e1824290818d022210fc438829910fe0954325887884ab33a42838a48822321bc8b883772115038e206800f0a8e030c22485ba815b103400780ac81b3012419894a2815b083c06e80c281470a0c79f81bb204d020e410881d103e4ea4124900a8093044429d80ad0576012431b4071801e08d40e394270425012605682bb0106151c088918300e20124342868301b20ccc05180e304aa0b5611a821484ab10f421c84370842003c31d82a5083e458432586530b22095442e885110c21b5c2bf8e61059238a212ac2d5060e0db412a88a286db14940c48d15013a229445388b5098a0b9414c430791f2127445842d58a4a062440087ff101e1ff426282e510160a66289869b0afe0b5433340e3852e0a94071885311524b844018255813a0a6468c40e3852e0a9407192e1022f0edc41f80a10fdd038e0078d1f1a32349c1bb83f5040e3484452843f078d028e08885472306020c05680490d0a1a0c30a80d90666003c3a881170146038c0278439087e0db41e382370916095418383b71a2e06ec69243b7814a027c3fb43079c9e0fdc68c4255900622a49ee809d1a31038e04180ad022201c42a3918300921a0c30a80d90d0a0ccc3a88a7b0202045c05182bb04aa14ec2a58447088610f407180e108fe0b6c31c866d04d617a42c8860103ea043418383b70ca6062c1f3823709164d0424b837727564f740c78e32892f152c2a3890b1222240c445814b0f1d122e7268e39037639ea1f3c86f10f621cc438869b08d210ba1b6c217106e1fcc43d887310ce168404f8d2686671d4415d949102c5036602480ad0c2a1a0c34282bb0106151c088918300e21d4401e811701460364026804729220ccc41f884d0fde21741b688530b420ddc0508d8e86db088c210800f0c7610dc20f885122c2192c32988610dae144c2bf82e50cce1f6435d87a9019e08249fb43338842003c0c485250242228447188d30ff61a6c262809d28361b2435d87670f1a073c46b8437083e23548b085130c96239a0e7c5a10c210366051803d0842073c0b18237024222844718333009e234c21e84c50aea235c06c91af23650cce0078447087210fc3fd88d7078e02742d0941308020b8e0dd8d50846f003c423883f034a08dc2238439087e1fbc42983c727ad08de42e884d0aea09f46b041638892111402740ad8106151c024854b015a0b8c0b1808304aa151c08891830a7601c40248295046e0adc0a2804d008e0ccc09088d30ff60db421d8d9111ad0db646988e511c607242b882351fba36b410288a08667211c42f884d292221742b883e71fb908de14a81cf066600f411b884710be0a84263848b107e0694110836d1fba21742bb84451099122e150832f042e084c2d7821f10ba15cc1b683e78506409a11bc03d0242239426383e709162284197821704262ed42cd85af046e235c47187fb0ae6027ca09448b854e00f40fe822109160b742478691068e35bc471857306da08146d6448f8a8e1a1c16d85cf01c616ec21c804e8917088418c82a70d32062421086b3140e1aec3e189cb14661fec22488e287cf) (q (ReplayFast.packedGroup 6 0xb6c13586610676224c447888b039e220a19dc07d0b0210c448041678a2e0bc433287db0dda14ec0b3810117a6036c0a341cd885e06cc15d8547230614ec0078437087e110c02786390bd20cec0488267076e086434b8517039a1f6c53386ed07ba2ab4080814687bb224c1ee888e86770cc4007833a885f0cc400784f70b22164c221833b995a14ba026c33300920cc4245804d2652164a026c00f0916194c2a3854b019e188c199868300920cc48c1863b009a10dc21f8443067614ba176c521085d08660fa8219125d01362a584630576151c8c18421001e40ac04b8497009a200448e89191242209448d912b0d36160457f851927e63404244940c809b0aec0078097092e45842a584630a8e460c29c804d083e026c05e82ed103220cc11489c500ee0bbc36542ed95fe0bb444b889b046215fc17886ca85db08a44e282ed1a12335c36582071169013615d800f012e125c8b0844b009a21cc40b886510f20ed457f89fc809b01340e544978a8e460c223843d092e044402394308a73202c40787ed10121fd42bf807d13fa27dc2778d008917151c2a580cf0c460ccc34180490662460c007863b0916111c21c843f28ee164404985ed067e1fcc16a8538867f16440fa833f1032209c9f989c500ee171219fc59103ea2bfc19f8533913624bc9f989c50b890cfe2c8833f0a6517b62c8800f012607d4400891d122a2484412912b0b022bfc9f985c593fa0fd4684448b86660124007863b091610dc21e84f701262f4c04d80bd0b8a23b445381d122551716007809303ea14e42e28819135a20cc03b856a8b8b07d457f8533113623f44e28b2a8a6707d457f846905e215ac44b88890a6615fc5af456b84522714365453983ea1fdc3fe81d10fe914ce44b881915fe261a245c5470a96033c31182bb0666180c024848b0886164424b91dd022a4b8443d887710e221cc43788170d361484234818b085d125e2a3918301ba036c06b81c703ea0442245c5472306012419880cf0d060ccc19d800f0a5d12060688231044622c21eec88b0a4252821dbc81927524fca19dc215042e32b411a80d50b26044210cc947113608644884333819e1a0c0248331001e10ec22480d90a5d0c1e00784490876030c2208445078e151c8c1854b243608fc2e8824304ce058c08882d71116240c482849711490b5e0218af9291630f45ee924918ce31d461f8c6d03d20f6c16b411190ee2194439821910dd036611c8214819f0124198800f25ce122c2998049067e036415d80cf12aa0cec1a5835100924b9c2cd8111113207cc0f8857900de472a088c0d90576033c4aa833b00924b9c2cd80df123e0c1c21f90f7121e0adc504917081bf01dc2c191ca819f0cec0c680d905764f34024833125ce122c1a583510a76108400780df0f5a1ea436780cf079a0f7404d840d089614e408884c7153a4e0432581f3012a05bc234856a8223036419d80df0f5a1b3c06783dd013614e402492e701c610341e687a9031a0aec9e68331091604441a583510b36151c8c1853b0842003c240833300de02543e981dd12560edc290825486670f340c6915f03e219d419985130ad71e34290888f125601dc3e9453986960d444a187d300de01dc0f888928903131c265894312661f4c240806f00ea01dc08681f110310f765e98048819f037c19d80d900924b9c1a583510b360c1c067888d123a07cc0f8857900de472c19fc09b17a5033e3d686cf0f461d9c2cd84210a8e10dc21f85bb22ee026c06782b7067e21da067c34b06a208b406680cf00de010c0f8888a860f1e9453387ad0d9e0cec024833125ce122c08880d90696151c210863b04520c1c21b843f0b7645dc04d80cd019e01bc039803d039605bc40b804310450cfe439861110dd0c1e0ee800f123a02542ca8675124216043aa816f1049037e19d804906624b9c245811101b20d2c1a8859b01be250c87b90fd0ae215e448481f30cea10fc44989c51231037e19d804906624b9c245811101b20d2c1a8859b0a76131c18380df067e07cc0f8857924e243f448e433f912e223487b843f0ae2222a06fc34b0b36108411480df21ee43f454285710af219d4490843f1221037e2108547123a10dc21f85bb125624348bb83770136037c15b887a860f0cec06c82bb279a012419892e7091604441a583510b361084007863b079a0c1c1ee81dd045201dc19f80950b2a1f6433a86bb138a033487e8cd70136081410988b087bb0f341a58351076e43f42bf857903e619d444d43b786960d4444b894b270a07ca19fc3cd001e077403b80950b2a19d44e290fd1992255c0f085130ccd0c1e1e6818d0a8e460c210854b001e138c28c850708c645843c68763067e077404a8595060e4fca19fc33f0af207cc33a83b1912e15fc44d433f8a0e14ec21090fd112e07c403783df07ba0ed423e892b126e10e41af890c8677036415d93cd00920cc4973848b02220d2c1a8859b0a76108431d88071016203426383b10fea07cc0f8857924e21644400864b10121464283833b0f5a4fdc3c485c5067e1fdc2b89177176a4f1404d825486770aec40684c7279a108435e833b055a0adc1db87f287630aec406880b0696166c210854703ba08ac1d8880f0cea15e42ca85c7086e10fc3d185bb10061ffc3b39177013618421d8c58105de2a143d28a670cc6) (ReplayFast.packedGroup 6 0x48e024804d039e0aec29d854b0a8e18dc3128329024514662a5800f0cae26f45ad80c30a2f0d3410a4499868649a219dcccb03ca342206ac33b01aa223224bc54b02de19b417b865688eb209c40180751229060615d85470a76152c2dc85b7081a0cb40c08637076f049c31241cf809a151c02481cf0b7216dc2068ba684d7003c04a8f8118f6341c8538dad12fa417a0e7c04d0092151c2a5861f08de0b548c1800f0c760edc239847506920cb465681cf087e0f1c04a859504d63e0468390a720f24302135c595001e025413585c31016247444b807716cd09ae7c48fe31a1a42440dd8498845324b42b9892a839f012402685470a96187c23782d5076e11cc31d8475069208a41968215069a32b410b9183001e112c02782d30cba09ac048849709ca45c40e7895f0b3a2552272d08b1fba3e0463d8d07037212660f190de892f003c048882710062414496892b111e01cc2b88d0688eb151c2a5861f08de0b542399183087211d4245c0bd042d11d62a382d50a96187c23a8fdd1f723f041c88913121a12262cf88a488eb0b542a3854b0c3e11d42ab8f511ec20e4410388a488eb151c16a854b0c3e409c10388b7115a22cc45888a1114a148c150827f0d464742239cf8f0ac641aa237c329147d0b5616a846f12890f768178f8f2126386412d9340876f10f41db834907ba11a615b92e087bb111c1ee821908633df4217c56320b50f762a3854b0c3e220443e887722e2181486243b7865a29ca19fd24923463df2199c34703910b5623a89490c0e236a114c32d05a908660e789550aea243a0e7c5730aee24320c5cc311efe310a0a6c87b0b06219208dccb305de2d7c43640d58676086440c40cf9b2e360c1e98c8e809b0134024833102ad013606780490a76152c2a3862305760134325949b08c6046c5e980d501b6051ca4e811281ab0124198800f009a192c326811b17a6152c2318547019e188ca4d82bb06661a0c29d863b01aa0534656830301860b6c0e784390476044c3a1414d801e45841d8833f086e209c401892b11de235c49488c1031608a434d814d08fd0ec644b8887103222243fa8885112a1a6c118830b03160534a26433f8b2a003c0488a97067627f414584ef1a020794662428b923623d44a5858316bd03560248331001e0134325811b17a645842a58547019e188ca4d82bb06661a0c8c1853b08420fcc0618215195a08d406a81cf0226051c027843f0c7252dc2f4828b067e4fca19dc3b100e60cea1d8c7ed00ee209219fca9706720cfc0f3816115be209219fc9fd07ea34242ad8cf2867343540f181e519390a2e449881920e2062c239411b8092046c5e942658ff609243fe4261883e24ac47188f9119209245e7411b819e0124026864b0c9a0ccc341811a83db21ec435886d10d21a6c8e641cf857614eca01411b8a8e152c31182bb06620c1416d80dd0136087ca4d860323061084007942102de268408a806f02020434098811b195a1e4c11d81ed018619d421c85e9039e0994065818d019a1b2435d873304c21a6c19c88b10516238a065c8010ffe032c402426592322424065893284c3536413094d71236032c485426191e2473446141cf90ce1fcc43d887710d621b4437886910e221d443c8313031a1a6c28c8265053a098208dc0dd043e003c2a584630a8e188ca4d91830a76108404a8437087e49c40618675046a17a4330869b02361fcc43b887510f20634a6b411b8d36073c57c948b276e15d451b811b05db0e4c0dc8fbe8237009c61f8c67023631c20e7c7ff11a6222c47588bd031a5202026c5470a96033c31182bb0d060124198804d17a6073c176937b0cb50bb62a6800f05da110c21e80d7078e485c0b542ed8a9a003c135809502de05ac1a6810d042a45e420380c284d715340078437018608541a6816f02da0f8c90b41cf80922f4c06786830662152c0078cad06020b6c11e932902da030c203865b0f26493457a4167879a16440278167121a234c48888a50afe06947eb8c41037e3c920b3c3cd0b222be40b381cd101622c44718043034a53120e6c5750afe42141c98c7482cf255c40788e7116a15d402181a5187d01362a3854b019e188c15d83330d06180c0248331230614ec007863b009a10bc0e681cf195a07d40378093088e10f406b94dd23ba18e40c581150bd2059c4a38957124224bc488869b08d20bb20e7c63b0092033c34183330a8e152c311804d039a10bc0078097039e10e421e826b03662bfc19dc219100106ce0d9804f05de0bc450c849910010bc64e283b085df335c66481b917c909ae0d9804f001e025c3f68819104a139441141cf8c76012406786830666151c2a58623009a07340078097085e460c1e381cf071a111c2f6826b0fda2064413883327e601dc17789fd07ee15aa135c00f078e17b404b82190a66003c1e385ed0432025c31d826b27e627f44fb858700c2338c6848cd7199203ec1fa803b03222e4a135c00f078e17b404b863b0fea225c447833f0afe194c67f83b51129086657f807d0fe9073e31d8049019e1a0c19985470a96188c02681cd0896073c06d8bd2839f18ec02485470a96033c31182bb0d060ccc02681cd0896460c217800f012e08641db853b0c7217a40b381470a2e17a417886650fb21ea43e887670a8e06cc225833123062f4c04d80dd0162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c4a6d433f8a7604c41d284b8811f023c24141ff89aa012206ec43d27dd029e18180a6811f012426a808e8147152c2a386210b7e0e1c1a481cb067e21ac43e91711102181c862408f814602c4059808f0092003c1ab84470886112406e80d701b6013407183c7099e0d240ff82bb0786146416d817f0ea11466024854b0cda195c32a82f3278e13f20ffc54b0a8e18840e5833f110221ac43e91710c0e07fa267c04902525082235c1cb05de45c468240a3811e01242a58547014604a426a835708d6120c02684bd2842188224bccc919c609746854483809204a40c1446b809204a405182bb0ea2013c199818488571fe40fd88c8882f158c62e440b990a321c1428c9487bb133c1f443cf887611041e343c385762e521dbc0490cd60ad498a8593099e51ca191c22504621fda0e7c88f112e167444e416183ea324419d884119b1028e0248129014504fe50a8be48277184c348412380ee2d9c17740a3809228f40078afd0305023e54180488107003c221809107dd01362a3840b070d0126026835709c2020c02683570276012459b934b011e048c09a813f2842028a091c04d28c5023e02683570246137c0474123827601341ab854b024619b413684db0bfd048e2a584db0bf5023e024808302c201341ab8123039e14640b689a105ee023a0e7c547284247fc0c2408f824609c42a383890092020c0b0804d06ae152c32b865b28422f4c27e81390a3214e442784db039605ac04783e50176176c297412382c2020c024854b0246073c32b865b17a6104c27e41cf824609c42a383890092020c0b0804d06ae15342a5800f06462bdc8be9329030e04e420980b309b6072c5d880910caa512405d85ad0b2e14ba091c0491342125c13885470712012409d8083166e4d2c0b0804d06ae073c091813903960c1c05d82bf10d621b41248868839f120c0b0c04d06ae152c2984157885640245478f308223137c1c440838c76012409d804d06ae020c088854b0a8e058419884e102ae188a0b0c63b009204ec0268357010604442a58547076d04462a5934b25ce137ca3284e10a62136c09c8135237213940e580bb10ea21f4435887710d222049cb831714b64fe2041c04d06ae01242a5854728420614194832d0c4a073c0418b8b02220f3c0b0901f1f52402c7338207092622b20b0c049009a0d5c57b854b2842195c0c28343068e0ca432e81cf01062e2c271816126b2459c1e7811107e6151c31283dd0786077424c858b25fa105c7178ef31dfe03dc90a44178a8e0124a10854b030a0ca431284171e561ca47f54417809206142a594210a8e0ca431290e30be10f76007809303e2035465b8ca921c6336a1e7d42109c904460418b8b039e152c024942115ee19742718547030a0ca4312804d02220d5a0b0c5472842152c0c283290c4a0cb41a38357001e0f1c2eb8349022304442728f131fce424c74d90b905924432088d02f1cc6406ca618fa48107073c2a380492842152c0c283290c4a2bdc32e832d068e0d0c32b804d06ae130409d854d001e13f420b9179270611dc9c684d904de19d40b682d502220f74041858b0b12025c1e7846b02c215ae79f85631ff505860b0875288d7235c45085a311d105866dd81610ad50f3e7178edb252a161a0e7c54b0092508457b865d030601341ab854d0a8e43845e2917881470b5427081cb079e251446d890910ee4f0c2bb80a31fb9048e026835709b6152c27091b90bfe04ec024934b039e0cf41e7812308d613920e7c54b0bfe251446d882b1266231408285ef1595048e0e781230512530c6728263289e23622c3c8e511ae23a440f888711aa1a6429384230d4115ae654828319cd14e60078547041e2bc2299c50527f90916122935e8a5f21a44d989c28a33151c1c5854b09be138426d8139026a072c8dc85ff017621dc434886f10e6205c43a8377020a10ac6fb44e58c06138423782d4892f0c8c907413b868a0134024835702760612183c99f119621a445e88bb187215dc1648c1e857f2eac912886e84d730b462e4239829a21c2039c00f0122221440e8869119223343fc80730b020bba0ffc4e52189048ea5381231e32530c79a4123a94e07fc09194c31b99073e46288b9057e0cf2091cf75294e097ca618f288223151c2dd83890a96188c16a834907b9013609181cf08821124026804904d608e4183858b0cea0c1406a8441001e112404a84450876151c8c1854b2922476c0b181110c3e11bc16a8d0717ce06fc6674307847209ac09181cf088a1124220843b009a151c8c180490a96003c32b832324264dec9948af70126035409391db1962189416a934119ce333c12e8d0e847309ac091800f088210ec1e3804d0a9a152c11c865522f213f4a48941102c62b1a11cc26b024608e40e7804d009219b424b42398b9e08e418344978876151c16d832d0b7e1752135c1cf024611142248441087601342a391830a96003c1a8834b05760ab415b81f30c3e0b5404a811104d619d424b80d5199e336c0dd8d0684d70d2c1a2898a839f048c007843b089201242e885cd039e0d1410a94cc839f01340918049087611242e6826b0cd6476c2a3854b0c3e11bc16a8441001e162c04a866f0ba20f1ca4882db02c60cb40e7426b8a96195c1918518839f030c0b7826b01aa154c687418ba492062c79381bd1ef9) (ReplayFast.packedGroup 6 0x43423041ed811e003c05f8049147a013c1ab818b086e07b415c826904121fdc02188a4857309ac10c82bb280608b442e880b123a24344ac89370a56185c34a84c906ea0e7a116c5750912244a0f6c04906ae10840c58a3d011e003c05f864b0d2204ec903860305be107c104837511621fdc45288b300860a9c2668ac881a30214181858b00ea023c024854b001e151c0688117239e16ec2dc941d147a192c8c4937d086e12dc0498461021a05b208bc541018103462cd80cd010a162c03a806f011e01242a585470c760c241a28687093216e42db85790cd6163c1908327147a18e432e8621009e4df410c8357096e108422b80cb057208b408b87e70d761ea406885cb0086243208bc9970cf6217c3038846819b0214181858b00ea01bc047896b0fe621ec11880cd046607cc2bc866b0b1e045c438859b27ee472c3d4809b239e45dc8e3832122aa07b2066c87b086a08c404788370c76219c04e80cd0d921f7c37882eb0c9a192c43688790a3e054c9b842eb869e265c44042e59ac2081c6d4414197f2369c1ce8d82822f02142c5887b0fe6023c41b807500de012400785790cd6045c4338cad042e0d1404d80c10c7207ec51e9170822f21ec3f9809d03f6472c2d08873147a0f0c8b8408580ea01bc047800f0c760d5c0428441243610ec04980c1060207cc2bc85cd042e045c1a282b71ade07bc169814083df003c0608217031611d413484cf17da06ec5f74141906e1fcc433887f10e221b4111809d05ca1b2a08bc08500ea003c1ab844101260c0408b808f0876030490d81f30b9a085c2bc844500de18ec0f78735039235bc0a0868507d620dc3f9886710fe21c44348223013a0bac36543eb801e030410b83ea828301d4007921b039235bc049830103e607bc04780c1042e0f1c024854b0a8e195432b831f131e18840a083eb831611d413485a317e22ff44bf8bee828301d40078093060207cc2bc808f0a9a152c2a3896b0f0d045e1ab8075001e110490d81f30b9a10ec1e380490a960aeca6886390c260ad44c78654810b0d5c03a808f0092152c0078547010a126408b83e7086e03048e785bb028204ec9948656828310dc2a385bb047e0c3208bc075010a12641ab842100de023c024800f0c76024c18081f3043e0d4411d823307d6050409d8735022d05062a5937b0cad045e17d800f017e152c2fe8117091e144c0a0891f117e15cc2544513a79a21744aa880b1192255c0c48319054e0334175919e8283152c2fe8141119a232c2bf85731b4d05062548573101a05044ae44a99ae6353412e8daa891f227c45888b50fee050445341178a9617f408b847f08ea082451e889f116222d445388b3114a0864289857f1e1d11fe2418a3d0aed0fae047800f00ea0214049830103e608cc05f823b06a2087c24c835700de01242a3863b0b7616e4a0e8a3d0812123c1498ab50e6a051c08682fb01960b7c0b38851013a229a17dc8370fe6219c43f887110f621a404e814185d615fc3654085a4e2164203ac08f0a96003c2a381f500ea16342c78141010a07fc1ab84f7018216eca7091ce810b07fc04241418092050426a80848283050403a81f50b1e023c024854b001e11fc21b83eb077a195432d83250d2232b405f82fa828345640a0447f801e023c060821700ea07d41f3858d00920c3415d84d30c720ad42fb814087cf2e24024430d8546120a17dc437083a12a41ab42a3809e003c05f847505be219c43d85a110e50506151814085bf086426742a38f2601d20a0c1ff00ea07d42c78a59010a08fc027835707c2314c024854b0cb6195c27e898f0226051c0a0834509661a4211fc2b707cd02169d7807583ea01242a580750b1608fc57a8f69010a0d0c1a582fb0cae0b7c15182e988924fba16fc5af19590a8e2a586570cb6023c024800f017e0a8c1e384f70b5a0d5c20e84a90d210a8e02484fd131e0a8c34885cd27dd0a8e08984b3140508a62c380a7822e214c401809d115101d602493ef03ea4bf42c8830303e250b411d8351043e0d1c047915f001e029c05f8579084214ec994816f0452162403a85d5061a0a8c3f787f710161fe40c4830f04121a6c16f42a3811e045c2bc8049031a11fc187809d1036227c45888a905d20a8c51e8a550aea229223fc08f009218ec42e88430d3611fc5b78846861b176c0c685d710ba20fc421869b04120c3416fc2a305be449c2e345db8fde05243f645d782922c9a2eac8490ffa0274451407583ea1644181816f068e4ca405385a30baa320c6a182c910421ff403a88ec8bab50b413485d197e22fec1648c328b4734b45f581b91a55162641b87f310ce21c443d886910da205c04e82df0292145403a8986845314ec047800f017e01242a3804f074a28f41e385bb0c7208a441b87f310e621b440b809f029247ea114c5470b76003c1e3808f017e01242d1864b0d22187411b8261277a16241148475822e082445442298a8e16ec00783c70ba208a423a8c8c8ba316848fd814b103516262a385bb001e02fc2c445c39b6615846a845a38a8e16ec047800f017e0d242c4c577022e161e6c285631aa10b8e08b8da905c635922bbc8c104523f947be4519801e02fc027863909060d3c10c84cf0412227c45287f700862672267c26917ed120e0278483043249247be4483801e02fc41b87f310ce)) (q (ReplayFast.packedGroup 6 0xb4a13ec843110a2074463814b16c507e60fc80d504e209f424284d506ae0a8c21d83551186165480888bf16ce41c2151d4b51402098c65e427d81aa0a8a135c0e9009202140728075011e09ac01e827d27dd0a8e64f8561192d09f6210843d08760a9406a859502c208ac441881b11621fdc45385150dd6160c08089c304e2227a115c209040e3212066d33d04560332135c0e901ca01240428075039609ac26a8357087a10ec123426ba29a28f42ca83c327de07b421e80d519de156c23541c7846a071c1a2821484cb08147934245907602743fa40e981d20adc3bd422b914a22cc2b888b081d301240748b950092021406e80e5147a01d4047800f17be086405f816f05fa0c142fa8597152607b4241820904c90866072808500ea152c5a882150b2a0d0c33a94e0827721bc43288750fe621c443f80770b3103a61a5816e81cb0124042843727dd021603a808f0092152c0078085042e0a5c060834329c219d49f7844928b502361038d84811703446a84085811e022c0428245014d02160458085001e023c06280750092151c0468d43023234bc441883f1146054c0f281e3115e35d46438a3b01d2263c27e8387088a2972046c085001e023c06280750b8602340728883107e22a44508529062a062417082c91a5a34ac574817b04f2077c53240e58592081c696408d9146081c6b3408b810a003c04780c500ea022c04680e5027608642e1413b801e023c06280751a8635dc08c8d2f0276220c41f815303ca22bc6ba864b0b25086609d8219111e07444544219a79a086444b81d1116108662d08883107e22cc45082e1045606242948315054209241a0889f0df209c40bd810b0292206a09dc8f91146168447740e58a96151c1a486211a7635dc6b291bf1b690236007808f018a012415d93f50692170a045c049078604ec0248085011e029c11e807508d2022c0f680e5265e023209dc5470092021404780a7047a0e1c00780c500ea152c1a1834d0696086417f82fd0b26195c09d81c903da028c00783c7012e03a41358209110622a41fd93f284330124042808f014e08f40458075011a0f0c1a5834d039207b4072c27d11464ec41248f36810b003c04780c500ea012404280e504320d242ca83250c9a04ec169834d06960bcc17b809704522c940e481ed04ca0234104933d27623dea132c4a905ca227a114c00f012e031405380d5190e324c6418c8f2456320210cc00f018a086404b9357014e035464985611905086600782f702de0ba404a40e7801e031404b9357014e035420540e5810a023c02493ef088610fc2208349064a04ec1698eef05450216042800f011e031402485c3014e028e22193ee811b227c46080a5108502162a3808d070e003c04780c500ea01241e380e901ca028c32786750b2a039c04b93570109039e33a859505a60d1c00783c70a8e0e1c06280e922fa05bc04a945d08922d1c2a584610262039c2b08f4d1c823dcc32c8eb081cf3a6478890690cb242da051c00f011e031404683c70a8e0e1c07480e505a60d14909832500ea01242a585970caa13f44c780e702de025426a8357089203841e180a281cf003c04b826502c212cc06a92e1148e4d5c0f6843081cb01d4007834d06960be417982f70b2e025c0b080d501ce4d5c072853b0452044c023852f0c720864135d0c31e0a3df491590be84cb044c501422980ea165c024854b07ba19549fa804703da42fc85190791ef9023603a808f011a0d3417b83e704c9023602484d1011e01d41698345068e0c94909826b011a2964024800f011e01d42a583c704ca263c0b78655012a19d42238768811b003c04780c500ea044c0b7808d012a111c3de408d801e023c062808d045109ae268816d14b2099600780c5012e2c94042c0a701aa324203ac049010a01d411ec4d12749022e42388d7014a228203ac075010a022c070813c81d32f3c08c88a88117022c04291f501d201d404280d7027b4fbc02440e9827a085a045c075010a08f4047854704ca0ebc074808b039610f41c385bb057222944588867291615d457c82ed04d50ae6104818b10e6029441b4265811e0124130c2a527dd022e045823d0a8e0ebc074843d23ae0e1c2dd8587046e229445484010396219c26781bd0c2d08de2a38387046e09841328393040e356a132c2071ab9098648685a1120908fe2b18d84810b012426a8084846f081c5f741ed843245c209ec54b0a8e473ca7086870b1616da068c2071a81033645887f7114e0c8c77689630901024e01d8976810b08fc04283030b1601d403780490a96151c06680d101260d1424c85790cd6163c31c9155027a28f4027821903da0c841938217065e19745cb809b24d610ac9ea84b7133a115c91280cb049207ec47c41ed809e062c1a286390432023c00780bf0a320b7c135864d065608242ea92251142092444f413d811e012400780c103de085c02782b906920b8c23f409381a20334042858b011e012465681ed03de013c5c480d1195a02142c580cd03da023c0f7835700ea32b4042858b0606013c15c804f074a108400783c701260d241c6803d011e02fc037863b05a62b749ad813d02620b6c148821f046e09840c4869b04ca120436486bb0fbe265c47488cf239a23fa132c7f9278a09945e742b98092152c007864b06ae10fc049816d067e) (ReplayFast.packedGroup 6 0x23ac47888fd0b3223b2042c149159e2d7a03cc0d5069a0adc00780950a9609b455a85ff08ae0ec45b183fd0516204c0a9882080e701d4024800f0a8e02140398079020209c40ff80e7015a1a0c066835706a2090412180e5012216ec21b840501aa16541518485110a230c45f8b672021039e0398235019b3854039407980f202b60398085011e07fc05680cc80f301cc15b8049010a1a0c039807900ea1354072c00f0a8e0d5c0e485cf03960d3411a82410b7610dc2048095097a04c40b840dd868a0722056c00f0a8e0d5c04b80dd051d025e206862d022d01e603c80ad00e602140478049001e151c26a82b7012e2e6408b93a10b720376190938680f302b402484d500f2025e039808500ea023c0248683012e0d5a03cc073056e012426a807901ba0fa42a585470caa0be48a88b9681bb012403982b700f2152c06e865505f20ccc16940dd82ca2aca03cc079022502b602480ad09aa033603983571dde0ae2065d177292102b60478073010a01d4024868327de025e0078547084214ec70a834d06a2173c056823504824fd42dd8091039628f421b8409007a165406a84bd0cea04c40668c7f06720912039c08500ea023c024854b0c7601cc138942d01ba0404065826f24260d0c16e82fd05fe195c34193f509aa043c1ab8097022a039442a883710be211c43084cb0a1e17ac14f80e7234a15cc42e40e58842166c07280e70b2604ec432887d10da205c43f8c0b10ea05242f58f0c82770c540c4813d053e059c09d93e1093a225a09dc189044e1acc39c83410f521bc4376813b0ae6172209dc82f027623e2073c5ad0b5e11040734167831204f44188899127223ec4ae82270a1e2d3a09ec6970d32257209dc14902f205dc296809b03a2106c109881a81cb062444388e510d6234440f88d9044e1a64153830f0a222d3a04bc049011e01cc06e80cb0a9609bc17f9213010a195c34184d5068650b400780970431032e1598072812f28f4268823d06ae12f4060844504262f02039c04900e6134451e80850b3601d4047800f0a8e0d5c11e8421087e51a42228975078e165404a85b70b761a1ca1d91770cea0a4c523807f012e214444688d5123e2474490887103120c5417385810f39025e1788497175a2b644d1825d07a6419203fc843110a1fe446488c1117e027c06f4073827a01cc1a8834703f202142cd8075011e012424384210a760b142e780ad26fa18e40f6829904d6091c0fe807f012e032c45c88bd0ff2010c55e40cb85ce26741d1888a812f21a4173886480ff1984072886b10d221bc41b887d0fe625ac14e8315281101ce0fc80850b3601d40478049090e151c26a937d00e60d0c16e834b04320d5c08a842123b609ac25b82c5028e040403f809703da032c21e85b70b7607f409d864b01ca21ac434886f10fa21fc4368249099a09d2072c1ed279a039209dc4430a9611840868280819707b4162804909aa4df403a808f0a96003c2a3863b022e084c2dc85bb086e165404a80cb08c2043406a8589076209f40c78cc6819701d40078095011e012422b864b027617d416f80cb02ce0274428409780fe01cc1a5804909aa02141a18357058a051c9be81f923b609ac25b8219022a01d4047800f0a8e1124220843b0b9a045c10985bf014e025c22b864b0bea06cc2d182690ba22fb20d9c86b10de20dc43e887310fe1fcc18984cd0d3211c49ff40978a961184086822880ff152c042804909aa4df403981f906ae476c13584b706960d0c1628147001e2bec10c811505ba01d404784870c760be417b811308ae195403f85ad05c501fe162937d001e19842c98083012e0a0408b80d500fe06cc19182fa850307b49e682c50842166c2a3843d053216ec04d81fd05020396072829f054e2392140c86b10de20dc43e887910e613340c48315091a4fea072c66127c217243d782e9225a03941758abd057e09fc1408fdc85d7221c0c788b881cb3cdc0e080e485d32afc5a542c5809e058c06d829880e7012426a807305b60d5c04286870a8e0ae4190828f8b7204ce21d85be80e707e41478085009213549be834505360aec09b813304d60d5c25b9203001e2bec042859b00ea023c2a5846102da0b4c15c864b00e60b14171c449088216bc2e68228858b0c1c15f8421001e4f340f686610b26020c297809718064f8483885c9010e2c8c54b87af05c20b145034073801e10ec21b843d09ee07b403980d5012e37cc66342b9810a01d42a585470cae19d42e685b7086e1652147c085009213549be8219057612f4135c54b0a8e47ba10cc0850092152c2a3937d233a12f20fcc0850092151c0fc8687064e16e42df843b27dd07e602481f926ce04c45e140e5a9163d643848f22810b0214156808500924344072812b23a9039604280750092152c2a380e505b60c7c32b865d0cea08649f7828f04d60ae41c384370876165215ccb89088a1652147c53b01ba01d4024800f08ae044c0b7921116dd09ae29d9475051e12da10cc08503f32ae402440e98a5605f2072c08500920d0c095829081bb01242a5942d055250cc906826f0c3a0bfc32b408580ea0124007808501ca03a406e8094816b02d410b40e984d603a4a16821881d3012403a808501ca03a413581f90a96044c26a847d06ae115c21d85950572196c32e8675065e145a15cc3210a2e))) (q (q (ReplayFast.packedGroup 6 0xf1c2a38217110622a445388b10b0603941c383a5047a022a043c04b010a01e40398075011e003c1ab83b70892058c22080c1078e085c045404b809651cc025807900e601d40478049001e44541ab83b7087e110c08b80dd03da369c2ad8d808097166c03c807300ea023c024800f0a8e0f1c98a80cd0a72045c06791150b6e0d5c11e8421009a036c06b84b7010e0374073864b00962234428891b11da054c54b40e780e601242a589c90cb5037615d8ab48097166c0398075011e152c025865b08c20aec2fc93cd0cc203742c18b3a81bb20ec447888b112a22640c48529099a0952043c07300ea4c5400783c7011e1934329808705e22cec432888b112e226c0e68af8810f151c2a5888d10e2245448e88511206246c49093f3010e1a6c504852915f214243d6838f0d79033e007808f019a4ee408b40cd80f20d5c0398075262a003c2a380cd222a16dc2dd868722ee50ec9bf8293012a032c443840b02de0352065c0cb19bd0336007854702c611142248387012a0276085809d0197078c0f28c8e813b219444584cf04d2185a045c00f012a219c44188a702461fda042c07900e601d4047854b001e151c0fe8085013a031404585bb06ae0edc0b18445089211041c38095078e032a045c357001e023c0fe809d018a0214045807900e601d42a383b7019a110421f8443070e013c0f7886510e621ec0f180dd0b42482c64840cd801e0f1c066809501c2111c22482370b0d033604581fd01ce081c17285511ac5027604281fd00f201cc03a808f0092121c0078a3d06ae0edc152843d087610dc04a80cf0232022c17280cd03da2bec903809d080612dc2718613022608b41a740cf809228f421b8547087a013c03a800f012a023c1528073076e152c20484050197042c06580cf0282240a065c07503ca032c4328bf50372357a085cd4519be351c5f683931115032e03a81e520f2219464281b9027d02160fe8079011e01242a3808506ae029c51e843d087616e4a1c808f00ea091402781fd00e6152c0e885d50c9a4d142fd919b0bf9029e2a385bb0892029a042c205021608240398075011e0d5c1db8fe103ca20ec12280a5087a223a03cc08503fa01e40398075011e0124243800f06ae0edc152811901962bec90384e30276022c08982070aba358a089cdb11b3e044c69d413b801e2bec08c8049090e082408582051f9e3b147f0811381fe11548c792588217082413240cb811e02140fe8357054a01cc03a83b700f2003c065843d086e0254066824504120cec0f181e71f0903360fe808b01ce08ac0f1888d019e0f541ed8d7c8197032c047808503fa0d5c152807300ea0edc03c8049001e03341c6823d087e029c04a808b01ce08ac2d0888f278a01dc48a40e79b62366483c8160819b032c047808503fa0d5c152807300ea0edc03c8547070e033408580e50b06039c0fe80a7014a110c428410b811e01d40398079010a0d5c1db80cb019a07f408580a70412110c48a8583040a3f82085c08f00ea01cc03c808506ae0edc06580cd03fa0a940858443122a160c6b182071b61042e03c808f010a07f41ab82a50a8e0e1c024807300ea0edc06585c10232112c04183ef0226072c15b813b039204c40858169068e0b4c8ea93be827724142a582b705ca15c42d5892d096614da089c4b903960adc09881c9069a05b2066c1fd054a20ec44780a50b42022c2ae8db08197023c04281fd06ae0a940398075076e01e40078547019a044c09d940b087611241c380a7012a022c065888d111e263410384008197037448a80cb100504ee0fe82a5001e217444b891d027610f404a80cb101504ee2a3892b014a022c06e8387074a072a089c1fd054a151c5cd8441087e110c4958897070e029c073c0dd011503360398075076e0d5c0428079011e01242a5800f0a8e2bec04e8441288210fc42e892b070e12dc25c8603022a50640e582b712b204c40e48613238a4a2204ec1fd054a003c1e3843d0876025442e88971016247404e807704562632042c07300ea023c024800f010a033457d8357076e039c1e788b081cf0d5c007888301ce22a4a20843d114e1fdc04a858300ee2b52073c357107e003c2a383f3078e10fc22183870fee029c25c8115039600f409889e115721b2445086f11b85033603a8085110601e4039808f0a8e0d5c1db82a5019a111c2218449087a229c45888a9070e160c072c0e501ce423c1fc907481cf0fec1fb90a881cb03746a740cd854a220c2a380cd173610fc45480a7070e03746a88d4907ea351a06ec0dd03ca363206ec1e523ee36c2066c7f71106003c04a88a7019701dc5b38ad4810b01e411a80dd042901e6047800f0a8e01e40428357012e10ec2dc823522ee0722048c0fb0592212a042c079011e0d5c2a385b70b7e003c04b80ca80f3023c343868306ae01e45da82b700e101e62a38079274216ea03cc08f00920d5c152807300ea0edc34193890d0e121c0078a3d0b5a10f421b84050812025425b84bd056e01e48b782db026219b40b580d501220ce44fe8b6327e603bc042865305e609f405690f91906096c64340ad804600949284085811e01cc03a80490096115c0424091910e220c122840a80f301d40078095069a05bc1a6808f271201d40248073076e18ec169816500f102165b1809116be021417888508123) (ReplayFast.packedGroup 6 0xbfc3394099869a08ec04c42f395c20bc69428aa081d72bf40758b79068e2cca177c2cf0fae453c95e42ed80d6519a175c7ab0962150c1c541798066017c1028a4d14a21c3c4db82e10e0e0c3c88286b1253e14f428f850702f213d437980ff28950ba607f89e685cf11141ab42e58abe3f6a171c5551a490b7e2ab8c5c837f38ac604828f037e3ec2145c40f051601a486b42b981fa0184425428b881e159c14583c5070e46442688dd905710b5e83085571ea50ae62b3840f05160ae41e2426d84da3b9a145c1e7089a0a2a169c5571c6d0a0607f80f91c3d079e0f382d3257109d66668553198d079e0f3828105ae103c16f8b3104ea103c2b384450b762e144eb84af282d0b7e207918b1cde103c8c583570946117c2f0824a850309d42078a9903ce103c2b38e6d071612ac14041e7a322079c16f8dd9081e134459842df85a609d42078567231a0f1c1e2805109c63b7c6bf905701ea05d4167815d0dc21b8c38c87cd27c90b5e2078567070e464422b808f0789079e0f382d384ea103c2b38387232213442578357088a50ba162d22f057f0b3c1658eca83cf103c2b381e705160f2c03482b9870e10fc1f842b3859603dc3f0428b84ea13fa0f3d05104ea103c8c683c7078a014403484e31dbe35fc82b8ced01ea05d416781e722a509d6024840f0ace0d6c14583c5070e46442688357088a09d45c242af855e007c00a8c24855f32fc00c8be0854f01740308d30854701740308d36853b01740308d2a8533009c00d8c2a851f06e4604428b881e159c1c38b8923210a0652c838684fb2aec157943f071109d6328854e84df1544771426d8aa63b82135c4ff12e109962a88cf084ab3ccc7548f650cb238ea125c5531ce5091e02f86b0830f0d140c34245850a0b2438f4239806a0fec4d592b4846f0a14165870e846b05d44d4422d892244820ebc20b24ba44fc0eb422b809228920a2c4c528fd011e15b8047028908a6294817884330f94427421380ba081488486a483ff0fe410480b683f700bc01d8c2083f33d442ad8f8883df0b3c10d41d780b600c4366402b83ae00dc01541d783ae34640168be883af00cc01881d683db08240e841d78052303a015c03100562fba0e8c03124e5073e00f8c8880ff0a0c03f41cd8e2e4ad20d9c065144502360d9808d1ab506ce10282091f6905de024856706b245d2096c12d21f905c618d872282d70194956416980ae49d20b3c4c30a65059607d936882c303dc4bd415981ea4b920a6c13d0cd105262918b0a828f016c4ee414180be269209fc41112e504f608a9294827703d436c412381fa444208dc0fd0ee1020e07d80828227018c0ac410b80c64a2a074c50b288d039e02c883c81cb0d6c8de40dd81ee496a06bc0ff049902b608080ac81ab0c7407440cf8bce508a066c05d14d5032626c8b0e814f009c9f3409d862e4fe204ac06503ad023e26b8a58811703ec922408781ea4caa042c0651311020e164824a80ff0a1c7dc407980c24a6a03ac625298e1882025c02d24a9012602484d5009501ce0f08a06809b018407d82c9204a43b2025c07300ea023c007854700f2012c042804d00fe0f1c98a83570892058c2228095070e021c9f9808301162b7c4fe82ef07ee21ca045c91510a2027c400408383ce020a043c83b111e027c3fa4083801e0f1c9f98b6713fa0fdc48a407fa8e601361ab80850096026c0398075011e01242a5800f0a8e18ec1db804d0b36029c88a85b722ee50ec343821305320a4c041843f078e025404383a5268a43cc25e816f026203548e282d30bfe01fc22b83b101920ce4664825b19c5021e0418085009a4454025809b011e029c8bb943b00e601242a58a0d075a027425d9353010e02742a38085009a01cc041843f0096026c2db86870532023c053943b00ea0edc03c80d5001e02541e384fd05a6046c04580c91076027c44740c9952e2d9c1fe88248117200404587f4813b02140268083075a012c04d808f014e45dc8c581448107021402691150096026c04780a722ee151c2db8687053250ec0398075076e01e4024854b001e0e1c162844b096e037457d8083028e021e9ca810d0bfd0216025809b010a01e403980750092121c0078a3d06ae0edc21e843b086e02540278087042e219c44188a711621fdc2c1807705dd021e21b843b087a013c007809507e61024202808710ca222c3fa8897111a2be4021857507b231d2043c04f001e02549f98087009e003c04a886f0fe64f3c04980c907323352043d3f3010e240409187fe810f2be4a4583930722078c5f1404b810a01e403980750092003c0258a3d06ae0edc21e8437012a013c0438409081a0272043c43b087a013c043821710ce22c44528575099d021e21b843b087a013c0078095080e49ac043886511160b5c3fa4087809e003c04a93f3019a021c43d886f0fe621c49e7839900ee07ea043c2ef15be021a066c04f001e025411c80870246022e2c1880a810f152c2a3890305ae2002025c04b010e0136042807900e601d40478049001e0d5c1db804d087e110c02780c103de085c433404d801e022c06280c128d2013414b80db01ae0cbc0668865039e062a066c00f078e0334439892b122a160c56f82ee819b0334438891d124616740c540cda7e603340a6858316ce24341ed8af8819b2b7c2e2408b801e)) (q (ReplayFast.packedGroup 6 0x48430586811caa39143f581df04f201ca038c0490a02003c0248273067e1b5c47788f505b21354064835700e2228c05280e90d161a3c3098345068e04041da88ed0882110c21f81c90619040617f8d9881d313541ab85470b764e84222886d02c609a41c388eb0c2e2fda038c00f0dae23bc024821722ee16bca0b832f0b3623e4309937f00e223ec17387fc81930b6426a804904e623d4477800f067e1b5c294854b0a8e23fc17a831d042e50ec8bb83250b3616dc46880c90fc61fa489986f90296047c0a18461020229bc087810d0ce222ec41093db01d10326024827311ea028c2a5867f226a18f430182850c0e23f436988fb019211820a5c11528760c74024827301aa08a404f814b0ffa20841d7813102d90b66007804904e60cfc36b854b08c6047c09782d9064a0bd216cc341009209cc47788f30a96118c47a8547071602bc1bb88eb067e047c09782ad001e1b5c30a88fb05b2085ca1d8bd526aa47242cd87fd11f20b9e436809f04d215cca0942d9809209cc47788f30a96118c47a8547071602bc1bb88eb09be0464451820705b20b9c2dd4341867e152c231811f025e0ab4007804904e61b5c5c3829306560bd219fc183009209cc19c88f5067e2f4c47f88ef0a96151c0948127071623cc31288d1015e182c1a48341263a42f21a4cd3d07ee3bea1a0d02d09e2427a19fc54b030604a423142d9809209cc10282d8864b151c10b943b22ee4d542db42f5809209cc4778547114616fc89e80a505b334ec6cc902d1b6d09ae28088f48293052446841e9a3aa471a08fc1190092140c0518273001e047c47a86d703d209ac27984f11cfe0acc6c9426b84d613bc6d281751d1d09ae6cd81751d1107a602482730a0623d408c80a303d23c047188d3f01fe1f820f4c1e91a6e0acc71241e989da3b3c71187e11a69047e08c80a300920b2416590ab12f238c469f80ff2252009c16241198092140c05182730da623d41649286814701242a5800f0a8e0b64135811f03fa028c08c81e9078e16ec220826386ae14c427f41e9823e028c08c826b05b201242a5800f1bca13fc29882fa814709ac16c80490a9613fc05181578a620c0a051c0a30a9609ac024811f03fa13fc22f82d9077e09cc00783c7018607a4047844311d623bc479835706ee4e3423b81568147047c0fe826b05b2003c13183bd05ea028c06142f585b209ac13183bd023e07f42a381190b7609c622093ee84c7152c135804909fe047c16c82f5001e0f1c17684050231047e16c804904e6003c131811f04e20f1c19284d31bb2482c1a0432584c60124139811f001e0b6413883c7171223ac47d83251bb20d5c905844103ea23e44448571067e3cda192c54704e209ac08f800f05b20f1c5c48387009213fc1398263114612942539417052a23fc46886071db63ea480584331cce018401d80f5109509c6024827304c609ac08f84ff08ae23c424388a305b20fcc6f29279147a0d5447688ff11d60d5c8f3835f0946134c7cc8fed1ff646dc47d411f809209cc13188a304d60b642a58271023e0d5427f853506ad047e138811f05b2003c1e383a906490d060fa8889067e2a5479c433f83ca078c671432584c6012413988ef11e609c408f88eb06ee3cc4190c5631fd90bde0fa888884e30124139826311e6228c13582d90a96003c2a388fb04e249e48f985af09fe0f1c1c588ef11f2117c04788eb06ee15c48014271809209cc13188f3114609ac16c83210a96151c30f83ab1db61f5c38a90dd04e20d5427f835708be4e0c8708ffb11d64c4480542719f523cfc4798547071623bc8058379271d098e192832283d301242a3826b09fe152c22f945105ee0c8c16c83bd011e098c6ec920b067e2ecc5ba81f503d24eaa131c0490a8e152c22f945105ee4e3423b827104c64d0219fc0491bb2482c5d98b7503ea4cfa135c321009209cc13588f5059e0124139826b11ea0c8c16c800f07920f2c1908eb9069e225453f894f0c7e25449a49279069a22bc20982051a5d09ae024827306420b641a08349067e0cec00783c907960d4413581fd24f223fc31e88fd14fe22246f384f10fae3cd47cf871521ba064c8f0426b86a20b6419d800f07960c840248273114609ac2788f9f040e081480d84131ae109ae1a8804904e6228c16c833b1d7208141038d2f04d63b5a1a8c2d9001e0f241e5832100920c8c3218641059e3ae41a78351269249e41a684131a5e081445a8a7f11050d46024896114fe22721a7c04903c607945ba91b117650d361a080490a96151c345834b89c2495a1a4c00f079601242a58547077e46441c48119042e4f8c45788a324ae190c34588b68683003c16c84d5240d0cfe16c833b064201241398ecd05ee400427888f48677152c007935108c50ce602485008667158c7f743258aae0c841678ed285b34bc4190804904e63b2c7f785012059098e1918321059e098c16c4323809242aa131c2631db1055e138804904e60bdc0ab88ba864301247a0855720510c7e01d839914c2012a187c20910950a8e151884a846701940ed42158c3e494c31241f3846608541a181f2860f12d40974305859a093a181c40706ad0bfe10482071abd0bf60ba828301150bee1e3840506ad08ee2a1946b047617ea17cc35709a6136422e42f785ee0b24167900c85ef3b341658ef48477) (q (ReplayFast.packedGroup 6 0x1c5438c88a303ee444c2ae8557016a169c12787fd04ae2952052c09f014a03260938100814b09dc1f980a1009209cc04f88f300e2026c051854b001e151c36b8525014a1a3c47f831d01aa1bd437c87810fd228fc3019257226a1384181926b0672266408c88f5015e081c3d9803b14c6131407f849e814b0124139809f11e6003c36b8525014201c404d854b0a8e0c241a2834706560c9c0be88ff11460a9405f86f90fd2032414a80a525c2118c47a886d021a136c26f84e1027204d41c491b9017504360388049060649ac08c80af01be081c24885d91dfa13cc84e40c991fe23cc2928603226a167c8a688f881430124139809f11e601c4051854b001e151c08a80a10506234414a91d50192040407482ad07e60ce44cc9257052223d4270875106860c9c7ea926b114602fc057820701a6124c0f8816f1a064274444882100fa1e12080c2950a96151ca1083290c3e0aec14840e9801e040406240c98092003c06480e924310406193829681d3045402482730146028414188d1052a027c038854b0a8e0d2c18140c9822a012413980a301420a0c4688295013e01c42a5854708be032418184d924ad03262a5846300e2003c08040a1822a027c038854b001e0284064846301d204061e38afd08860292074c54b022a0284064815700e10326038809f009209cc47983bf0a96151c19e80c906960d5a050c049013e152c4cc8118813f0124139809f114601c48f988ff09aa0d5c05088ef01d2112406d88f9038e16740c5886c81d30284038800f15fa04a406040a189aa0d5c210804904e6027c45191f311fe1a54038809b001e0c0c51e843d087610dc245850111d61ff447c88ed0dae23d40c682310a0e0c742958077154e1f4c26686c911f61bc415d80d502f60ff441084c9022a070c478407791da01bc03b915f03e6222204fc07103fa027c5418260813f07f403884d5013e09eca0383570662028204fc04904e623440fe80710146003c14181a5013e21b409482b725c202fa06fc04901be081c86684f31e25037e10390ac8143012413988ff03fa01c4050850111ea3afc89e859f11de10ec47c40a1801e0bb420384430185027e103877c80e301c42a380a117a62e9c0c1812928ca027c074841f087616e204fc0a117a6152c03881830252151c41c8625174e027c08080df06ae139477485631d69037e02e8049001e10e421b9161080a138c06f8ec51d92043c97a8ec681bf012413982051146229445383610589028606f80a1013e01c405180490a96151c10b927906aa16c41ab84d509be138430f8b8703d2053447282d511c6234c2b88f0881bf028404f807100920404088804904e6228c2ea8205087a029419d88f506ae3b0426a84db01bd040604f8071014601241398d3f1a5a0b2c45182071a7610140528357067623d426a84db1a6e037e479844f11e1028604f8071009209cc2a5800f0672028408686d711ea228c0c4851f0632040469a8d3f02f634b457484ed09ce1bc410393631a76266406f80e9147a34cc210843d087623ac39f87fd11f20e5c1ca9412820302840248273021a01c408085d4821b027c0864111858a158c85540a1813e0434050410f81460124943410d80924acc16240df881203a2050c2170b3601c42d8804924f250ec19c8273001e1b5c47a88ff11f2147c18e80a1021a0f34283842d01be04043fe812d21fa18f43d688fd0eca19cc1ef806f22bd04360248273021a01c2050c04904e601c400786d701420436476843701d10286024827300e2040405087fc820310f407440a1809209cca1d821700e216c447c80df067223d4283851f0b36027c2a580a10a6226649b28a3d11d61f1c1c7839b1de1037e02485790afe19cc47e40a1809209cc19c8b1711e9027e03880a3009209cc2a582c9013e0ce407488f5087a10e421b88eb11da02841fe882101be1754a1d816d021a11849bb88f081bf012413980a30592027c038833911ea03a421e843b11f210dc47680a10202166c00786d70a3e0ff441085070ffa08c434d818d0842152c06f8889060205b40b7810d00de11844788aa71fd2119c9b141018ffa012410b88a30baa023408083d307a213cc9328d68814301c404f80e90876151c5e98ba7030616e40949465083d027e05182c9009209cc038854b013e14c41ab843911d60cec6f288ed080a0d54050409f81460b2407d8071009209cc2a5854709fe032447a83570982135426d84df09c223cc47888eb071223ec227841d0b36043c1fe882126ea027c2ff85ef1b4242ec8298fd106ce4a82087c0a3059201241398bd3030620e447f8115029103a62a383570832135408840cb8ac60b12064c049001e13fc8b040a191460d84046409f9176210c0a988c680e301c405182c9014601c402482cb215601ce2ab8f0a80e30124139800f11de01c41e383cb00e6228c05080a507c60f8404f82f6814b01242a58262813f07742a3838b001e0f1c1f1844307c210fc04f826681434fbc26a8dd907c6110c0fa87fd1112027e05080ca80e7003c03883cb078e012413988ef0a8e085ca1d94591112027c2db827100e5027e007804904e62e9c36b854b065e13fc9bf85310ffa482c6ec809f019501ce024827311e6003c0388ba70dae0624a1d94591112085c2cd80a30a96151c47f83250d2a0c744688625025e) (ReplayFast.packedGroup 6 0x17042dd84130a96011c04f80e306ae4c1419c846102320a0c47a869b11e21a24301800f018e063421a936102ce12b44794043808e01dc04f8689009209cc04b88d100e2028c2a5800f0b6a16bc10788f90d36029419b82bb05b60b7405d84e101aa02c41ab87fd031a02f40e4886d053e1acc13f80430aea23ac21f83c70672118c08c404381460124139809711a201dc038820f008e027c344854b014a0cdc15d82db05ba16bc47c869b0176035405887fd031a026c2cd81c910da13841ab90f728261eb43d780430d9e070447587d3087e01bc0f1915f05ed02f6024827300e202ec05887fd008e01dc04f854b012e1a24052833709c20d5c06a85b511de23cc29085af11f2109c2cd809b0ed60db4308856c817701241398077013e16d447780a511e61484023854b012e1a2419b88d10b3601c404d800f0dae0c54090817d0dee1dac30888eb09ba51a41ab40a5809209cc03b809f0b6a23bc2d788f9084e1a6c023809711a2180c2cd80710136003c30988fb0542029436b80c1031214a418a823d11d6474426687b70f821d9c37886bd07fe05ec1d984e904d50296023809f00ee1a24a03409f809209cc04b804700ee01c42a5854711fe189405288a30422501c04b854b008e151c310862509a601dc038800f013d025e023860300ee166c038809b009209cc00780bb066a025c47d80c915022a0c47f86d7014a14ac4519135042202f204bc047009209cc30a809711fd032605d804700ee0124139854b0a8e189c30f80c924f216b4451822511f1032602380770a8e152c313861f0d1202ec038804904e6003c06481010522031415585af10da08bc47c40c9809209cc477804700ee151c2a586270c3e23cc26380bb0c06166c038809b001e045414680c911d6036406a946928c5036610f88a30442072443640d580ee01c402482730b5e02c447c82310ff902ee0cd80ba819314841bb86110f06128205dc04904e6011c06488ff0c2a23ec54088f3098e01c403b89f50d12152c00782ad0522035407180bf06ae4b8429884db09be04e409a8111017621b206ac0470c0601dc2cd8071009209cc00785b50b5e23bc06088f925c2109c4368a330ae6260a064c0470c0601dc2cd807101360124139854b001e151c33b80a51146084404b861f15061b5c295831d226a02f63f486f901aa04545e14097808e186433b807700e201242a5800f0a8e025c231845f0a02136418183c706ae11042db409780e201dc4fa804904e623cc33b800f0a8e13fc47a8971015e13841ab840d012e0604477844506ee23aa052c67700ee01c40fe80e306ae13841ab80470a96151c26a861e808f01dc03880a3009209cc2a58547008e477c47f80a51146038c2df831b06ae104c05984c106721ff447a818d044602f44688a83269623cc4cc829b05760aa47ea88fb0756043445d40bd809209cc02391df11fe01dc2a380a50b7e01c4209833911ea147445180b30ffa088c0c680e306ae130418d85b90d2a166c05180bd050a09e40d2913510da1f943f5948704861ae450388fb0c5609640e482b1117502f60248273008e477c47f80770a8e02942df807108260ce447a851d114602cc3fe822301c6166c04d81710232181c17c88fa814b011c237804904e6011c03880bd11de02c48ef88ff00ee166c04d800f11a22bf4052835709be23ac06488f30d02288430840c98252011a052c04904e6011c8ef88ff062e01c405e88ef01621ff4214818d00ee151c2db859b001e111422088eb078e23b419c88f50a0e051409488f2808f0124139804711fe505c0248273008e23fc00786d700ee01c405188a3018a02fc15284130b5a462419c8bcb0d1a23e447a88d1068a089428f80a1027a13541eb40a1809209cc46888a3063201dc2cd8071013605f437b8721041a0694970886c808f012413980710cee011c05088d1052a02941528357019223cc27083aa81930124139812b11a102960248273008e0284468829502562e1a050c00f009209cc33b807700e2151c305860711e623ec269809f812e0d5a023c00f009209cc36b831d0a5601dc2cd80710136028c89a87e90df203540bd811501ee0a544688283023a0f5c79584d500c209ec08b81fd008e212c4368191032a2b4a03bc071009209cc04f88f3014201dc052868b11fe032407488d1025e5232064c04904e6029434588ff013e23cc06483ab0c160aec9a588d081930294024868b00ee09cc4778071019205fc23988ff227a167406c88f881930294024868b04e601dc47780a11d360614196913c816b067c0d0945e814b01dc04f80710a96151c0528625019203a2052c049001e1a3c8f994ce80ef027c03880490a96151c052807724ae189493c868f06620a94a494077809209cc04f88f3014a234434588ff0c16148c34a810f016a01c404d93e311d61314270830306ae0ce406f8421087a10ec21b88f511461ff447c88ed00ee06341188507154d043e0248309062e1a3c47f40b5809209cc05288fb013e23cc46886090542131c03880a3016a04bc05e80b311461ff40c6810f01be088c0868303022222ea06fc09f009209cc2a583391332046406f88f48223136c09a91b8821f3cac1038f8e821b1a6412e8257155502d60248273013e23cc05288d10c120a841f980a1014605347228e551d363a7c07d91eb040e))))) (q (q (q (ReplayFast.packedGroup 6 0xac06f84f90bce047c1ad8165052e014a0f2c2830275014e0f0802b197e014c7a141e180563cbc01592ec836f156c7c2418da6023d0a08fc033006e351c3d58d16823b15547a340df80560a3406f8f46802b00545e440df851a00ac8f64069823e179c03481e7023a06440c6402b8056037a052d23707f60794103803300ba48dc17b8b5304261a9493680a503c20c543d081b70d86466452a80a881f303fc07c8e34851b0a3417a80d885ef017401982050d890bd614680de85e7017418742f193ca3dea14dc29b0aaa4ada176d2a31c6d0b9e0b2897f005a30c216ecf430cb238e2146c12705190b6e71f85531c850b666a982a98aa63532146c09f05190a6e53a8f4a851b0a6c14680fb00560d6c16482a905aa091416882d905b608ac7a642db804208ac66542d9807643641fd871521d243740fb8a2706d24c247a442d59a8a008464142a9851a0b240158055053600ec07d918526de05943a7871b0e56498c1288277055235146a88d5505aa3532154c03b26de0aa216ad139090e47a2168cf510042333a15dcf4d0aaa3df215bd2dd1ea10ac69628d448537027c14d42ab81f60184164896c85370a34015829b1e8632fc0299251055e0aac156c1311c6d0aae14590e31e99014e0158d4505163d3407d80530e36498a14dc28d0056196414d80a700422f5c0988ca085531c6c5de429b80560a3407d829b05420a94029871b263d0a966a3828b1aa10a86660828b19950a6e0158055051a03ec1ad82c9040e25fc4258033052e178c6aa405580aa016c64142978aaa0434148d3391eb10a36015948284f7157c7af42718ab6353a135cf490aa63d3a134c563041908f62ab823c84cf155c7f942638aae39ba130c027243d0966013801905bd00ae04f802a84af155467042478ac61574833423d8ac63fca118c55b1be9089607a8e5c805700ac2b18230805708f4015803b044a158c12380fb28e23fc2123c1e300aa007c358871b17421de47f88ff709f225c2061c1fd0185089611e806b005600ec00f805501fa4614112936f0e360d6c2b182430aae078c5d0822b20b5090e2ab905e847b158c10685630486018411e8cdd19da03ec12282c909f233d438f94b3050612cc652423d8aae08f407d8ff28487158c07e8061046208f6102801f0aae078c0298ff30e362052118c55719dd08be013803b037248841c994288453159405c42258922282a111c49127d504762b4811c8443158c10fc5570aba4162106c5571b0107a62ab905a838701849b7870726d900ae04f802a827f158c2b08d868057062c015813f03d20a2c2ab81c3005a105a0e1c06126de1c1c38d81c326da10ba0f4c027055d070e0dc8f7f03d22f8a09fc18b0056083403590cf0822278c27181c306ae0e9c1c2813f090e12ac1f882b50aae0884030821e8443009c00f8cee843f4fac01b929d1cdd083e2ae8da6841b00ac07e85630aae33bc6c0801f0419060600f8180841b078c91b41f58376084a0f9c563206d07c601b8e6883d3078c5d041df8e364db40c9912e838339ec0e08d1e838f00cc91b8193042500ae015819a838710441d28443070a442c0948afc8383016c93641bfa16225fc85a41ad8aae405a0cdc557032b158c82741798aae413a015c179031600ac67d8383171500ae015856702f72e2c0bd84a31bb1063627c91d323620bc2015c4f90a861eac4f1856714de0634930819100a22e2c1c0835703360e0c1e2844323b200ac5ed8194833703ec07780f51b79065635290dd0ac602340df81ac8323150c27c9207031b128c22d418b8ac6155c81b4185a06e3fb481d92471cd106062b18cea82ff06e451892fe82f7179c27c91bb05e505e60bc811f29762f140bd817d8aae36720bdc11d06b604342ef8557216a405c8598285259a03ec88d8a4282f30d6c05d811f02f20a2c2b090b682f30d6c05d856120fd0506105814082e311ec15a415794de055ca08416f850a05e20b6c06502cf081c0b0416381fe03dc7124157890e0b420a6ce270aa638b206ac5e701a9052e276898881bf158c06f41498d262adc4c440b9a1ba43a4341803b2262478413b81fd227202e42df414581fe03cc6e34143840e019442b400f801e274a09ec00f228504d6007913a81cb003c072412d801e4c82095c00f14a5049e0078b7e823f003c99b411d801e455a08cc00f2379044600790f0821f003c4e74013801e004a086c00f0a9d040607f84910c1a1db45cf40e9832e28ba071c7990e05032695980c881bf155c77040d9a5623a9206ac4b128a5032677085571d49031601982468183156c76a40bd88ca0ad205dc00f22e902ce1fd820b012502c677b8edc814b00cc89240a3a1b60fd43a440a186ae4d941d28b30813f003c9b940978aca1a0c59b84d9042901de509919480e3155c82140498596447a023c5631ff1010e27182cb0439003e00785570085003e191800e8087003c051804905920b2c785400f80e20124139854b001e01dc0238097013e1a2402180e306ae028447c85ad018a508425684e1066d02860248273008e151c2a5809700ee01c402180e306ae4c1447888d111460c4c301809b0146003c2e082250b76104c19c88f508c2046414181a510da02943fe80b30dae147c0be80a10dea0aec15886b911f64e5c45d40a5809209cc04b88d1014601dc03885470086) (ReplayFast.packedGroup 6 0x68e01680650d621c6c38381b903c606940ec8249035d035e38987190dfa444c06b81a2834b078c0b440d78352035a0b4c6b1145e1bfc0b481a50345075601d81868377018c0d6c0fb030f1ac49b541858caa4a1432d409583ba02520bfc205050a067c30d41518aae0bd2095c5650d0607544cd411fa62a4b3c1e685c116c903568ad8ac12629015602a80c8808f158402340bd8b82466205cc3f525ed02ae006876125ed015602a8268812f0fd40a440878bce12c422f896f030e2b1a02ac055010e096202ac055012e0fdc0a940978056025c07d8332814b15842b190488127155c20b4055812e03ec043805506ba00ac05581b902fa02940c580b9012652ba05cc0d50ace02ce7fb8555204502ae1ae80ab01264eb2055c0ab01f6314407d93b5014902ae07d8c4a814b016c019820b07f20d4c38386c7220a02ac0a88b80812f058404380550056025c02d80330d4a4374360800d0e9e029411780b91fdd029602d80330172047a04bc05506ba02941908093012d02960439228812f016c0bf85572045024e2b3800e810f015411e808703ce06b401380a5026202f41fb80fb0bce024c0ba828303ae1b6c243845f282202cc04b905b248e41a2059d05f248e41b2049c3f71cde39d40dd812b090e1294059809306ae39c40fe81338d0615940999438825739bca08824a817b0fdc05e8262814b015411e808703ce06b401381310e2203ec01985e703c205d40eb818502560294a2a906a830b0a0c0c29037282213ec24389a683c339a4a2a8e748383158473941ad810e08f407d805b0066015405c8055047a021c0f3805b01f600cc35290dd0d56444c0fa8131035a158c0e0812b014a416c27d8e708383016c07d80330d4a4374a6084fb03c2422a0d6c0fb00b607040d641f580660a1496694ad0aba290c0dd81f5025602948618171217d07d68428171211103a635290dd050a03a4a5641e7810e08f40f38023004e00cc10282c904661c5486e83ed1c0502f607d80bc83af0fe40eb41e782c208f20f2c25b0da107861ae822b210d070602d80fb00661a9486e91970ec249745c081c109c646ea0d6c0330d4a4374936925d1d29058607d805b00660be205cc3f7029102962f389de81433a0c27d90a2810f08f401581e10142009c04340a183c208f407d805b0066015401586a5014202940fa813102c2159418080b882c303ec02d8205048a058474340a180b603ec01986a521ba179c1468131035a514c24384a3095e079405081e71d05078611e80550056078410780fb006602940fa82a304cd0c060dd8e81040a0582151c35d0455099e02d80fb00661a9486e8205048a0fb485341e180560784107c027004637fa0f0c23d01f6016c02a85e700560a340d69453048a056473b41ad80661a9486e856903ce00cc2b381f482fb4c3c7f7415f8aae00ac17a415380b600cc10280b705ee212c0a98988810b067c0d08ad280ab021402a8027041902f60ba9242810b021402a8019000200ac05e815f18d6081416482330e2a43741f68c7082bf02f404280550046009c54f8e010b0a04c473640bd810a01540138ff0810b015401580850179037e0cf81991471021604280df07ee13bc1028c4e81bf021400c8023004e001462d8dff05921c7c14180de810b009c0008fef07ee13bc0428ba51ff607843ac92f6817b05f405e805502be06b41ac822a835b06b40138005048a090a0d6c02704cd057e011802709de37f47f68205059201345de815f0e2e45220bec02b00aa009c01180191fde316c6ff80878262021c735411f8aae31b205ec055004e00ac05e80190046009c7f7904718b637fc87180df826239aa05ec1e9010b1e9c3ac90dd03320d4a02ac05502fa015405e811f0056015406f83f7007602120aad13904ee434c0fe94390b7e10ec20c40bd81f606b205bc205017a1b0c055814f02a202da05ec7150eb205545de4085840a021417b81530545015608f80550056084c2ab820f007602f202ac11f060201520f0cff706123fca02ac0fd00b600ac02a830300761a940f08565017206ec17a4309837608a2181c03b00b61a9436183fb041648fc93692d30d2602ac1118e8083eb07d485140558c760ccc18180fd0076016c352860d17520152181c5632095088e13b945680ab03f491887b50e561c1c02d803b0922088c2758054860303f4277914a823f0c0408f817c82ab055494f43018056047c95f8033040a02440d6413d86b204f205ec561023602f46d5411f84d2047c02d803326de1c1c2ae805b006608141f6809120410be61649276823f00ac0c582f90aae047c2b0856320b9047e019811e85f3016c019936f0e361c1c019820507da403c93191e5214605dc85242f58ac6410a146c03303ea41ca109c5571b29079e936900f259a429a0f0c557214506d62ab9072831b155c82e411f856a119408d40df8aae426a02ac285259a52b436e8b290c1e06d44c9402b81be50f406f94710055014e99d80211d4900ae029802b1d4a00ac958405380a6078406f85e709f200ac23182c901f60b54122871f05a20a0c2598ca1004238da029c1e100a600ec07d802b00aa059416480df0bce13e40158463023e35147a882050966058471b411f80761ac438d802b0aaa2ef46a6405383c203ec06f84f90056014c16a818d048a46ec168405383c2)) (q (ReplayFast.packedGroup 6 0x38e12f8f28811b373412e8de880df038c046806f158601bc046924101c500766f1801d19a5008e0118027004a377a037c0e300de03240468aa900b2075c18a8d4483af075c01287111bbd075e38880239ea2008c7034147a0be154c836408d80de0aa400780e3011a074409881d7004e3cfc78c8f3b028e38d20ebcf2f00aa3e620e8cd43004e35aa046c2a900de003c0718131011a0b5402c80c91aaa25fc6a8408d81c603240eb802700aa02347258fb507f207420ebc1d71ca61c4472241d78632075c3888f8e86333c9c0f6c3f903d90c5e78d801f19a50aa607182a9061901be117806e8627301c62380171bd90b8e6038c3b002e378a130c26115cd01be037831305c6038c09883151a8a008c6894315804e0094688431385c60c34071430f9dd608dc77442e381c601bc171830f026203241898ac324810c4e1028005000600041648a0503b609dc38d87010dc605cc0ae872f05d7138c1f982ea815b492c056821f19310c3e0988aa885c7038c154c0c901ae0aa40bfc17f004e006c61142a985521c447a8801918c50aa6013801b0e2230d20bfcf2f0032311a06bca4502fd01be06b82e301c6035c0e780c900de0014001830f1a8a350c6ab8d55004a0b342798b390e561c9c37191050f92056c085864707a20aa43c8430f81ae038c01380851ad50b566a080271ab5073e16a8027039d0c361868bed004e2fca186c01900363512086cec31d75035e071810d01ae38d40138e5685df001400082850332068438294ac81af035c176427da5c63d42086c10d01c609f41868f3b1e820bbc79f430d804e3fdc7fd8ffd05df0fe40f780c884fb043407180d704fa3e441fc81ed019109f600180c902ea0b34279808b22460a1c1fc8f8e82ff15f478d412589e60bba086c0e3024a04340bf80df1e5d05fe0bf82b31ea505fe159817f20dd0436092829501c6009c0868f411e7e0a240648273030605d416789e8821b009c2b38359021a0acc7ca408b82ea0b3404541258522159c1ac830d021a038c00281251ea241bc83682cb222e1cac37180c909e64af2092c567050e038c0028001019209cc0c182c502ea2ce44f48725179609f436a89f113de1814092430d81c6009c14a8f2d1e560b2c1438183019209cc0ba89e8811713cc04542e385c63472184c55f0aaa432217cd0dd25990bc607d8e20848f0fcc17a416185f24bac2a88ff482a73fe42a98ff281c7092c071805902a60ac20a3c3f9028e03220a9c24b048e038c02c80c902c23cec1fc8152848f003c07140ed81da373a007c567001d07e612381f881c708bc0714221942a088417840e381c60a469788ff30aae3cba071c0e304d20ac2071c24b0522038a181c0f11b710a462ab85551ea608dc7a840e385b6092c1ba83030ace0c2489b80e305210c2602f85e10ac6069418487ab09c6416c830814120bd0c260198e9503e603a2181c35905b604362f0810c81c73e0c1fc820b01c64b3216dc18d05b338442a9855f1e9106362b085630319070616d85630381011e0238f3c827f04fc16c43019cae03d476542d38aaa0b4a17cca2920410bd62798981059a1d7488987cb23c50abe1f993e4854715545f9428d8aaa155c6a24281a64a356a133cfb10aa23eca12ccfa10aaa3e62125d2d72745091696b82418aae3ec211ec2cb03fd05ee145817a8133090404c422f8bca5152034c44d00d1051607e814482c703ec0b1422b81fa0a0210fc02717ad003e1ae800e814f029c157411381fa044a0c4c1890df50246030809083eb006c91d41f381f603220eac1d51e3507967a9855b1f1507667a6821b1ea107562b08fb6837f159c93340ab80c603f405541bb8aaa3d0a0cac0591e8d047630689d880f3047402cc55700f2007c013805900aa06541ae812a832b009c82741098ac6417a03cc1090056155c11e80c900f203ec0ea410980b200ac2ab81092136179c11e805520e6065401b8e81096227d4a2a80c9214625fc85341958212155c015907300b2426c2f3823d28aa429c0b280c881072bac0414109847a042401d81bb019104260848557047a016402a80c9059215840dd802d006e06fc0ca85e708f20d5c0ec84b124d650441c283a518f107660988c66837f3a2c73d8e93025a29bc7378ca709c62a2a084c1d90aae08f402c8055005603241648561037e0d742f381091c1207d43d584e31516380a084c5e706ba0b2412d81f30f5612c4271917908ca04240ef41bfa0f642cc1ac80bb02ee15a40df41d980ca155c11e81e506ba076401b8e7b0192158474980bb02ee15a4748897f1d29076611e85570192019407d82c90d621c6c0ec821f04b6063c5728dbe843f019407d86b10e5648220f2c557047a016474581e51c1d07d60888c9a83bf158c095c11119dd039e277806305924c6c4fc8a5f0115016602c823d01af021406440598aae057c02c823d01fe01542b18cef00ca04b481b803b230a03a40ef87750ac2087c82f905b20ba0ad4335846513e61c2a02cc55702be016411e80ff01ae00ec358871b230a1d842b181e301ce2e840ec80e903fa416c15e812b20bd035e0af823d0aae016407f856303c640dc2b0835920ba02ec0bb856920b6417c103912f03be1c5406b90dd032e2cba0f3c4ef0191077e35286b121ba077a0f0c023131106be0dc801915c9069657281970da1) (q (ReplayFast.packedGroup 6 0x164120406d80da003c95c406d801e413c2ab8f46809f06547d7400f801e12c4027806d08224c5c86783850a86023c22f406d80da0534052406d80da03ac97d80eb009e003c258822f049601b44fa855f0aaa09bc184897f1e0d01b60758153009e003c11784b101d6051c4fa826f049601b4142897f1dd6081c04a40eb801e0ecc03680ea829b01b400780eb8a0226ba04cc0fb060901b6036809925f603aa09ec027004232ea075c09900da054a04cc06d009e003c258822f13ea032404c80eb027a053409680a6829b04f4027800f045e016425880c913ea0b9c184413d801e12c42f38131027247e2075c06d021902660ea805901c501b6027800f0962179c22f806d08ee0d5c9358385088a10fc97e81ef001e12c42f3845f08ee0d5c027926b070a111421f92fd02c2003c258804f06b204440328a9d0bce117c23b835724d60e141d2941117b627d4222843f25fa25bc0b9838d08ca138c11780eb0132156c78180fb05922efc1e98ad0813304f404c85511dc1026616485bd013104f68338ee312fe418a075c26701d61d1c1b940eb963a4b22071cf4d12fe3d42007c22f001d03062af8563199902ce0c6826a81330994677409580ca0b2c0d98b7114090236046825b01c5003e04c8e5f013215ac04a828b013205f404a8099001e096414482950392013c4fa813d08b24bec139826d058a295c7fe4099812a03040758099009e27d4243828b0ace10542f8825d050a053498d8acd03fa1c9453c85be813302640608309028d026607580f7018202cc027809513ea121c2b3841501320b241658f15058903ae08680c183920252059c00f0129026614180371456285c5314095812a397c04a80b3012a06c404c81530612030403092f88183081c01b8a710e0e030407586b08163019403080b081d7013c010812d04ad030607a92ee813306c404a80eb0182084c76d8ffb202a40cc8f580990e36009c0129105047637e2109c20714e21c0c38b8213261e081c53887030e2e1c1c8828065046608c4977803701ea47ac35880251bf508c60278a6f025a138c1dc8b7484270b1486c8eca8183081c02c8f3f00b203ac1448a710e0e1c0c86e87171e5e3ccc88280590bc200dc0278065149a08cc0ee82bd169a084c06080f50d4a0094118423b809e084e537812d09c60ee465e41b184b2025604a81b10ef9050e01681428363025496a8e5312fe084a04ac09504de11cc0758191006e06c414681d30aaa3c14709820f804a05920e9c25f20b506c601b80591e9a156c2aa8f05217e05940b880251c2506469688fb4812b025408690e30191043617281d4812b025408681d321c6037478b410d821a438c06e92ab1dd5043608682c916721c9c3e480eb00d2083c33c8b7281d7013c0758bc4812b02540e990e300b23ad204ac5e101ee0d64143824b006e438c103823f0362298c05d8703057a03ac38b8b4d012a02c2075c04f00d610441e3819115fa110c1ab84a308ee0e141d384dd01d628ec11d428d8a0229ba137c18d0575097e2ab8f4c847f08fc94c8ee0847f1554137423585a639bc2b18e3e842f4b7c1218f5084274bcc710420f9fbe3eea037c0fb059a01ba052d2c1014907be85090430aa241120f4cf5300423342052d0430aa64122037c03325d1013e027806f014a0a2c02a40a580de013c14580a50393178409e413b8ac607a2050d2d91ea50266167927e809f0a44050804f06ea04ec04c82a51f223c9c11782371f1d026615881c90132082c0f7822f046e3ad20f7c03301f60b345318285013e08bc16892a08133083c10980991c6608bc75080611e560b2c10481ef05d614fa109c021013e32ea107cf1b045e3a943888f5083933cb41178eb70e223e5a09dc13b047e158c7728fb5045e1c44835413b827609a20afc28d1b0104ee2b1815f0142013c0e48359045e004c162813b00a24ad438d87192226083c07d830f1d75083e9508a31049e30ec725825b039704c46f141c9813e037c18b415f809e158c0af40e181f603820bdc28525a5057e7dd822f1dd61c44837413b806203dc16282f281c30b2417940a180de02847b58f331e3e08bc15480c8814301bc199806f01420384109806f0ac60d647d68033045e004c064904b00a203ec07440e1804e00641078e6b0262316a050c04f00de02842b180f7209a3eb49508d7c8143097c013904701ba413204cc0f70062021e16582f2809f013c036c5e709f21eac0678b8b09462d1c20183c502f610fc221847b23b245fa034d2cb1f59013e1ac8013009e01b202ad2c31e89013e11782d500d2179c03780a1096203242988357009e021ca0880551f3a057c799405580aa3db41738f1e80ab01547e285531f91013e2588131026e0e940708385009e2e6c04c81c8814301bc03480a11abe01546a440a185aa01a4064806f063204ec2438a9d09c61c3402d80f500621ac43838175030608d410b81cb01420bfc4ea82c9244a312a18cce3b00aa393a11ac5e708be016c03780f500621ac438380a105fe276c1f9838509b60e941ab40a19f8e404c0508f6a827703d409d82351f960a1c7ce42d5845e0b5218ac01b18510b56034806f0192097c02c8f6b1e660aa64bf8f6c84bf3c7c0138fac846b01647b58f6d1c76082c11a425d9d0a154c7404125824a0322037c22f00dd075e7a6801b1861) (ReplayFast.packedGroup 6 0x7ee6a180f11a2103a67a08ea31e3247ac01d8bb681a33cb401d8214807f02e496180b900fa05cc01f83a101a2308c7518d431e320e4ca1a91ea81a30a740fd80d101f63a8460b8d2b01d23ab2068c08701a2212a01fc03f1e8200ac78c403f83f608540158c211d4200fc6a0417386ba05ca10acf2d05563ada109cddf1a220fec10d4175a7d205d475140b99e8a02e471b8f2f1e3603740158f5281d708e43978121140902e6075809f0172073609880ac829f121c11c40b9813e32fc02b8f2f01723c6c01d814e81d703ac089c09f014d03ae79780eb00c23a92075cc25005e3c6c103802b1ea60b2c425828f21dd02e607d8ea480fb0aec03e80a4813b35040888cba80fb01f405c8065013a0fd471b8b8d16ee3d4c23280b3056a088205cc07d01d602e412a40eb9c6e03ac75240b9813e4cd402b809d86ca4c3203ec0a500fa0fd4032822f019202e427787590eba1d8486e81f70dc21ad4089809d059227e417481c5844605720a9c05d00ae320a0a6c03507f61a4a03ec055052201f41178153029a00d409392c4829b027c0af814d0042049c6558c8305920fec95a871506d21cc20afc06102bd054e04f822f1e5e3a9465f81530262492a0a9c2c900c23c6c01d896c829b00f435486a50aaa1c5c3cd90dd25ae00ac103912f029a4db42d2884b05c20c2c13c8227059607145ac873c829f00ac10388571ea501f603e8f4d1ee6075c0a78c31005e054a0d8c36b0235054e758806f80de046a0a7c07d1ed601f461881d71ee63cec7588f4d072600bc07f91870e9e489c7c7855f1f1a17743ba80610d560b24793802b1f2213c40a9407d80fa053c0648065039a30ac61181b11841073600d83f5005e07d405580fb1e6906fe1fa806517260d84887414f80fa0fd47a38c25005e032405c80ab0eb243a486e837b00824db478d40eb9e5e438c78d407d81d63d147b28c29019202c4017801b26de1c6c78f807d1e6503ae09381bf053a08541098c2b1a960a64755839307f60824513914701d61d2c0a781cc842708540df822f0426308c5f68c1705920fec07092b506d22652117c0fd01fe3a8a109c01b053a084a10ac1bf184a35147528f2f007f08241fd80e105924ad438a90e90d8600fa109c6a90e2e084c7518f19005647ac7a042138d521c5c96b802b040e498c75b83a1109505ce035801281f303e479a80f71c7903ce0b98f3501e6373a106ca1b1e8d05866a08d571906081c165816083df3cbc7a980871a89078627181d5896652ca04ec06507ea2d0478c803b040e4fb40a6936d23d644bc88085a905820b1c14f822722d20272054c4ed03fd00fe1bd803f0151074e01a80391a2d072601a803b1a8106fe01a802f17d906ee7b782371ed906c616484ef27d905ee00b817a832b015c6614183971e03220bec0171bc105d607d817482f70244425817581e237120b9c0f101fe375a0b0c0571095057e02b8caa82a7197c4dd414d840e434a0a3c03b247905066ec82fa820f044466040eb87f6016c5c940c783763d62061c3f3018e030a074c3fb04160c7a071c563048609141d9804f00da03fc16f802d00ca025203bc0771311025617780e8811f00cc357931281170d641ba855f052e178c7c9407f850a287a027c04f019101c6166915c809f01c40278f45009e4b0a038c563009e01c203ed2631ed501e603c80591ee1013e148806d009e01fc2cd89f5090e01f4096865913ea121c3ea87750e5a1dbc3ad84ef07724b5c2b18ca1159a49ec667407d8faa1dbc38b86df09de03ec04d8063141e4e8c045805905921de40ad807d025a32fa045ca110faa1dd4396876f0f9213bc07d806305ae0b144ff864913721b7413f82830a4e4a4203fc06d00fe022c2b492d70ac6155496f897f1ef9022e93386b525ae158c2aa92631ef901fe036807f0ad2074c9d180e312fe090a03fc2c924ce1ad43968779180a074c0ce92631e3501be1b58122809f0a4403f804f00c603ec04584ef0cb201bc2b4808f059a499c372872d02ba09440b98277060e4c32047c65909de018c2b18f2d1c8e355c09880331bc2446439b877480df013c03f808b011e158c158837100c64b5c03792de811f01fc02785631e5a3e5c3888d56811703ec031800f0ac63f547908d4b1ef2022c0198e3d0e223ddc53b813107e6375c012898880ff003c027850322c60a4407580fd00c601fc7a98d451e360b340458e37011e3d442b48a770262499c1f98dd10e5a465c548810723e1023e16680fd02821b747a6872d037d01fe075807f02be15a407e92670dca1cb416b82cd01324af488b825b04c629dc09884b507e638142ee82f480ff0834075808f0ace018c933872d00fe0b5c04c825b0262381c04a8de280ff060c14a826300fe05d44f540eb80c6003c82b8f471afe3fc47d780fb0066025482a808b1cda29dc09883f303c23802045c0630506022a04ac2ef00dd023e16b81d30aae417c6c083f90ebd013e04a804f011e497c2f1856906b203ac25a942501760852075c2910cb24c3204ac08f0ad20d6404a404f801e013c052d1ed1e8d013e0078563009d023e03680a501d6159c047835901764b1a075c06d0ac6023a052c06d011e158c14880fd25ae155496f83711efa05ec6a6408f85220d640478567012b02ec059408f811e3d446a28f4d0f4e1d6417c8f1a811f)))) (q (q (ReplayFast.packedGroup 6 0x60a084c0ff00be0fdc01a81e7295626247a8836f06d21ba2082c0e5020a000416c86830212138c993829a82131a0c2b2805f07ee0ecc1ba83bb13a21d6424390dd02a9041614883f70142081495440e581ca00ac02a40e581ca0a440dd810901fe00d408291b11476138c1f994ab056d041602e8105011e0ada082c1e9046e0b42072c0550002039416c405b80b60bf2040c00f020a000478e8f430002003c05d810f1ec600ac7aa8f31010209ea087c00f089a043c7b0855f1ebe504479884b3056603b2087c00f046e3cc2082c135020904260fc823703c9041614882b717b21c4406440f3801e3d0a076ce3d001e38e2075c49b137e2ce2074c2c902b6094c12740e180c206b2066c6e12226033206cc6b116c21cac3d840cd8c5203fc16684f1136a071412840819eba02ec0408a6e817b0fe4104805d023e077406691ab0e2a0f340fb80bd25f9034616e8f5680ef007c03b40cf804e007c67b40c180023d7205dc0171eb902e60008f54816f13bc07f82b508ca2a3422983cd0ede4a4c98a40b3836a3d52051c06101f62edc3bc407780ae2edc03b409d80023d0a04cc0011ead021e043818c811b062c063408786b6043a03ec557021101de02b871c80e3155c2b1805719dd01361fc8033015500fe0328194802f166c00b4029805a01da00bc029013a0134027803f002d01b60168037181901360268f3518460c4c7518f19005a48940e1404d802e0274036804d019201c42b482b712fe2f62038c2c906b2499c35a872d24c6301405d808c809b015401fc02b17b100a60008028802f000400b8029801e031a00bc291013a03640508029002e013c07980a5007e027c580846d00e20134641403f9ba201346a24029813a005c1df804e802f03cc03e80171e6a373c7a08c230626350c751802900b613c4006877522323cba00bc07d007e375c6158d4b1d56005c043403f80fa03cc01f809909e202cc0308261014602dc0068775223207ba05bc029005a3502059cc01009a2fb2051c0871a2102666958c171b8a0e8414e8209005205ea01fcc37007e3adc6ab80878052038203ec0a100fa3cd461183131d460e8404b8f1880fb027403680a101320324166826101e60004043807c81330efc04e407d80fa30a404b8f1e809b13c496d82090e361c6402687732226114c0828098813b00040634097840e00b415c408782d6021c0a192231849021e6e6846d1e3501f67aa8dd5009e005c6144053a6323d4a01fc17d186d00962b78f4880030aec03e803f000200940e980870562025c02992ed01022a74243836f1469014e03e803f000200940e980870562025c03283f500a6052204bc2090bce3cbc0408a9d090e08e405182bd0cee1972043c001004a074c01f82b10412021c71a81251e81021e1fa8065010e082404b82cb03661a741b0871521d250da04bc1531c8d021e1048e371e5e3d4c04e82cb01d5009603e803f000204540128087258a032497680810592053c54e40878c7601941fa844d1e5e351401a820901022a74243823922021a9c86d80a306220b24283874b09ea48d2040c4e303fe00be16480c8804b00fc000807d03920fd4059802503aa138c94f875921d20dec1b48080804b00bc04081310049020601781c9010206fa017c11507ea00bc0ea84e3253e1d64874922117da30dc11e8c22805f00bc0bf80d7061a006c61b8237186900be0e4806507ea06fc017808702ae04fc10486b70191021e0fd80870412025a017c0651aae3d047cb8f2d016e05ba012c025158600bc6f040b39e5e3d4c6a282cb03b207840ff409798463cfc4b49220810f03c4017c2cb0425000601f807d005e02cc1ae811100ca02e4043800100ca033c04b4087817202cc1ae811100ca0fd471b8039010e0522059c14706ba044403280b9016603040df400180020306056802102ae0302067c039254502e606480e901f638d2029c05302ae4bec07b81c080a7014c07b8302816738dc7978f5301ba3c6a04ece3701ee3cba029c0ed1c69011e08880a6805f014c01f806500fa0d7401781110166011c78c8cbd0076008404b8081826205d2023c35d0222032404d82c90102011c79582d1019d020616483f507660d744bf809d0ab60f4c792808103ba157c794931503d64b3a059c07d06ba0444029803f07ea03240598f41254a3c62059c0c907ea02cc35b8555040102ce0f480d0808f0754271855527da3c8a017c053007e01f406480650166308c01781f502ea055c02340b380ca03ec0fa933080a700fc03e8053000201941ae801300ce021e05681570165014e79780c9019e3c6a01fc0b9258600fc05c807d010e049c0108121287a2bec02981cf197a21146504121824e00140018001029a0fec10492a302a60e8411c872f247204845028ea282a73adc4228f40829b345c6ab81d101ba350207ac0dd0521021e01f80b900fa049c0e9829d010e08545c5848701ea03a40a685b30722353207ace351c36038468b40878742021c07482f32589021e71a8e1b1a2e03ec04340e981ea03dc751403f817200fc00d802501d230a40988dd481d34ccc04f81cc819f00ec155403f807e4b0c05c403f807e02e4093807d013e04c40e4815302ea033c10a80e9010e0582067c1530bce13e40678b8b03aa121c0c284850cd6053413842159e823adc6ab803501c1) (ReplayFast.packedGroup 6 0x2624349848709c6118a063c0fd020902fe0b3829081731c7c14840b782ca0a42057c159052100c60198030813725fc1484099959a0a42047c09b0009013602682908107020c0c78ae4810701840414089801e045a01ac085006901e601d809480eb031c18040639e42003c78e40559e3601dc669405382a20152008c0110221008e009801184960a44008835d06b20d6c28180c904e60b2447b8fcd015e458c013803b01c100461ae807900b2032c1ac801106b6032402982770046039c05c402380ea04e4011805304ee0d6c06480ff01620b2450281fd02660d5a029c35b0192016401180cb00ea0d64008805300c612b409480da80c7016431d8001017203c4080855f016e3d7a029c1312272014a011c0cb01a601d41ae835906b604c409b8139011e026425b802300c6016407b8f551eda124414288dc80c7018c1ae835b2576018c1ad80c9017e383485780891ed902fe1ad835d0a060d6414288dd11c21244057406386ba0d641ad8f45206a410482580590922140c7f4894080470d74072835b01920d6403180bf01a2477c2818fe91282254c470860b004651e482a80d520dd03461ae83590c7601640808f511e8e0b24277821c817f03241ae8359017e01640688f571eee375c01d820e81a30d64008801701ce0a147b040bf86b603241ae83590a06158c7ea88e1050a3d8400b8f7681330d741ac84b7025d023e08f829280eb0d741ac8075097e0a54047809925aa52fc1ae835906b602fc805909920ee0a0c276850311c102fe24988dd050615aa04cc35d00ea0a541ac84bf013202fc06894c11c71034624885d311b902fe1ae94b881330d741ac828911ba126c24a94bc811f01d41ae835b0226016407c80c9013244740fe829101620b245028a69011d0266064805902260d741ac8291017e000416e8098817f034c1ae854900220d6c1088687017e2bdc916407581a201d4065c0050226032a03ac35d0a920d64008854501a6447405f811f284201d2065c35b06ba140c06482730196048447b40d186ba03440b180c904560892090c35d06b62bca068c1fd06ba0d641ad80c9052202c416481db0e2a1c6c090805901a2016486e835d0a920d642a290d3000209dc341807482430d6c064835d06b2140c13988f71f9a458c05780272465047e0088327065202fa08ec2a317ed044e02c8004820f0b244b340f79f8601647b240f180b23d6c31d8551023d03167a9828b000a520c0278c37001e3de407f8f6f00ca27d424380c5003603c2062c28b005a03140278c36818b03dc145804f018903de016828b009e31bc07b8c5724f6038a080cf4300b240fa03fc027020d010e12585670aca085c03f8b5d0ac6155495c804302263d9a021c563000a4ae42aa856716ba00ac4b8829100863e0a03fc24b0442159410b8121020201640cd855720c201fc0a8829101fe08dc16582ef01b2360410c807080ff01642ab90610ace52242b28217092201fc14841018ace092ca4482210aca085c16d8f491e8e12440928101056a119408e829082033d142b394890aca085c7a48f5302020a42092c24b000a3d1c01589710522010c7a941218496159c01d808c823f3d6402c908c822f4c8c7d5403580c2061a018c0350062393208ac28b20b5041e0028021020d044e00b80c8821f044410f410b81be071a078cfd5232903b603280f081b70d5c06d811681bb00ec01b80ec8187319460880dd18c1012e0328ad6808b00ec35290dd00761a943608399037a2f2402580c3008904261ae8110820b13bc0ae4103807607c207bc02d006e3052078c05719f103be863813521950036358871b001a1f3c16584ed055e052a075c06100ae32ba072c14501c903a6142916a81cb039407880ef1da103966f880fb1b91035606686aa819f14040ea40c781ee0bc2062c033005a2ffa05ec0370506447a00bc03b002d02ee04f804e80bb017402b8c888083010452540a9807600dc985407b80f6042a047c2831c89022e2b1808a810300e4075406f819e07a202dc13d062d014e00080ba809b007c0d1401786e201ba002c2b1010202945ec80e5018e005c00282d90056013c029820b009a02a41fc80bd0af60422026c02b00ba01347998f4501fe023c0454053805601740198f3b1ed63d340eb820501fe1aa442592370eb60af40ee80d5036d013602680c8802f00140728053018a016c00b40c5818a3daa02dc0530142016c054811301d20acc09882ec81d33cbc04f8021197903160828f3a81533d14027831480b7016c050805fa5420a4202dc08101fe4bc41064053800a0ecc0278053045e017a029c17f00a60b2c02d405f80be00cc0068761015213b45c092a11e7502a67c880c51e81016e02980a903ad001616c8177051601740198081000a3dbc10280c91faa03f494b82cf05721c6c38c86e30ee6444c0ad89bb020611946ea80e91e650016145856705b2020408a80c91faa013c002817f021e014c2ee805b096a091c53b411585b20324019812300ba03f408f81b10229047e1ac8118818b0fe4102805f00660bcc0b680c5011e0bdc3cf82c30b5104567a8808f1e5d043e0bf871104f9016e0bf8a1d0592016a084cf4b003630ba082c0ff020a0a2c7a68f912542008404f82a0820b03fc7b18f432542008404f8cc081cb02040528bd901ca04140848f3f07ee)) (q (ReplayFast.packedGroup 6 0x42b1800500c23baa006c0010006155c2b1904f001a004c1258001007602342b48019010e013a00cc24b0002155c01d808d0ad200cc016811d178a31b200bc2910092092a00ac2910002092c07f810b0002092c0dc8c5b290a156462f400d801a004e148800101fe00d4064400d8496003401d808d0176092c000802d012500361258001001a0ecc009803b005a02342ab804f17c5004e14880010026019407f80150596012c0cf80d8802b00040028563001a33da009c0010522001400680650026158c00a82cb19ed0056148800101fe068406c4013849600041d9803b005a02340278092801b0a44000824b00ca0ecc07f8557009a0034009803b011a158c0278c5c80270a44000824b003e03fc06c8249032e2b8a006c0010522092c00280ff00ca01342ab81e30766012c006803b011a013c63e400d8522092c000801f03c603fc0b4400584960164000cbd900060294000801500a500061d98001000a032400b808d009e4cc2002c0010766023c5a28c25009e023401d800500320322002c0c9000a00046128011015a0ecc027808d05220b24277910d055900060008291011e001401e802d01920b24277800d00262d1400c80a7025a019c046821d1ea2039c13b9139090e1f543b690e9008208a200cc2910592019407f86ab015e048c055811b2326024437084230a1a130c29082030312031a009c02d002e006c04680b70115003600183b3019213bc14882c90a0609cc47b802d007a0004021806501fe00140098f53008e0032009c003005a010c032829101fe005c00d808d001a0312000c291005e00040468359000a0ecc027804700ca0a4406484ef0026155400e90d90556025c00c871900da033461b401d87660004046804f00ca0a4407f8c31226e00a200cc09b0115004e000808d06b200140238f4d012e3092007c49100761d343b98b0906fe114422a84c9084a146c2828aae80070884001800f2912000c0078b5c8007000c0098015824e0012009c2910006092c0008135000a07cc009835d007600542aa801d0022011c029803b00ca006200ec5550076000409a81f3002600fc99a802100331ac43958f8101d23e0a00ac00503e60d747a28f531ea2019416582850dba4abc3dd872b008e441400880c900f632fa001c2910006091400a803b0026006417780b700e5006600a859b002604d4077855520dd00560f9801504d207cc01d82cb00ee155c1ae81de800709142ab800303e6004c00c90611b5e009c0e3401983e6000c134801581be017a009c00f002a006406480131e3602747a1803b1e9204d47a880b70aa6492c0b88f4e8027092c00c800f16ba0b6c0b88012802b005400cc0590495005600a800f06ba001478d8cbf1e863a94148801100ce01840f98f49184a011c02240158ac64b5c0079303000a0d740098171022209d2009c35d000200ec00280c9021e155409a80b71f01000e001800103e60d74009805100f201f2001c003002a000402c8173019d005600a8ec30592000c0ea84e306ba004c0b9806700d2155466a8a8b0001005600c800303aa138c0f98fb11d760184164810919a605cc03483f5002a440c61d875d0dc226140e5401982760002001c235004a000c00e8019015e00c200cc01900e90076007835d1d4e02bc03f8f4280070884012801d046a00e402a80030056158c153402b80720154015828303e600dc0d28027058a1c3c6c44037834a158c15f81990179000e00e8025046a00e402a802b0022086400180630ac6030a001c03900220154015803703e6000c02b856301063baa02bc03900aa07cc2b182bf183606e405e4055800a086400040398072057c03880398072015405a81a480ab0014000806b02820b6c2f0847709aa117a01cc02b006e07cc037803900aa015c0418cb880ab015c6684039805601bc0d280a0804b08d40f98089007200945ec85631d760b2402a4025813e007600e8089003a08d41418037004a020400c8563001e04040f992af0165006602c8283001e0d7403f801918b200440f9800f280a016a040c00f003a4c0c0794025846a00dc141801d03e6003c07680750d6202fc395916b004a1f142af80f2804b003c04080591ebe00940604081801e425c012909480eb003c1ae807f030203ca00ec01d046a0b6c012800100b2158c2ab813b01ea418200ec10d00d201940408235007207cc2f0802500ea00e40348065010a3ed461d8157003a004414081ed1d7502160138000810308d401c81f300a60b6c012806500c6020401e801b05c6055c7da40818072178403ac0cb0321018e0d780008063003ca0a402581920094148800f0062018400280fb0592021406c4031806202a4140405b9f5602e46bd402581a2009406485630162113403a805b00c638cc78c8f2b235a041a03ac0b1089a0a4406e80fb010238ec72280750131020616480b1001e028c7aa8f6d016e0da404040a385060b2407d825100eb003c1ae87250e5643a488286b100fe043ca088a6f090e138c1be8363149d0096064800f00ea028c7a18f2f1e3638dc16480d11ea2020401280bc81a30d7408c40a380ea032400780610146016c7258fab1f3246b4164872b167204d47dc40a3801e0a4408182c900ee0342041c29101460184141808281a30d742ab812a8167003c059405b81ae004402d40cb87ea) (q (ReplayFast.packedGroup 3 0x92c00580130aae00ec046802d001245ac1268c65033a013c897811480270004148824b000a002c00785570076023401680090e2a1c6486e9113035645ac1038c6500230454027400f849600040038291001206a40d38193032e2c52005c5630001001e00085630522000412580030022002c0098557000e00641428017037231c414880010496155c00982cb00320f04103800b000e003c08a808d0dba1cb4028822c801f000414880030496004c165800b00321b7439387c90c8a1cac0038285002e06e407580110aba155c0328c6b158a0054007808c803300340308ee880230144008802300b9004600880ea8027) (ReplayFast.packedGroup 2 0x92c00082910006002c00380050012025407f81788013003410b40058522092c0068005050a085a002c00d04960a44000800b001e155c01d808d01c600b4002872521ba06ac1038009022a316a004c24b0002002c00780050e4a43740d582070aae00ec008808c800b00141488001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34274 : (runProg 6 (evenMask 217) (s34274,get4 s34274 0) p34274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h76 h77 h82 h83 h85 h89 h98 h110 h111 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u80 := (R u112 (R u96 (R u76 Z822 76) 96) 112)
  have good : Claims4 f s34274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R Z7698 u89 89),(R u1 Z3 1)⟩,⟨(R u21 Z1151 21),Z5398,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2002,(R Z6750 u82 82),Z2002,Z2002⟩,⟨(R Z2997 u114 114),(R Z7250 u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z276,Z4310,Z7780,Z276⟩,⟨Z1373,Z5750,Z1373,Z1373⟩,⟨(R Z2185 u110 110),(R Z6886 u77 77),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3236,(R Z7371 u116 116),Z3236,Z3236⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R u96 Z1559 96),(R Z6148 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z7017,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨Z3500,(R Z7473 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4815,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1799,(R Z6524 u89 89),Z1799,Z1799⟩,⟨Z2749,(R (R Z7131 u98 98) u116 116),Z2749,Z2749⟩,⟨Z3719,(R (R Z7555 u82 82) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R (R Z7718 u89 89) u116 116),(R u1 Z42 1)⟩,⟨(R u32 Z1206 32),Z5484,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2030,(R (R Z6793 u82 82) u83 83),Z2030,Z2030⟩,⟨Z3047,(R (R Z7297 u77 77) u98 98),Z3047,Z3047⟩⟩,⟨⟨Z310,Z4374,(R Z7803 u116 116),Z310⟩,⟨(R u32 Z1420 32),Z5810,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,(R Z6918 u82 82),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z531,Z4614,Z531,Z531⟩,⟨(R u96 Z1600 96),(R (R Z6295 u77 77) u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z7060,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3540,(R (R Z7494 u82 82) u83 83),Z3540,Z3540⟩⟩,⟨⟨(R u50 Z903 50),Z5065,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1843,(R Z6580 u116 116),Z1843,Z1843⟩,⟨Z2797,Z7155,Z2797,Z2797⟩,⟨Z3825,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z157,Z4200,(R Z7741 u98 98),Z157⟩,⟨(R u96 Z1244 96),Z5561,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),(R Z6813 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,(R Z7316 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z348 u67 67),Z4438,(R Z7835 u116 116),(R Z348 u67 67)⟩,⟨(R u21 Z1474 21),(R Z5992 u98 98),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2242,(R Z6950 u82 82),Z2242,Z2242⟩,⟨Z3352,(R (R Z7416 u77 77) u83 83),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4676,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u32 Z1642 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R (R Z7082 u82 82) u83 83),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112)⟩,⟨Z3618,(R (R Z7521 u82 82) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1011,Z5158,Z1011,Z1011⟩,⟨Z1906,Z6652,Z1906,Z1906⟩,⟨Z2840,Z7185,Z2840,Z2840⟩,⟨Z3863,(R Z7603 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4246,(R (R Z7758 u98 98) u116 116),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1324,Z5702,Z1324,Z1324⟩,⟨(R Z2134 u73 73),(R Z6844 u98 98),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3179,(R Z7348 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z392,Z4496,Z392,Z392⟩,⟨(R u32 Z1521 32),Z6084,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R (R Z6986 u89 89) u116 116),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3446,(R (R (R Z7447 u77 77) u98 98) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z676,Z4730,Z676,Z676⟩,⟨(R u50 Z1724 50),(R Z6420 u83 83),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7101 u83 83) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3670,(R Z7537 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u21 Z1100 21),Z5215,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1953,(R Z6721 u98 98),Z1953,Z1953⟩,⟨(R u113 Z2927 113),(R Z7214 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3881,(R Z7623 u83 83),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4030,(R Z7702 u89 89),(R u1 Z9 1)⟩,⟨(R u21 Z1164 21),Z5423,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2009,(R Z6758 u116 116),Z2009,Z2009⟩,⟨Z3009,(R Z7259 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z283,Z4326,(R Z7784 u116 116),Z283⟩,⟨Z1380,Z5760,Z1380,Z1380⟩,⟨Z2191,(R Z6891 u98 98),Z2191,Z2191⟩,⟨Z3255,Z7376,Z3255,Z3255⟩⟩,⟨⟨Z484,Z4566,Z484,Z484⟩,⟨Z1572,Z6156,Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z7027,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3506,(R (R Z7477 u77 77) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4850,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u67 67),(R Z6536 u98 98),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2774,(R Z7136 u98 98),Z2774,Z2774⟩,⟨Z3756,(R Z7559 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4162,(R (R Z7722 u89 89) u116 116),(R u1 Z89 1)⟩,⟨(R u32 Z1215 32),Z5505,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R Z6798 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3054,(R Z7302 u77 77),Z3054,Z3054⟩⟩,⟨⟨Z323,Z4390,Z7808,Z323⟩,⟨(R u96 Z1440 96),Z5833,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z6930,Z2223,Z2223⟩,⟨Z3321,(R (R Z7403 u77 77) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z545 76),Z4630,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u96 Z1604 96),(R (R Z6312 u77 77) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z7066,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3559,(R (R Z7498 u82 82) u83 83),Z3559,Z3559⟩⟩,⟨⟨Z944,Z5072,Z944,Z944⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6605 u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7159 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3829,(R (R Z7586 u83 83) u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4210,(R Z7745 u98 98),(R u76 Z185 76)⟩,⟨Z1255,Z5565,Z1255,Z1255⟩,⟨(R u112 Z2076 112),(R Z6830 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7321 u83 83) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z354,Z4454,(R Z7840 u116 116),Z354⟩,⟨(R u21 Z1483 21),(R Z6008 u116 116),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2253 48),(R Z6954 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3392,(R (R Z7422 u77 77) u83 83),Z3392,Z3392⟩⟩,⟨⟨Z621,Z4690,Z621,Z621⟩,⟨(R u96 Z1647 96),(R Z6368 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2518 113),(R Z7087 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5168,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z1922 u117 117),(R Z6668 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2865,(R Z7195 u77 77),Z2865,Z2865⟩,⟨Z3869,(R Z7609 u83 83),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4262,(R Z7763 u98 98),(R u65 Z227 65)⟩,⟨Z1330,Z5720,Z1330,Z1330⟩,⟨Z2141,Z6852,Z2141,Z2141⟩,⟨Z3184,(R Z7353 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R Z404 u80 80),Z4510,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1531 32),(R Z6111 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,(R Z6991 u89 89),Z2304,Z2304⟩,⟨Z3452,(R (R Z7451 u77 77) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z714,Z4767,Z714,Z714⟩,⟨(R u50 Z1728 50),(R Z6432 u83 83),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u113 Z2615 113),(R Z7106 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3683,(R Z7541 u82 82),Z3683,Z3683⟩⟩,⟨⟨Z1114,Z5247,Z1114,Z1114⟩,⟨(R (R Z1971 u98 98) u110 110),Z6732,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2946,(R Z7224 u83 83),Z2946,Z2946⟩,⟨Z3885,(R Z7629 u83 83),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4046,(R Z7707 u89 89),(R u65 Z30 65)⟩,⟨Z1194,Z5430,Z1194,Z1194⟩,⟨Z2016,(R Z6769 u98 98),Z2016,Z2016⟩,⟨Z3029,Z7275,Z3029,Z3029⟩⟩,⟨⟨(R Z294 u66 66),Z4342,Z7789,(R Z294 u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5791,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2203,Z6897,Z2203,Z2203⟩,⟨(R Z3262 u111 111),(R Z7384 u116 116),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z504,Z4582,Z504,Z504⟩,⟨(R u32 Z1576 32),(R Z6243 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R Z7039 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3515,(R Z7483 u77 77),Z3515,Z3515⟩⟩,⟨⟨Z895,Z4875,Z895,Z895⟩,⟨Z1821,(R Z6549 u98 98),Z1821,Z1821⟩,⟨(R (R Z2781 u114 114) u117 117),Z7143,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3761,(R Z7563 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4178,(R Z7730 u89 89),(R u1 Z99 1)⟩,⟨(R u32 Z1221 32),Z5537,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R Z6802 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,(R Z7306 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z334,Z4406,(R Z7819 u116 116),Z334⟩,⟨(R u96 Z1450 96),Z5865,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R Z6937 u77 77),Z2230,Z2230⟩,⟨Z3326,(R (R Z7407 u77 77) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z593 76),Z4646,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1608 96),(R Z6324 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2460 48),(R (R Z7072 u77 77) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3566,(R (R Z7513 u82 82) u89 89),Z3566,Z3566⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5104,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6616,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2823,Z7163,Z2823,Z2823⟩,⟨Z3852,(R (R (R Z7591 u83 83) u98 98) u116 116),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z194,Z4218,(R Z7749 u98 98),Z194⟩,⟨(R (R Z1280 u17 17) u57 57),Z5583,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6835 u89 89),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3143,(R Z7325 u83 83),Z3143,Z3143⟩⟩,⟨⟨Z379,Z4470,Z379,Z379⟩,⟨Z1489,(R Z6041 u77 77),Z1489,Z1489⟩,⟨(R u112 Z2273 112),(R Z6958 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3399,(R (R Z7437 u77 77) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z631,Z4706,Z631,Z631⟩,⟨(R u96 Z1652 96),(R Z6384 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7091 u82 82),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3654,(R (R Z7529 u82 82) u98 98),Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1044 21),Z5189,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,Z6684,Z1930,Z1930⟩,⟨Z2882,(R (R Z7205 u82 82) u98 98),Z2882,Z2882⟩,⟨Z3873,(R Z7615 u83 83),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z250,Z4278,Z7769,Z250⟩,⟨(R (R Z1357 u82 82) u89 89),Z5727,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2156,(R Z6863 u116 116),Z2156,Z2156⟩,⟨(R Z3207 u110 110),(R Z7358 u98 98),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z4526,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1535 32),(R Z6120 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z6996 u98 98),Z2314,Z2314⟩,⟨Z3460,(R (R Z7455 u77 77) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4771,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u50 Z1732 50),(R Z6448 u83 83),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2645,(R Z7121 u89 89),Z2645,Z2645⟩,⟨Z3703,(R (R Z7546 u82 82) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5267,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z6737 u89 89),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2965,(R Z7241 u89 89),Z2965,Z2965⟩,⟨Z3984,(R (R Z7690 u89 89) u98 98),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4130,(R Z7713 u89 89),(R u1 Z38 1)⟩,⟨(R Z1198 u85 85),Z5464,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2025 u111 111),(R (R Z6782 u77 77) u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3035,Z7288,Z3035,Z3035⟩⟩,⟨⟨(R Z299 u66 66),Z4358,Z7796,(R Z299 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5800,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2208,(R Z6907 u98 98),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7392,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z525,Z4598,Z525,Z525⟩,⟨(R u32 Z1580 32),Z6285,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7055 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3522,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R u50 Z899 50),Z5057,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1828,(R Z6564 u98 98),Z1828,Z1828⟩,⟨(R Z2786 u114 114),Z7148,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3820,(R (R (R Z7578 u83 83) u89 89) u98 98),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4192,(R Z7736 u98 98),(R u1 Z103 1)⟩,⟨(R u96 Z1236 96),Z5543,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3104 u116 116),(R Z7311 u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z341,Z4422,Z7828,Z341⟩,⟨(R u96 Z1457 96),Z5872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u111 111),(R Z6945 u77 77),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3333,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z600 76),Z4662,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u32 Z1631 32),(R Z6348 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2471 48),(R (R Z7076 u77 77) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3614,(R (R Z7517 u82 82) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z992,Z5139,Z992,Z992⟩,⟨(R (R Z1896 u33 33) u53 53),Z6636,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2835 u117 117),(R Z7174 u82 82),(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3859,(R (R Z7595 u83 83) u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4230,(R (R Z7754 u98 98) u116 116),(R u1 Z201 1)⟩,⟨Z1314,Z5681,Z1314,Z1314⟩,⟨Z2121,(R Z6839 u98 98),Z2121,Z2121⟩,⟨(R Z3155 u117 117),(R Z7344 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z385,Z4486,Z385,Z385⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6061 u98 98),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6967 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3427,(R (R Z7441 u77 77) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z640,Z4718,Z640,Z640⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6397 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7096 u83 83) u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3663,(R (R Z7533 u82 82) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5208,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1941,Z6704,Z1941,Z1941⟩,⟨(R Z2891 u116 116),(R (R Z7209 u82 82) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3877,(R (R Z7619 u83 83) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z265,Z4294,Z7775,Z265⟩,⟨Z1362,Z5745,Z1362,Z1362⟩,⟨Z2166,(R Z6871 u116 116),Z2166,Z2166⟩,⟨Z3222,Z7363,Z3222,Z3222⟩⟩,⟨⟨(R u1 Z421 1),Z4538,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1549 96),Z6133,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z7001,Z2338,Z2338⟩,⟨Z3465,(R Z7464 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z747,Z4780,Z747,Z747⟩,⟨Z1783,(R Z6504 u89 89),Z1783,Z1783⟩,⟨Z2734,(R Z7126 u89 89),Z2734,Z2734⟩,⟨Z3710,(R Z7551 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5309,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1993,Z6743,Z1993,Z1993⟩,⟨Z2991,(R Z7246 u89 89),Z2991,Z2991⟩,⟨Z3998,(R (R Z7694 u89 89) u98 98),Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R (R Z7699 u89 89) u116 116),(R u1 Z4 1)⟩,⟨(R u21 Z1159 21),Z5417,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2004,(R Z6751 u83 83),Z2004,Z2004⟩,⟨Z2999,(R (R Z7251 u98 98) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z277,Z4314,Z7781,Z277⟩,⟨Z1374,Z5751,Z1374,Z1374⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6887 u82 82),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3248,Z7373,Z3248,Z3248⟩⟩,⟨⟨Z477,Z4556,Z477,Z477⟩,⟨(R u96 Z1560 96),Z6149,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u77 77) u110 110),Z7018,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3501,(R (R Z7474 u77 77) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z4818,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1808,(R Z6525 u89 89),Z1808,Z1808⟩,⟨Z2750,(R Z7132 u98 98),Z2750,Z2750⟩,⟨Z3721,(R (R Z7556 u82 82) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R (R Z7719 u89 89) u116 116),(R u1 Z43 1)⟩,⟨(R u32 Z1209 32),Z5487,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3049,(R Z7299 u77 77),Z3049,Z3049⟩⟩,⟨⟨Z317,Z4378,(R Z7804 u116 116),Z317⟩,⟨(R u32 Z1424 32),Z5813,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R Z6921 u89 89),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z533 u12 12),Z4618,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u96 Z1601 96),(R (R Z6300 u77 77) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z7061,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3543,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R Z904 u17 17),Z5067,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1844,Z6584,Z1844,Z1844⟩,⟨Z2807,Z7156,Z2807,Z2807⟩,⟨Z3826,(R (R Z7583 u83 83) u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z160,Z4202,(R (R Z7742 u98 98) u116 116),Z160⟩,⟨(R u96 Z1245 96),Z5562,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R Z6814 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3121,(R Z7317 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R Z349 u67 67),Z4442,(R Z7837 u116 116),(R Z349 u67 67)⟩,⟨(R u21 Z1477 21),Z5996,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2243 48),(R Z6951 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3384,(R (R (R Z7417 u77 77) u83 83) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4678,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u96 Z1643 96),(R (R Z6361 u82 82) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R (R Z7522 u82 82) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z1014,Z5160,Z1014,Z1014⟩,⟨Z1912,(R Z6656 u116 116),Z1912,Z1912⟩,⟨Z2841,Z7186,Z2841,Z2841⟩,⟨Z3864,(R Z7605 u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4250,(R Z7759 u98 98),(R u1 Z212 1)⟩,⟨Z1327,Z5704,Z1327,Z1327⟩,⟨(R Z2135 u73 73),(R Z6846 u98 98),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3180,(R Z7349 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z398,Z4498,Z398,Z398⟩,⟨(R u32 Z1522 32),Z6088,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6987 u89 89),Z2295,Z2295⟩,⟨Z3447,(R (R Z7448 u77 77) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z694,Z4732,Z694,Z694⟩,⟨Z1725,(R (R Z6425 u83 83) u116 116),Z1725,Z1725⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7102 u83 83),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3675,(R Z7538 u82 82),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1101 21),Z5221,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,(R Z6725 u116 116),Z1954,Z1954⟩,⟨(R u113 Z2930 113),(R (R Z7217 u83 83) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3882,(R Z7625 u83 83),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4034,(R Z7703 u89 89),(R u1 Z12 1)⟩,⟨Z1167,Z5426,Z1167,Z1167⟩,⟨Z2010,Z6761,Z2010,Z2010⟩,⟨Z3018,Z7262,Z3018,Z3018⟩⟩,⟨⟨Z287,Z4330,(R Z7785 u116 116),Z287⟩,⟨Z1385,Z5764,Z1385,Z1385⟩,⟨Z2197,Z6892,Z2197,Z2197⟩,⟨(R Z3258 u111 111),(R Z7377 u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u76 Z497 76),Z4570,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u32 Z1573 32),Z6164,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z7028,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3510,(R (R Z7478 u77 77) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u67 67),(R Z6540 u98 98),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2775,(R Z7139 u116 116),Z2775,Z2775⟩,⟨Z3758,(R Z7560 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4166,(R Z7724 u89 89),(R u1 Z90 1)⟩,⟨(R u32 Z1216 32),Z5508,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),(R Z6799 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,(R Z7303 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z326,Z4394,Z7809,Z326⟩,⟨(R u96 Z1444 96),Z5834,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,(R (R Z6932 u77 77) u82 82),Z2224,Z2224⟩,⟨Z3323,(R (R Z7404 u77 77) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z548 76),Z4634,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u96 Z1605 96),(R Z6313 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z7068 u77 77) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3560,(R (R Z7499 u82 82) u83 83),Z3560,Z3560⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5091,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1866 u98 98),(R Z6608 u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2819,(R Z7160 u116 116),Z2819,Z2819⟩,⟨Z3830,(R (R Z7588 u83 83) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z186,Z4212,(R Z7746 u98 98),Z186⟩,⟨(R Z1275 u17 17),Z5577,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2079,(R Z6831 u89 89),Z2079,Z2079⟩,⟨Z3134,(R (R Z7322 u83 83) u98 98),Z3134,Z3134⟩⟩,⟨⟨Z374,Z4458,(R Z7842 u116 116),Z374⟩,⟨(R u21 Z1484 21),Z6029,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2254 48),(R Z6955 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3393,(R (R (R Z7434 u77 77) u89 89) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z622,Z4694,Z622,Z622⟩,⟨(R u96 Z1648 96),(R (R Z6377 u82 82) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2519 113),(R Z7088 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,(R (R Z7526 u82 82) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5173,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R Z1923 u117 117),(R Z6672 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2866,(R Z7199 u77 77),Z2866,Z2866⟩,⟨Z3870,(R Z7610 u83 83),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4266,(R Z7764 u98 98),(R u65 Z233 65)⟩,⟨Z1352,Z5721,Z1352,Z1352⟩,⟨Z2144,Z6856,Z2144,Z2144⟩,⟨Z3189,(R Z7354 u98 98),Z3189,Z3189⟩⟩,⟨⟨(R Z405 u80 80),Z4514,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1532 32),(R Z6112 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,(R Z6992 u98 98),Z2308,Z2308⟩,⟨Z3455,(R (R Z7452 u77 77) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z4768,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨(R u50 Z1729 50),(R Z6433 u83 83),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u50 Z2639 50),(R (R Z7118 u89 89) u98 98),(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3684,(R Z7542 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z1121,Z5253,Z1121,Z1121⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6733 u77 77),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2958,(R Z7225 u83 83),Z2958,Z2958⟩,⟨Z3886,(R Z7630 u83 83),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4122,(R Z7708 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5455,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2019,(R Z6773 u116 116),Z2019,Z2019⟩,⟨Z3031,(R Z7279 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R Z295 u66 66),Z4346,Z7792,(R Z295 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5792,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2204,Z6898,Z2204,Z2204⟩,⟨Z3264,(R Z7385 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4586,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1577 32),(R Z6244 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z7043 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3517,(R Z7484 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R u50 Z896 50),Z4879,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1822,(R Z6552 u98 98),Z1822,Z1822⟩,⟨(R (R Z2782 u114 114) u117 117),Z7145,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3762,(R Z7564 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4182,(R Z7732 u89 89),(R u1 Z100 1)⟩,⟨(R u96 Z1229 96),Z5538,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),(R Z6803 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3099 u116 116),(R (R Z7307 u82 82) u83 83),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z335,Z4410,(R Z7820 u116 116),Z335⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5866,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨Z2231,(R Z6941 u77 77),Z2231,Z2231⟩,⟨Z3327,(R (R Z7408 u77 77) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z594 76),Z4650,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 Z1628 32),(R Z6332 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z7073 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,(R (R Z7514 u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z989,Z5107,Z989,Z989⟩,⟨Z1871,Z6624,Z1871,Z1871⟩,⟨Z2832,Z7167,Z2832,Z2832⟩,⟨Z3854,(R (R Z7592 u83 83) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4222,(R Z7751 u98 98),(R u1 Z195 1)⟩,⟨Z1307,Z5586,Z1307,Z1307⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6836 u89 89),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3147,(R (R Z7326 u83 83) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z380,Z4474,Z380,Z380⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6044 u77 77),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6961 u83 83) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3412,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z634,Z4708,Z634,Z634⟩,⟨(R u96 Z1654 96),(R Z6388 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7092 u82 82),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3656,(R (R Z7530 u82 82) u98 98),Z3656,Z3656⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5192,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1931,Z6688,Z1931,Z1931⟩,⟨(R Z2887 u116 116),(R Z7206 u82 82),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3874,(R Z7616 u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z261,Z4282,(R Z7770 u116 116),Z261⟩,⟨(R (R Z1358 u82 82) u89 89),Z5731,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2159,Z6865,Z2159,Z2159⟩,⟨(R Z3208 u110 110),(R Z7359 u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z415 1),Z4530,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1546 96),(R Z6128 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z6997 u98 98),Z2315,Z2315⟩,⟨Z3462,(R Z7459 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨(R Z1734 u33 33),(R (R Z6496 u89 89) u98 98),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2646,(R (R Z7122 u89 89) u116 116),Z2646,Z2646⟩,⟨Z3704,(R Z7548 u82 82),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5288,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1977,(R Z6738 u98 98),Z1977,Z1977⟩,⟨Z2984,(R (R Z7242 u89 89) u116 116),Z2984,Z2984⟩,⟨Z3986,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R Z7714 u89 89),(R u1 Z39 1)⟩,⟨(R Z1199 u83 83),Z5473,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z2027 u111 111),(R (R Z6783 u77 77) u98 98),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3043,(R (R Z7293 u77 77) u82 82),Z3043,Z3043⟩⟩,⟨⟨Z300,Z4362,(R Z7797 u116 116),Z300⟩,⟨Z1413,Z5801,Z1413,Z1413⟩,⟨Z2209,(R Z6911 u116 116),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7393,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z528,Z4602,Z528,Z528⟩,⟨(R u32 Z1581 32),Z6287,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z7057 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3524,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z900,Z5058,Z900,Z900⟩,⟨Z1832,(R Z6568 u98 98),Z1832,Z1832⟩,⟨Z2787,Z7151,Z2787,Z2787⟩,⟨Z3821,(R (R Z7579 u83 83) u89 89),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4194,(R Z7738 u98 98),(R u1 Z104 1)⟩,⟨(R u96 Z1238 96),Z5547,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R (R Z6808 u83 83) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,(R Z7312 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z342,Z4426,Z7831,Z342⟩,⟨(R u96 (R u76 Z1458 76) 96),Z5934,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R Z2238 u111 111),(R (R Z6946 u82 82) u83 83),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3335,(R (R (R Z7413 u77 77) u83 83) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z601 76),Z4666,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u32 Z1634 32),(R (R Z6349 u82 82) u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2481 112),(R Z7078 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,(R (R Z7518 u82 82) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z993,Z5143,Z993,Z993⟩,⟨(R (R Z1897 u33 33) u53 53),Z6640,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2836 u117 117),(R Z7175 u83 83),(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3860,(R (R Z7596 u83 83) u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4234,(R (R Z7755 u98 98) u116 116),(R u1 Z205 1)⟩,⟨Z1315,Z5684,Z1315,Z1315⟩,⟨Z2130,(R Z6840 u98 98),Z2130,Z2130⟩,⟨(R Z3156 u117 117),(R Z7345 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z386,Z4490,Z386,Z386⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6064 u98 98),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6969 u83 83),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3430,(R (R Z7442 u77 77) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z643,Z4720,Z643,Z643⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6408 u83 83) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7097 u83 83) u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3665,(R Z7534 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5211,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1943,Z6714,Z1943,Z1943⟩,⟨(R Z2892 u116 116),(R Z7210 u82 82),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3878,(R (R Z7620 u83 83) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z266,Z4298,(R Z7776 u116 116),Z266⟩,⟨Z1368,Z5746,Z1368,Z1368⟩,⟨Z2172,(R Z6872 u116 116),Z2172,Z2172⟩,⟨Z3233,(R Z7364 u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u1 Z423 1),Z4542,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1556 96),Z6136,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7004,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3467,(R Z7466 u77 77),Z3467,Z3467⟩⟩,⟨⟨Z748,Z4802,Z748,Z748⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6508 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u50 Z2746 50),(R Z7128 u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3712,(R (R Z7552 u82 82) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R Z1147 u82 82),Z5383,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1996,Z6745,Z1996,Z1996⟩,⟨(R Z2993 u114 114),(R Z7247 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4002,(R (R Z7695 u89 89) u98 98),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R Z7700 u89 89),(R u1 Z5 1)⟩,⟨(R u21 Z1160 21),Z5420,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2006,(R Z6753 u89 89),Z2006,Z2006⟩,⟨Z3005,(R Z7254 u98 98),Z3005,Z3005⟩⟩,⟨⟨Z281,Z4318,(R Z7782 u116 116),Z281⟩,⟨Z1375,Z5757,Z1375,Z1375⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6888 u83 83),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3250,Z7374,Z3250,Z3250⟩⟩,⟨⟨Z478,Z4558,Z478,Z478⟩,⟨(R u96 Z1561 96),Z6152,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z7022 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3503,(R (R Z7475 u77 77) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z4822,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R Z1813 u67 67),(R Z6528 u89 89),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u50 Z2753 50),(R Z7133 u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3735,(R Z7557 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R (R Z7720 u89 89) u116 116),(R u1 Z44 1)⟩,⟨(R u32 Z1210 32),Z5501,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R (R Z6796 u82 82) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3051,(R Z7300 u77 77),Z3051,Z3051⟩⟩,⟨⟨Z320,Z4382,(R Z7805 u116 116),Z320⟩,⟨(R u32 Z1426 32),Z5815,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R Z6922 u98 98),Z2218,Z2218⟩,⟨Z3319,(R (R (R Z7401 u77 77) u82 82) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z538,Z4622,Z538,Z538⟩,⟨(R u96 Z1602 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z7062 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3555,(R (R Z7496 u82 82) u83 83),Z3555,Z3555⟩⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨Z1851,Z6592,Z1851,Z1851⟩,⟨(R (R Z2809 u51 51) u53 53),Z7157,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3827,(R (R Z7584 u83 83) u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z164,Z4204,(R Z7743 u98 98),Z164⟩,⟨(R u96 Z1247 96),Z5563,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),(R Z6816 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7318 u82 82),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4446,(R Z7838 u116 116),(R Z352 u67 67)⟩,⟨Z1478,Z5997,Z1478,Z1478⟩,⟨(R u48 Z2247 48),(R Z6952 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3385,(R (R Z7419 u77 77) u83 83),Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4682,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u96 Z1644 96),(R (R Z6363 u82 82) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2513 113),(R (R Z7085 u82 82) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R (R Z7523 u82 82) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z1015,Z5163,Z1015,Z1015⟩,⟨(R Z1918 u117 117),(R Z6664 u116 116),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2861,(R (R Z7188 u77 77) u82 82),Z2861,Z2861⟩,⟨Z3866,(R (R Z7606 u83 83) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4254,(R Z7760 u98 98),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1328,Z5705,Z1328,Z1328⟩,⟨Z2136,(R Z6847 u98 98),Z2136,Z2136⟩,⟨Z3181,(R Z7350 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R Z400 u80 80),Z4502,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1523 32),Z6096,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,(R Z6989 u89 89),Z2302,Z2302⟩,⟨Z3449,(R (R Z7449 u77 77) u98 98),Z3449,Z3449⟩⟩,⟨⟨Z695,Z4751,Z695,Z695⟩,⟨(R u50 Z1726 50),(R (R Z6428 u83 83) u116 116),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2612 113),(R Z7103 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3677,(R Z7539 u82 82),Z3677,Z3677⟩⟩,⟨⟨(R u21 Z1102 21),Z5227,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1960,Z6726,Z1960,Z1960⟩,⟨(R u113 Z2933 113),(R Z7220 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3883,(R Z7627 u83 83),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4038,(R Z7704 u89 89),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1173,Z5427,Z1173,Z1173⟩,⟨Z2013,(R Z6765 u82 82),Z2013,Z2013⟩,⟨(R (R Z3023 u51 51) u57 57),Z7270,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z288,Z4334,(R Z7786 u116 116),Z288⟩,⟨Z1396,Z5767,Z1396,Z1396⟩,⟨Z2198,(R Z6895 u116 116),Z2198,Z2198⟩,⟨(R Z3260 u111 111),Z7381,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u76 Z498 76),Z4574,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u32 Z1574 32),Z6168,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z7029,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3512,(R Z7480 u77 77),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4861,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R Z6544 u98 98),Z1818,Z1818⟩,⟨Z2776,Z7140,Z2776,Z2776⟩,⟨Z3759,(R Z7561 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4170,(R Z7726 u89 89),(R u1 Z91 1)⟩,⟨(R u32 Z1218 32),Z5533,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),(R (R Z6800 u82 82) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3077,(R Z7304 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z329,Z4398,Z7813,Z329⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5837,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨Z2225,(R (R Z6935 u77 77) u89 89),Z2225,Z2225⟩,⟨Z3324,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z557,Z4638,Z557,Z557⟩,⟨(R u96 Z1606 96),(R Z6315 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R (R Z7069 u77 77) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3561,(R (R Z7500 u82 82) u83 83),Z3561,Z3561⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5100,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6612,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2821,(R Z7161 u116 116),Z2821,Z2821⟩,⟨Z3831,(R (R Z7589 u83 83) u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4214,(R Z7747 u98 98),(R u76 Z187 76)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5580,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2083,(R Z6832 u89 89),Z2083,Z2083⟩,⟨Z3135,(R Z7323 u83 83),Z3135,Z3135⟩⟩,⟨⟨Z377,Z4462,Z7851,Z377⟩,⟨Z1485,Z6032,Z1485,Z1485⟩,⟨(R u48 Z2259 48),(R Z6956 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3395,(R (R Z7435 u77 77) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z628,Z4698,Z628,Z628⟩,⟨(R u96 Z1649 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2520 113),(R (R Z7089 u82 82) u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3649,(R (R Z7527 u82 82) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5176,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1924,Z6676,Z1924,Z1924⟩,⟨Z2869,(R (R Z7202 u82 82) u83 83),Z2869,Z2869⟩,⟨Z3871,(R Z7611 u83 83),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4270,(R Z7766 u98 98),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5723,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2145,(R Z6857 u116 116),Z2145,Z2145⟩,⟨Z3191,(R Z7355 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u1 Z408 1),Z4518,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1533 32),(R Z6113 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z6994 u98 98),Z2312,Z2312⟩,⟨Z3456,(R Z7453 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z4769,(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨Z1730,(R Z6436 u83 83),Z1730,Z1730⟩,⟨(R u50 Z2641 50),(R Z7119 u89 89),(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3699,(R Z7544 u82 82),Z3699,Z3699⟩⟩,⟨⟨Z1137,Z5263,Z1137,Z1137⟩,⟨(R Z1974 u110 110),(R Z6734 u82 82),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2959,(R (R Z7238 u89 89) u98 98),Z2959,Z2959⟩,⟨Z3978,(R (R Z7688 u89 89) u98 98),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4124,(R Z7710 u89 89),(R u1 Z36 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5459,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2022,Z6778,Z2022,Z2022⟩,⟨Z3032,(R Z7280 u116 116),Z3032,Z3032⟩⟩,⟨⟨(R Z296 u66 66),Z4350,Z7793,(R Z296 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5794,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2205,Z6899,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7386 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z512,Z4590,Z512,Z512⟩,⟨(R u32 Z1578 32),(R Z6252 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R Z7053 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3519,(R Z7487 u77 77),Z3519,Z3519⟩⟩,⟨⟨Z897,Z4900,Z897,Z897⟩,⟨Z1826,(R Z6556 u98 98),Z1826,Z1826⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7146 u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3763,(R Z7565 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4186,(R Z7733 u98 98),(R u1 Z101 1)⟩,⟨(R u96 Z1232 96),Z5540,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),(R Z6804 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,(R (R Z7309 u82 82) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z336,Z4414,(R Z7821 u116 116),Z336⟩,⟨(R u96 Z1452 96),Z5867,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,(R Z6942 u77 77),Z2235,Z2235⟩,⟨Z3328,(R (R Z7409 u77 77) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z595 76),Z4654,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u32 Z1629 32),(R Z6336 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2467 48),(R Z7074 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3591,(R (R Z7515 u82 82) u89 89),Z3591,Z3591⟩⟩,⟨⟨Z990,Z5111,Z990,Z990⟩,⟨Z1873,Z6628,Z1873,Z1873⟩,⟨Z2833,Z7168,Z2833,Z2833⟩,⟨Z3856,(R (R Z7593 u83 83) u98 98),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4226,(R Z7752 u98 98),(R u1 Z199 1)⟩,⟨Z1309,Z5624,Z1309,Z1309⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6837 u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z3152 u117 117),(R Z7330 u83 83),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z382,Z4478,Z382,Z382⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6045 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R (R Z6965 u83 83) u116 116),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3424,(R (R Z7439 u77 77) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z637,Z4710,Z637,Z637⟩,⟨(R u96 Z1656 96),(R Z6392 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R Z7093 u82 82),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,⟨Z3658,(R Z7531 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5194,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1934,Z6692,Z1934,Z1934⟩,⟨(R Z2888 u116 116),(R Z7207 u82 82),(R Z2888 u116 116),(R Z2888 u116 116)⟩,⟨Z3875,(R Z7617 u83 83),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z262,Z4286,Z7771,Z262⟩,⟨(R Z1359 u82 82),Z5743,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2162,(R Z6869 u116 116),Z2162,Z2162⟩,⟨(R Z3210 u110 110),(R Z7360 u98 98),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u1 Z417 1),Z4534,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1547 96),(R Z6129 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,(R Z6999 u98 98),Z2318,Z2318⟩,⟨Z3463,(R Z7460 u77 77),Z3463,Z3463⟩⟩,⟨⟨Z735,Z4775,Z735,Z735⟩,⟨Z1765,(R Z6497 u89 89),Z1765,Z1765⟩,⟨Z2647,(R Z7123 u89 89),Z2647,Z2647⟩,⟨Z3706,(R Z7549 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5291,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1989,Z6740,Z1989,Z1989⟩,⟨Z2985,(R Z7243 u89 89),Z2985,Z2985⟩,⟨Z3990,(R (R Z7692 u89 89) u98 98),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4138,(R Z7715 u89 89),(R u1 Z40 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5476,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2028 u111 111),(R Z6784 u77 77),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3044,(R (R Z7294 u77 77) u83 83),Z3044,Z3044⟩⟩,⟨⟨Z308,Z4366,Z7799,Z308⟩,⟨(R u32 Z1414 32),Z5807,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2211,Z6912,Z2211,Z2211⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7395,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z529,Z4606,Z529,Z529⟩,⟨(R u32 Z1582 32),Z6288,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z7058 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3525,(R (R Z7492 u82 82) u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u50 Z901 50),Z5059,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1834,Z6569,Z1834,Z1834⟩,⟨Z2795,(R Z7152 u116 116),Z2795,Z2795⟩,⟨Z3823,(R (R Z7580 u83 83) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4196,(R Z7739 u98 98),Z141⟩,⟨(R u96 Z1241 96),Z5550,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),(R Z6809 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3108,(R Z7313 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z346,Z4430,Z7832,Z346⟩,⟨Z1466,(R Z5973 u82 82),Z1466,Z1466⟩,⟨(R Z2240 u111 111),(R (R Z6948 u82 82) u89 89),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3337,(R (R Z7414 u77 77) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z605 76),Z4670,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u32 Z1637 32),(R (R Z6352 u82 82) u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2482 112),(R Z7080 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3616,(R (R Z7519 u82 82) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z999,Z5146,Z999,Z999⟩,⟨Z1899,Z6644,Z1899,Z1899⟩,⟨(R Z2837 u117 117),(R Z7177 u89 89),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3861,(R Z7598 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4238,(R (R Z7756 u98 98) u116 116),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1316,Z5694,Z1316,Z1316⟩,⟨(R Z2131 u73 73),(R (R Z6842 u98 98) u116 116),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3157 u117 117),(R Z7346 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z389,Z4492,Z389,Z389⟩,⟨Z1519,Z6072,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R (R Z6982 u89 89) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3441,(R (R Z7445 u77 77) u98 98),Z3441,Z3441⟩⟩,⟨⟨Z644,Z4722,Z644,Z644⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6412 u83 83) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7098 u83 83),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3666,(R Z7535 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z1095,Z5212,Z1095,Z1095⟩,⟨Z1948,(R Z6717 u82 82),Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R Z7212 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3879,(R (R Z7621 u83 83) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z267,Z4302,Z7778,Z267⟩,⟨Z1369,Z5748,Z1369,Z1369⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6873 u116 116),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3234,Z7367,Z3234,Z3234⟩⟩,⟨⟨(R u1 Z424 1),Z4546,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1557 96),Z6140,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R (R Z2343 u77 77) u110 110) u111 111),Z7006,(R (R (R Z2343 u77 77) u110 110) u111 111),(R (R (R Z2343 u77 77) u110 110) u111 111)⟩,⟨Z3488,(R Z7470 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z749,Z4804,Z749,Z749⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6512 u89 89) u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 Z2747 50),(R Z7129 u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3715,(R (R Z7553 u82 82) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z1148,Z5385,Z1148,Z1148⟩,⟨Z1998,Z6746,Z1998,Z1998⟩,⟨(R Z2994 u114 114),(R Z7248 u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4006,(R (R Z7696 u89 89) u98 98),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4026,(R Z7701 u89 89),(R u1 Z8 1)⟩,⟨(R u21 Z1161 21),Z5422,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2007,(R Z6754 u98 98),Z2007,Z2007⟩,⟨Z3006,(R Z7255 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z282,Z4322,(R Z7783 u116 116),Z282⟩,⟨Z1376,Z5759,Z1376,Z1376⟩,⟨Z2189,(R Z6890 u89 89),Z2189,Z2189⟩,⟨Z3252,Z7375,Z3252,Z3252⟩⟩,⟨⟨Z479,Z4562,Z479,Z479⟩,⟨Z1570,Z6153,Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R Z7025 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3505,(R (R Z7476 u77 77) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z4825,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R Z1814 u67 67),(R Z6532 u89 89),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2754,(R Z7134 u98 98),Z2754,Z2754⟩,⟨Z3741,(R Z7558 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4158,(R (R Z7721 u89 89) u116 116),(R u1 Z45 1)⟩,⟨(R u32 Z1212 32),Z5502,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),(R Z6797 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,(R (R Z7301 u77 77) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z321,Z4386,(R Z7806 u116 116),Z321⟩,⟨(R u32 Z1431 32),Z5816,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R Z6926 u116 116),Z2219,Z2219⟩,⟨Z3320,(R (R Z7402 u77 77) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z544 76),Z4626,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u96 Z1603 96),(R (R Z6309 u77 77) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z7064,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3557,(R (R Z7497 u82 82) u83 83),Z3557,Z3557⟩⟩,⟨⟨Z942,Z5070,Z942,Z942⟩,⟨Z1853,Z6604,Z1853,Z1853⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7158 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3828,(R (R Z7585 u83 83) u89 89),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4206,(R Z7744 u98 98),(R u76 Z184 76)⟩,⟨Z1250,Z5564,Z1250,Z1250⟩,⟨(R u112 Z2074 112),(R (R Z6829 u89 89) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7319 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z353,Z4450,(R Z7839 u116 116),Z353⟩,⟨(R u21 Z1480 21),(R Z6005 u116 116),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2248 48),(R (R Z6953 u82 82) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3388,(R (R Z7421 u77 77) u83 83),Z3388,Z3388⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4686,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u96 Z1645 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2514 113),(R Z7086 u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,(R (R Z7524 u82 82) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5164,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1920 u117 117),(R Z6665 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2864,(R (R Z7191 u77 77) u89 89),Z2864,Z2864⟩,⟨Z3868,(R Z7608 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4258,(R Z7761 u98 98),(R u65 Z221 65)⟩,⟨Z1329,Z5706,Z1329,Z1329⟩,⟨Z2138,(R Z6850 u116 116),Z2138,Z2138⟩,⟨Z3182,(R Z7351 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R Z403 u80 80),Z4506,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1530 32),Z6100,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z6990 u89 89),Z2303,Z2303⟩,⟨Z3451,(R (R Z7450 u77 77) u98 98),Z3451,Z3451⟩⟩,⟨⟨Z697,Z4762,Z697,Z697⟩,⟨Z1727,(R Z6429 u83 83),Z1727,Z1727⟩,⟨(R u113 Z2613 113),(R Z7104 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,(R (R Z7540 u82 82) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1105 21),Z5231,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1966,Z6729,Z1966,Z1966⟩,⟨(R u113 Z2936 113),(R (R Z7221 u83 83) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3884,(R Z7628 u83 83),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R (R Z7706 u89 89) u116 116),(R u65 Z29 65)⟩,⟨Z1184,Z5429,Z1184,Z1184⟩,⟨Z2015,(R Z6766 u83 83),Z2015,Z2015⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7272 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z293,Z4338,Z7787,Z293⟩,⟨Z1405,Z5788,Z1405,Z1405⟩,⟨Z2199,Z6896,Z2199,Z2199⟩,⟨(R Z3261 u111 111),Z7382,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u76 Z501 76),Z4578,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u32 Z1575 32),(R Z6237 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z7034,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3514,(R Z7482 u77 77),Z3514,Z3514⟩⟩,⟨⟨Z894,Z4871,Z894,Z894⟩,⟨Z1820,(R (R Z6548 u98 98) u116 116),Z1820,Z1820⟩,⟨Z2780,Z7141,Z2780,Z2780⟩,⟨Z3760,(R Z7562 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4174,(R Z7728 u89 89),(R u1 Z92 1)⟩,⟨(R u32 Z1219 32),Z5534,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),(R Z6801 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3078,(R Z7305 u77 77),Z3078,Z3078⟩⟩,⟨⟨Z330,Z4402,Z7817,Z330⟩,⟨(R u96 Z1446 96),Z5864,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z6936 u77 77) u98 98),Z2229,Z2229⟩,⟨Z3325,(R (R Z7406 u77 77) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4642,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z6320 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3564,Z3564⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5101,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6613,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2822,(R Z7162 u116 116),Z2822,Z2822⟩,⟨Z3832,(R (R Z7590 u83 83) u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4216,(R (R Z7748 u98 98) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5582,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2084,(R (R Z6833 u89 89) u116 116),Z2084,Z2084⟩,⟨Z3141,(R Z7324 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z378,Z4466,Z378,Z378⟩,⟨(R u21 Z1486 21),Z6037,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2269 112),(R Z6957 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3397,(R (R Z7436 u77 77) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z630,Z4702,Z630,Z630⟩,⟨(R u96 Z1651 96),(R Z6381 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),(R Z7090 u82 82),(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩,⟨Z3651,(R (R Z7528 u82 82) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5186,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1929,Z6680,Z1929,Z1929⟩,⟨Z2876,(R (R Z7204 u82 82) u89 89),Z2876,Z2876⟩,⟨Z3872,(R Z7614 u83 83),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z247,Z4274,(R Z7768 u98 98),Z247⟩,⟨(R (R Z1355 u82 82) u89 89),Z5724,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2146,Z6862,Z2146,Z2146⟩,⟨Z3193,(R (R Z7356 u98 98) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u1 Z411 1),Z4522,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1534 32),(R Z6115 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R (R Z6995 u98 98) u116 116),Z2313,Z2313⟩,⟨Z3458,(R Z7454 u77 77),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z4770,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R u50 Z1731 50),(R Z6444 u83 83),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u50 Z2644 50),(R Z7120 u89 89),(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3701,(R Z7545 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z1141,Z5265,Z1141,Z1141⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6735 u83 83),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2962,(R Z7239 u89 89),Z2962,Z2962⟩,⟨Z3982,(R (R Z7689 u89 89) u98 98),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4126,(R (R Z7712 u89 89) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5462,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2024 u111 111),(R (R Z6779 u77 77) u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3033,Z7284,Z3033,Z3033⟩⟩,⟨⟨(R Z298 u66 66),Z4354,Z7795,(R Z298 u66 66)⟩,⟨(R Z1411 u83 83),Z5797,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2206,(R Z6903 u82 82),Z2206,Z2206⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7390,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z524,Z4594,Z524,Z524⟩,⟨(R u32 Z1579 32),(R Z6253 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R Z7054 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3521,(R Z7488 u77 77),Z3521,Z3521⟩⟩,⟨⟨(R u50 Z898 50),Z4903,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1827,(R Z6560 u98 98),Z1827,Z1827⟩,⟨(R (R Z2785 u114 114) u117 117),Z7147,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3764,(R Z7566 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4190,(R (R Z7735 u98 98) u116 116),(R u1 Z102 1)⟩,⟨(R u96 Z1235 96),Z5541,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R Z6805 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3103 u116 116),(R (R Z7310 u82 82) u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z340,Z4418,Z7827,Z340⟩,⟨(R u96 (R u76 Z1456 76) 96),Z5871,(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R Z2236 u111 111),(R Z6944 u77 77),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3331,(R (R Z7410 u77 77) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z599 76),Z4658,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u32 Z1630 32),(R Z6340 u77 77),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2469 48),(R Z7075 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3613,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z991,Z5114,Z991,Z991⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6632 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2834 u117 117),Z7169,(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3858,(R (R Z7594 u83 83) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4228,(R Z7753 u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1312,Z5658,Z1312,Z1312⟩,⟨Z2110,(R Z6838 u89 89),Z2110,Z2110⟩,⟨(R Z3153 u117 117),(R (R Z7343 u89 89) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z383,Z4482,Z383,Z383⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6052 u83 83),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2279 112),(R Z6966 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3425,(R (R Z7440 u77 77) u89 89),Z3425,Z3425⟩⟩,⟨⟨Z639,Z4714,Z639,Z639⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6393 u82 82),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7094 u82 82),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3660,(R Z7532 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5195,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1937,Z6700,Z1937,Z1937⟩,⟨Z2890,(R Z7208 u82 82),Z2890,Z2890⟩,⟨Z3876,(R (R Z7618 u83 83) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z263,Z4290,Z7774,Z263⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨Z2165,(R Z6870 u116 116),Z2165,Z2165⟩,⟨Z3211,Z7362,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z420 1),Z4536,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1548 96),(R Z6132 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R Z7000 u98 98),Z2319,Z2319⟩,⟨Z3464,(R (R Z7462 u77 77) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z745,Z4777,Z745,Z745⟩,⟨Z1770,(R Z6500 u89 89),Z1770,Z1770⟩,⟨Z2648,(R Z7124 u89 89),Z2648,Z2648⟩,⟨Z3708,(R Z7550 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R Z1145 u85 85),Z5306,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1990,(R Z6742 u116 116),Z1990,Z1990⟩,⟨Z2988,(R Z7245 u89 89),Z2988,Z2988⟩,⟨Z3994,(R (R Z7693 u89 89) u98 98),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4142,(R Z7716 u89 89),(R u1 Z41 1)⟩,⟨Z1201,Z5480,Z1201,Z1201⟩,⟨(R Z2029 u111 111),(R (R Z6787 u77 77) u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3046,(R (R Z7296 u77 77) u89 89),Z3046,Z3046⟩⟩,⟨⟨Z309,Z4370,Z7801,Z309⟩,⟨(R u32 Z1418 32),Z5809,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2212,Z6914,Z2212,Z2212⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7397,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z530,Z4610,Z530,Z530⟩,⟨(R u96 Z1599 96),(R (R Z6293 u77 77) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z7059,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3533,(R (R Z7493 u82 82) u83 83),Z3533,Z3533⟩⟩,⟨⟨(R u50 Z902 50),Z5063,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1840,Z6572,Z1840,Z1840⟩,⟨Z2796,Z7154,Z2796,Z2796⟩,⟨Z3824,(R (R Z7581 u83 83) u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z154,Z4198,(R Z7740 u98 98),Z154⟩,⟨(R u96 Z1242 96),Z5557,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),(R (R Z6812 u83 83) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3109,(R (R Z7314 u82 82) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z347 u67 67),Z4434,(R Z7833 u116 116),(R Z347 u67 67)⟩,⟨(R u21 Z1471 21),(R Z5977 u83 83),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2241 u111 111),(R (R Z6949 u82 82) u98 98),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3339,(R (R Z7415 u77 77) u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z606 76),Z4674,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u32 Z1639 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2484 112),(R Z7081 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3617,(R (R Z7520 u82 82) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1005,Z5147,Z1005,Z1005⟩,⟨Z1901,Z6648,Z1901,Z1901⟩,⟨(R Z2839 u117 117),(R Z7182 u116 116),(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3862,(R (R Z7599 u83 83) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4242,(R (R Z7757 u98 98) u116 116),(R u1 Z207 1)⟩,⟨Z1317,Z5697,Z1317,Z1317⟩,⟨(R Z2133 u73 73),(R Z6843 u98 98),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3158,(R (R Z7347 u89 89) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z391,Z4494,Z391,Z391⟩,⟨(R u32 Z1520 32),Z6081,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u76 Z2286 76) 112),(R Z6983 u89 89),(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,⟨Z3445,(R (R Z7446 u77 77) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z671,Z4726,Z671,Z671⟩,⟨Z1723,(R Z6413 u83 83),Z1723,Z1723⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7099 u83 83),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3668,(R Z7536 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u21 Z1096 21),Z5213,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1950,(R Z6718 u83 83),Z1950,Z1950⟩,⟨(R u113 Z2924 113),(R Z7213 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3880,(R (R Z7622 u83 83) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z275,Z4306,Z7779,Z275⟩,⟨Z1371,Z5749,Z1371,Z1371⟩,⟨(R (R Z2184 u98 98) u110 110),Z6884,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨Z3235,Z7370,Z3235,Z3235⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1558 96),(R Z6145 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z7011,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨Z3495,(R Z7472 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z767,Z4812,Z767,Z767⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6516 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2748,(R Z7130 u98 98),Z2748,Z2748⟩,⟨Z3716,(R (R Z7554 u82 82) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1149 21),Z5389,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2001,Z6747,Z2001,Z2001⟩,⟨(R Z2996 u114 114),(R Z7249 u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4010,(R Z7697 u89 89),Z4010,Z4010⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34274 ok34274)
