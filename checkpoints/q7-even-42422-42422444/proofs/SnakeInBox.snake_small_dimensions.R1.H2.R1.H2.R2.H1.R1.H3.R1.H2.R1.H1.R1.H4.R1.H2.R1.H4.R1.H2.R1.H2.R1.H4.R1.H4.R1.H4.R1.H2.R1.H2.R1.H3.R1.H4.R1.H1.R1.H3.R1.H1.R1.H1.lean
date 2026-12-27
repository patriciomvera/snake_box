import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35088 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 9076843028238220197958) (lf 1106053)) (node (lf 1026915284316102788) (lf 9371729702649489375262) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 48933166948361) (lf 1157503178686709768) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 9002902897670079692812) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 7600842279266732589100) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 10335035418) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 9224470993237368012814) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015049) (lf 981891933230809140) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577388711) (lf 9371927869829187059758) (lf 16577388711) (lf 16577388711)) (node (lf 65426915254343) (lf 141300532297796) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086666477846582) (lf 891802890871013412) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 87421711769739) (lf 7379409281792660979736) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325103) (lf 9372026963314640552008) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 7453223270889304653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243663455) (lf 9076743931454231822374) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 9076897090125446414440) (lf 13355786375)) (node (lf 1035927981531660455) (lf 8855364983772758523934) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769480) (lf 1157560353292206088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 8560027918612425900046) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 3309929) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670225) (lf 9150503889449974857772) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 17248321572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 7748380193164053757978) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295441541) (lf 7526956208386795044880) (lf 14295441541) (lf 14295441541)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 1157562556476244038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 9076707901557701165092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478020867438799962124) (lf 6198817663272125448220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564857) (lf 9298239989218691383372) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 111059801817096) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 111063962566726) (lf 1056895) (lf 1056895)))) (node (node (node (lf 84122371432583) (lf 3506497) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824393) (lf 7379517376979811090472) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416439435) (lf 1157540562351046668) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835670185) (lf 127552879132686) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87420906365067) (lf 3228021) (lf 87420906365067) (lf 87420906365067)) (node (lf 1523892) (lf 9298276000423524368428) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 1157555957258895398) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 1125984577425801242) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429905049) (lf 7527028265980833103888) (lf 14429905049) (lf 14429905049)) (node (lf 16845889723) (lf 9150485882748046737466) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 1157562558757945448) (lf 16711885013) (lf 16711885013)) (node (lf 69827243696219) (lf 108862791794726) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 86441664369572614550798350) (lf 7527055294175667142684) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 9372062995410194464846) (lf 1663171) (lf 1663171)) (node (lf 17114587355) (lf 9076743914961557405704) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 135254024044626) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379382255801213173892) (lf 3490121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 9298077839840896450600) (lf 1417261) (lf 1417261)) (node (lf 120960239378634) (lf 88520216051726) (lf 120960239378634) (lf 120960239378634)) (node (lf 200119438671916) (lf 9002902898769591320590) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 7600842271574581174410) (lf 3244411) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416622757) (lf 7600977388355065577518) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 14093918290) (lf 117661972979906) (lf 117661972979906)) (node (lf 1135043461982748852) (lf 7453232293481722200100) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1777817) (lf 7600977371862391160848) (lf 1777817) (lf 1777817)) (node (lf 12685058221) (lf 9298239979323086733370) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 7305550239107557474312) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052860663316666) (lf 7453376409769309945894) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319057) (lf 8855419025868775440412) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 9298276025712291807322) (lf 113812943986823) (lf 113812943986823)) (node (lf 1826977) (lf 9002749775282748817420) (lf 1826977) (lf 1826977)) (node (lf 3293455) (lf 945866977925742660) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 9076743951245441122378) (lf 1597575)) (node (lf 30239724216359) (lf 8043618172535514284062) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 10805641224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 6125012664882062114830) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006484530167821) (lf 3473761) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 855780697969049742) (lf 9371729710346070769708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 891801247240732698) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 738675005847797786) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114908697043081) (lf 918844288233209928) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388711) (lf 9372080992216517935150) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 141302814277700) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 1071946878650187812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073885339) (lf 9297870665461944008728) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 8855365009061525962828) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 9076536749378697986056) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 9076843010646034153510) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1368199) (lf 3506473) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 9371927861033094037534) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 738678858970333196) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642281) (lf 91268994875406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980976582794) (lf 3244397) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 8855364991469339918380) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 1157552658589745188) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011328954544) (lf 108861986488346) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14295670941) (lf 6420169578360718196752) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 9371846809433940754486) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1157559258209747018) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360920) (lf 9076743930354720194596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361549) (lf 7379409283991684235292) (lf 10537361549) (lf 10537361549)) (node (lf 1548473) (lf 9372081008709192351820) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 134149546344456) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 134153707094086) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 7379535391378320605224) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058123378647646346) (lf 1157560353560641548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150634525732254580904) (lf 137448483930126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325524299813) (lf 7379517380278345973806) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 557089) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 9224263834251578359834) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905031) (lf 7600833256674315042832) (lf 14429905031) (lf 14429905031)) (node (lf 4094124077) (lf 8043708259921224646714) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1157560360539963508) (lf 16711884953) (lf 16711884953)) (node (lf 13946306041455445950522) (lf 130853024677926) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 122606218076303) (lf 7600896313666168111132) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 9372026969911710318676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 9224416946743304585224) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 135255500439656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399556) (lf 3260747) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 9150512894450206359592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 909805195020738574) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 8560199055398266290190) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 7896134300734210031662) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369477) (lf 15972810785) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 7896134284241535614992) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 8855355999663247949896) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 9002650693891923230728) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389615733) (lf 9002902911963730853926) (lf 8389615733) (lf 8389615733))) (node (node (lf 160532187643941) (lf 9150666010240467468316) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486466157489772093634) (lf 9372081028500401651824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 9076545758776975998988) (lf 1810593) (lf 1810593)) (node (lf 3457297) (lf 1098993765584617540) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1122437) (lf 3178789) (lf 9076870052035007725642) (lf 1122437)) (node (lf 161631833538599) (lf 9371783745845017919518) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 891801246032773128) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 7453178238191565750286) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 8855256905078282829868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 1157555956453589018) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 8560027925209495666714) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7674638256168252850316) (lf 1135020368882270286) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 8855355988668131672116) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 141304022384708) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371723990) (lf 7748524313849688014884) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120409073868939) (lf 7822230218754297856024) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325151) (lf 9371900864724097204300) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 7305658325498614562824) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 13288128580) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3424565) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 9372080983420424912926) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459019851) (lf 10805673996) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621357445551554600) (lf 7748380186566983991310) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 1125990077601628196) (lf 7583965261) (lf 7583965261)) (node (lf 8255365235) (lf 130852219371546) (lf 8255365235) (lf 8255365235))) (node (node (lf 116560313417880) (lf 8043483056850111528976) (lf 116560313417880) (lf 116560313417880)) (node (lf 9150418326558640242840) (lf 8855401025763917086774) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 1157555960211685458) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 9076843009546522525732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230797) (lf 9297870667660967264284) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 9371909873022863589454) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 7748524298456525225992) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 127556905664586) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 7527172394363048755240) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996997) (lf 738678859104550926) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 1071934784022282254) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 3408249) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515701) (lf 7600896323561772761134) (lf 1515701) (lf 1515701)) (node (lf 5839167571) (lf 13288874054) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781667380) (lf 9003056027753991962650) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117659959230598) (lf 7527055287578597376016) (lf 117659959230598) (lf 117659959230598)) (node (lf 8389107765) (lf 8043735281518988918842) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 7748263089678137262088) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067163867) (lf 891803990382641190) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1318945) (lf 9297996768450533867548) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9298239994716249522262) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 78074720927756) (lf 778329) (lf 778329)) (node (lf 3195149) (lf 137454926381166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 96768634421388) (lf 9371909852132142661672) (lf 96768634421388) (lf 96768634421388)) (node (lf 61028197556295) (lf 945844441963970574) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253582) (lf 9224281842053018107918) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 44531361898505) (lf 3539327) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639143) (lf 9298086850338686091310) (lf 12416639143) (lf 12416639143)) (node (lf 64327672045637) (lf 17248977012) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511255) (lf 108862657576996) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3959660571) (lf 5829873772398985314328) (lf 3959660571) (lf 3959660571)) (node (lf 8523341883) (lf 8855365006862502707272) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 7305604282303086018568) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 8560199068592405823526) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692598437) (lf 7379454321087469649950) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 141302814277665) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105553) (lf 115458116829196) (lf 2105553) (lf 2105553)) (node (lf 3424537) (lf 1126035154961088580) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1351813) (lf 3326245) (lf 9076843034835289964626) (lf 1351813)) (node (lf 127005875314855) (lf 8855355976573503766558) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874766045382) (lf 1044923633363648520) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040911047) (lf 738668408778031118) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 7527172396562072010796) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297862) (lf 1125984577896005658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210993) (lf 91269800181786) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537345157) (lf 1144052856904466556) (lf 10537345157) (lf 10537345157)) (node (lf 8120639529) (lf 9298140896832749518900) (lf 8120639529) (lf 8120639529)) (node (lf 16577650899) (lf 1157552660871446598) (lf 16577650899) (lf 16577650899)) (node (lf 1144050110474928310) (lf 7748542328248197529636) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 981886983818403978) (lf 7896161310237346398232) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1056831) (lf 8855419052257054507084) (lf 1056831) (lf 1056831)) (node (lf 14832853197) (lf 8781397851398063046664) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 15972810820) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188972293469110281) (lf 3350935) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 89464347826477860678582280) (lf 7895990182247599030312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129207314784459) (lf 891801246301208588) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108474212521) (lf 9530015758) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1215997190170869775) (lf 3482023) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686353) (lf 9371927868729675431980) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 17248337958) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867123) (lf 909811792090791962) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282224793) (lf 7526983229984559317008) (lf 12282224793) (lf 12282224793)) (node (lf 12685107355) (lf 9372080996614564446262) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 1157562557281550418) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 9076897052742051069988) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870927) (lf 7527046286976412385308) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 9150666037728258162766) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 8560199052099731406856) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 137452510462026) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 9150485872852442087464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6241755205) (lf 9529729038) (lf 6241755205) (lf 6241755205)) (node (lf 8389533741) (lf 7453376396575170412558) (lf 8389533741) (lf 8389533741))) (node (node (lf 113811198828687) (lf 3506553) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 7600959373956556062766) (lf 16443220149) (lf 16443220149)) (node (lf 7718264915) (lf 13557047370) (lf 7718264915) (lf 7718264915)) (node (lf 136905641074869) (lf 9224480007033692536858) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028833030774792) (lf 9371765723749927010320) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107381) (lf 9150566947541339553850) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 6051171642093026263048) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578660539) (lf 1071947978161815590) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270353) (lf 9371864809538799108124) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 9372081014206750490710) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 90169349013516) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 945864778902454340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9298275998224501112872) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1098966829294845966) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 9076842997451894620174) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82209907429036952849072136) (lf 1135014319756378152) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292327) (lf 9298122879135705120814) (lf 12819292327) (lf 12819292327)) (node (lf 14832804051) (lf 16778215457) (lf 14832804051) (lf 14832804051)) (node (lf 69826975260727) (lf 130852890460196) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6107160603) (lf 9371648634557661675544) (lf 6107160603) (lf 6107160603)) (node (lf 4228243487) (lf 9150548940839411433544) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 9224065665972369047560) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 9224281855247157641254) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 99517413499013) (lf 9371720695450234617886) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 725156514947497992) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581)) (node (lf 3195163) (lf 9002956972751445442630) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 9076897071433748742214) (lf 1138821)) (node (lf 1026919682362613892) (lf 7379517371482252951582) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259970569) (lf 1157515273314795528) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 9076689873965052117004) (lf 1925315) (lf 1925315))) (node (node (lf 1206988891270283277) (lf 3375457) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 131403519221903) (lf 7895990184446622285868) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 10805788698) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407411798191) (lf 9224480000436622770190) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 114908697059465) (lf 927848737836482614) (lf 114908697059465) (lf 114908697059465)) (node (lf 2023607) (lf 9150666020136072118318) (lf 2023607) (lf 2023607)) (node (lf 65426781003847) (lf 141300800766020) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798705064518622036022) (lf 909817289648930852) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 102815008792731) (lf 7822131139562495524888) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 9298276015816687157320) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 7748371176069194350600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243663423) (lf 9224317884044176670758) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1171591) (lf 3326247) (lf 9224471042715391262824) (lf 1171591)) (node (lf 1035923583082487942) (lf 8855419026968287068190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044953874766045320) (lf 1157562552315494408) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9076870068535266164902) (lf 9002749776382260445198) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 3342697) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 9298077842039919706156) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 90170758561828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804336) (lf 8781397861293667696666) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295670937) (lf 7600743184681767469072) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1157540566511796298) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 9224281854147646013476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164982626875817996) (lf 6346391615862070296604) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564849) (lf 9372026965513663807564) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 115457848393736) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 115462009143366) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289447) (lf 8855256902879259574312) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478226456770) (lf 1157552656979132428) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150666052579048063176) (lf 130851414065166) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387275) (lf 3277173) (lf 96216999387275) (lf 96216999387275)) (node (lf 1523894) (lf 9372080991117006307372) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 1157559255793827878) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 8560181047596826542106) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224775) (lf 9150341744470226436112) (lf 12282224775) (lf 12282224775)) (node (lf 138001528610971) (lf 8043699252721969889338) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 1157559260625666158) (lf 14564368537) (lf 14564368537)) (node (lf 69827243696187) (lf 111061815083046) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 10551960982613844549646) (lf 7600842270470639566876) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1728707) (lf 9372081009808703979598) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 8781695088973470040072) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 137453047332946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 9371864816135868874792) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989769868) (lf 141296774184974) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 200118633070636) (lf 9076689875064563744782) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 7600842271574581174406) (lf 3277179) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685058213) (lf 8043699246124900122670) (lf 12685058213) (lf 12685058213)) (node (lf 119860996235458) (lf 17248698450) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043461982617780) (lf 7748380198661611896868) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14563877001) (lf 7896125277042280857616) (lf 14563877001) (lf 14563877001)) (node (lf 12685058205) (lf 9372026955618059157562) (lf 12685058205) (lf 12685058205)) (node (lf 121510733373595) (lf 7453124191697502322696) (lf 121510733373595) (lf 121510733373595)) (node (lf 1135045110511911098) (lf 7748524314949199642662) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 9372081016405773746266) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 91268860657676) (lf 1810649) (lf 1810649)) (node (lf 3375377) (lf 1107996566926999620) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 8781695125257353756746) (lf 1597579)) (node (lf 1324087980348211239) (lf 8855274911780210950174) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485861384) (lf 17248092168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 84671925010446) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176731410598) (lf 7822230229749414133804) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717255) (lf 1157536165243994138) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 7305649328194964455450) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114910844559501) (lf 1135017070347386952) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825655861) (lf 9371765743541136310324) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 141303216980036) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775308983) (lf 1107975676206022692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008776331) (lf 7527046284777389129752) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325175) (lf 9150512914241415659596) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 9224110701968642834440) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 9076897053841562697766) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 9150666011339979096094) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290627659) (lf 1157515273583230988) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129453998121) (lf 747675608032788494) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7527046286980775231620) (lf 3309933) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702673) (lf 9298086849239174463532) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 1157555957124677668) (lf 7583965263) (lf 7583965263)) (node (lf 7986913395) (lf 111061009776666) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295670917) (lf 6862891436130552741904) (lf 14295670917) (lf 14295670917)) (node (lf 12416524441) (lf 9371864823832450269238) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1157560357721391178) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360888) (lf 9224317882944665042980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861595) (lf 7600770212876601507868) (lf 12684861595) (lf 12684861595)) (node (lf 1548465) (lf 8855392031758801862734) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 135249057988616) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 135253218738246) (lf 2105597) (lf 2105597)))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 8043618178033072422952) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 1157562552583929868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579047833768) (lf 891790796243107854) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938927759) (lf 3277175) (lf 96217938927759) (lf 96217938927759)) (node (lf 1387172460931514421) (lf 7600878309163263246382) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948497) (lf 1318980) (lf 16174948497) (lf 16174948497)) (node (lf 13724936103172250681428) (lf 9002956948562189631514) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 100066162573446) (lf 7822194185559232315408) (lf 100066162573446) (lf 100066162573446)) (node (lf 8389107771) (lf 8855364999165921312826) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1157562559563251828) (lf 1794139) (lf 1794139)) (node (lf 13946297033705831219258) (lf 134151559610406) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 12819095695) (lf 8043618171436002656284) (lf 12819095695) (lf 12819095695)) (node (lf 178125984563269) (lf 9298276022413756923988) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 9003083039456151584776) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 137454523727976) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3293515) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 8855392010868080934952) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 909805198712061966) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 8781559984283183562766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854093) (lf 3359103) (lf 26939175854093) (lf 26939175854093)) (node (lf 1396149973103861798) (lf 8043708253324154880046) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 51132995625029) (lf 15973228654) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511283) (lf 9076545771971115532324) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 2080612379) (lf 8855364976076177129488) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 9076437670186895654920) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732084797) (lf 9076689888258703278118) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 160532187676709) (lf 9298239962830412316700) (lf 160532187676709) (lf 160532187676709)) (node (lf 7896134315035445444742) (lf 9372081032898448162936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777873) (lf 9395798028) (lf 1777873) (lf 1777873)) (node (lf 3490065) (lf 1108000964973576260) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 11074084997) (lf 3195173) (lf 9224444004624952574026) (lf 11074084997)) (node (lf 100617059377319) (lf 7600959365160463040542) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 1157533965012746248) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 9002704740385986658318) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 3195235) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 9371765739143089799212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439662223) (lf 1157559254988521498) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 9002749782979330211866) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850312) (lf 1144027568137027662) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 1157536168196784198) (lf 14967038163) (lf 14967038163)) (node (lf 1144050661371723958) (lf 8560181053094384680996) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 837756402579759242) (lf 9371765728147973521432) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516157) (lf 8855401037858544992332) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 7453232278088559411208) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 13556596804) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 8855211866882985787432) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 17248124940) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 8781397854696597929998) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43432789811215) (lf 3309935) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 9298113870836938735660) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157562554194542628) (lf 7583965257) (lf 7583965257)) (node (lf 7986896979) (lf 134150754304026) (lf 7986896979) (lf 7986896979))) (node (node (lf 116560313385092) (lf 6346391609265000529936) (lf 116560313385092) (lf 116560313385092)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1108000964973576225) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 9224416962136467374116) (lf 2056315) (lf 2056315))) (node (node (lf 12684861581) (lf 9371657643955939688476) (lf 12684861581) (lf 12684861581)) (node (lf 1515681) (lf 8855419053356566134862) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 8560181037701221892104) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 130855440597066) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289417) (lf 7600959370658021179432) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336231399437) (lf 747675606019481614) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1098956382189158414) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198697611) (lf 3424633) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187381) (lf 8043618181331607306286) (lf 16443187381) (lf 16443187381)) (node (lf 6107603027) (lf 17248600134) (lf 6107603027) (lf 6107603027)) (node (lf 139104933028053) (lf 9076843004048964386842) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959279750) (lf 7895990169053459496976) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094009373) (lf 8855392020763685584954) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 8559919828922833928200) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067163835) (lf 909818389160558630) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 270367) (lf 9371783744745506291740) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 9372026971011221946454) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 84671790792716) (lf 761937) (lf 761937)) (node (lf 3244301) (lf 135256305746036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624270987) (lf 3195219) (lf 13624270987) (lf 13624270987)) (node (lf 103365905588364) (lf 8855419032465845207080) (lf 103365905588364) (lf 103365905588364)) (node (lf 43435743043599) (lf 945833995731091470) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 9002956941965119864846) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 44533509398537) (lf 878288798956634136) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515703) (lf 9371873826633658515502) (lf 1515703) (lf 1515703)) (node (lf 12544308438262711230546) (lf 16509747233) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511223) (lf 111061680865316) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6107144219) (lf 6862891440528599253016) (lf 6107144219) (lf 6107144219)) (node (lf 4228309039) (lf 9150512912042392404040) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 7748326140072920563720) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 8781559997477323096102) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517145063557) (lf 9150341752166807830558) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 141303619682337) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 127552744914956) (lf 1712289) (lf 1712289)) (node (lf 3473689) (lf 7748542346939895201862) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 9597689991) (lf 3162407) (lf 9076897078030818508882) (lf 9597689991)) (node (lf 127004935774343) (lf 9298077834343338311710) (lf 127004935774343) (lf 127004935774343)) (node (lf 972891882211819656) (lf 1157552656710696968) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911015) (lf 7305649321597894688782) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3342691) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703087) (lf 7600977387255553949740) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 1157516374705487908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 747682205102555162) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12147990681) (lf 5756068777307456864272) (lf 12147990681) (lf 12147990681)) (node (lf 8120639513) (lf 9150666023434607001652) (lf 8120639513) (lf 8120639513)) (node (lf 14967038151) (lf 1157555959406379078) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 8560199067492894195748) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952621706) (lf 8855419023669752184856) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466993) (lf 9150566957436944203852) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 9076545756577952743432) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 16375513156) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1188989885655154697) (lf 3408193) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 89464347826477860678565896) (lf 8855220874082240544808) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410282221707) (lf 1157533965281181708) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803273) (lf 108861181181966) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1216014782356914191) (lf 3506545) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12550856885) (lf 9150666019036560490540) (lf 12550856885) (lf 12550856885)) (node (lf 14027448521) (lf 141298384797734) (lf 14027448521) (lf 14027448521)) (node (lf 66528306159669) (lf 945840589646626842) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429708441) (lf 7895918111459421437968) (lf 14429708441) (lf 14429708441)) (node (lf 16845873339) (lf 7527172404258653405242) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 1157555961688080488) (lf 16711885015) (lf 16711885015)) (node (lf 68727732068443) (lf 9224471005331995918372) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 52228882915343) (lf 9371720694350722990108) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 9298239990318203011150) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 8781559980984648679432) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 127557442535506) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 9298059825442386935848) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167947789) (lf 10805690382) (lf 5167947789) (lf 5167947789)) (node (lf 7583932461) (lf 7748524301755060109326) (lf 7583932461) (lf 7583932461))) (node (node (lf 6420178585566483398790) (lf 3539321) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482917) (lf 8855337970971087274030) (lf 1482917) (lf 1482917)) (node (lf 12470512453668972429395) (lf 17248632906) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104664461493) (lf 91270471270436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028833030774792) (lf 8043618164838932889616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107373) (lf 9298140900131284402234) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 6124958618387998687240) (lf 121510733439179) (lf 121510733439179)) (node (lf 138004481663163) (lf 1098969576328691750) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319071) (lf 8043708243428550230044) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 9150666044325327929434) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 7748371178268217606156) (lf 1827033) (lf 1827033)) (node (lf 3211535) (lf 1071965570347876420) (lf 3211535) (lf 3211535)))) (node (node (node (lf 24740957921293) (lf 3490133) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770711055) (lf 9372062974519473537064) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1157559254183215118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 9224416950041839468558) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849055752) (lf 981891932693938220) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564855) (lf 9371909855430677545006) (lf 1564855) (lf 1564855)) (node (lf 16443416787) (lf 16778535034) (lf 16443416787) (lf 16443416787)) (node (lf 65428660084791) (lf 134151425392676) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 50031738740763) (lf 6420178589958019465240) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 8855419050058031251528) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 90169080578056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 8560235097389424853030) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125906229436549) (lf 7379481342685233922078) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1157502079175065608) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 137448349712396) (lf 1925349) (lf 1925349)) (node (lf 3277083) (lf 9076743949046417866822) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 1597573) (lf 3473693) (lf 8560235117180634153034) (lf 1597573)) (node (lf 1026919682631049348) (lf 9371765731446508404766) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874249) (lf 1157516372826439688) (lf 57729796874249) (lf 57729796874249)) (node (lf 128658297356482) (lf 9076842996352382992396) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 1207006483456327693) (lf 3408225) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 131403384938639) (lf 8855220876281263800364) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 17248239642) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 6125057707475405668378) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114910844559503) (lf 1144021519950659638) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819292327) (lf 9298239972726016966702) (lf 12819292327) (lf 12819292327)) (node (lf 12617996333166656897094) (lf 141301337702468) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 13798732086116386258998) (lf 945846087204765732) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 102814874558603) (lf 8043492068447412797464) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325179) (lf 9372062992111659581512) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 8560027915313891016712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975227967) (lf 8781695105466144456742) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 9224480049914646020200) (lf 11208351879)) (node (lf 1035927981128999046) (lf 9150566932148176764958) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 1157503178955145228) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 9076536752677232869390) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 3178861) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 9371864818334892130348) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 141298250580004) (lf 1712209) (lf 1712209)) (node (lf 1153054011731607728) (lf 9224119719063502241818) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12147990661) (lf 7822104113566684741648) (lf 12147990661) (lf 12147990661)) (node (lf 12416622761) (lf 8855337975369133785142) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1157552661139882058) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 8560235096289913225252) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 6641539521041959993372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 9298276018015710412876) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 127552476479496) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 127556637229126) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335497) (lf 9150404808059149271080) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043708269824413548682) (lf 1157555955514064908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052579048063144) (lf 134149948997646) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431691) (lf 3309941) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 7600869301964008489006) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157560355305472038) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 8781541976481743814682) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429708423) (lf 6420241635954756255760) (lf 14429708423) (lf 14429708423)) (node (lf 16845856923) (lf 8855355991966666555450) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 1157560360137310318) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 115459861659686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10671579279) (lf 7895990175650529263644) (lf 10671579279) (lf 10671579279)) (node (lf 46734412161093) (lf 9298140914424935563348) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 9003056017858387312648) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 130857453863016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009381) (lf 7896134297435675148328) (lf 4094009381) (lf 4094009381)) (node (lf 990906280989769868) (lf 891801246435426318) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 200119438377004) (lf 9224263827654508593166) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443154597) (lf 8855355985369596788782) (lf 16443154597) (lf 16443154597)) (node (lf 119861130453186) (lf 15570108449) (lf 119861130453186) (lf 119861130453186)) (node (lf 1117027413064843444) (lf 8560036937906308562980) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12416393353) (lf 9298077826646756917264) (lf 12416393353) (lf 12416393353)) (node (lf 16980091061) (lf 9372080998813587701818) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139035) (lf 7748272096877392019464) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052309766652090) (lf 8560181054193896308774) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 29140078370853) (lf 9298140883638609985564) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 9298276037806919712880) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810641) (lf 747674508521160716) (lf 1810641) (lf 1810641)) (node (lf 3408145) (lf 1126010965704917060) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 106661890015364) (lf 3490079) (lf 9003056054142271029322) (lf 106661890015364)) (node (lf 161631296618535) (lf 9150422816960100646942) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035271) (lf 88519813398536) (lf 128107132035271) (lf 128107132035271)) (node (lf 134155989721252) (lf 693632412504244238) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071953480082833550) (lf 9150395803058917769260) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 113813078204559) (lf 1157540563290570778) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 7453223280784909303834) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 114910844559497) (lf 1117004870861127756) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655833) (lf 8043618184630142189620) (lf 3825655833) (lf 3825655833)) (node (lf 14564384979) (lf 141303619682372) (lf 14564384979) (lf 14564384979)) (node (lf 140204310192311) (lf 1125990074983940132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194820747) (lf 8855211858086892765208) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819226783) (lf 9298086866831360507980) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 91268592222216) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889967) (lf 9224471006431507546150) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 9298239963929923944478) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 1157516373094875148) (lf 181424653697099) (lf 181424653697099)) (node (lf 66527500509225) (lf 7305658328797149446158) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980976582788) (lf 3211631) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 9371873825534146887724) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 1157559255659610148) (lf 5436465169) (lf 5436465169)) (node (lf 8255348851) (lf 115459056353306) (lf 8255348851) (lf 8255348851))) (node (node (lf 98966516727940) (lf 7600761199080276983824) (lf 98966516727940) (lf 98966516727940)) (node (lf 16711622825) (lf 7896134305132256542774) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1157562556744679498) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 8781695104366632828964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832345243) (lf 8043492070646436053020) (lf 14832345243) (lf 14832345243)) (node (lf 1548449) (lf 8855401038958056620110) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 137448081276936) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 137452242026566) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 8855274917277769089064) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 725164211931660302) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 909805195021025294) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124972175) (lf 3309943) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 7896026214343152943150) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 2105412) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 9076743924857162055706) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 117658348617862) (lf 7895981161854204739600) (lf 117658348617862) (lf 117658348617862)) (node (lf 4094074925) (lf 9298086856935755857978) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 1157562559697469558) (lf 67626206978123) (lf 67626206978123)) (node (lf 13946306040905085960250) (lf 135251071254566) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 14966579343) (lf 8855274910680699322396) (lf 14966579343) (lf 14966579343)) (node (lf 178126521434181) (lf 9372081013107238862932) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 9076870015751124008968) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 134156391448686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403029131) (lf 3342667) (lf 10403029131) (lf 10403029131)) (node (lf 846773498580074636) (lf 8855401018067335692328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028331806795) (lf 1157536164438687758) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856700463) (lf 9002920913168100835342) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 3383707) (lf 44531361898509) (lf 44531361898509)) (node (lf 1396180759832100919) (lf 8855364992568851546158) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 64327135158341) (lf 17248927854) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440377431) (lf 9224119724561060380708) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9298077857433082495048) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 84671522357256) (lf 138003676356811) (lf 138003676356811)) (node (lf 8389615709) (lf 9224263840848648126502) (lf 8389615709) (lf 8389615709))) (node (node (lf 1315079681447624741) (lf 9372026939125384740892) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486430125394151096454) (lf 17247535137) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105561) (lf 108861046964236) (lf 2105561) (lf 2105561)) (node (lf 3375385) (lf 1126015363751493700) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1155205) (lf 3227941) (lf 8781695129655400267858) (lf 1155205)) (node (lf 96218610196615) (lf 9150485867354883948574) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 1157536164036034568) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 9076491716680959082510) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 3228003) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 7527109346167288709164) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1107974029354909722) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211049) (lf 9076536759274302636058) (lf 7584211049) (lf 7584211049))) (node (node (lf 7674638256168252833928) (lf 1135039060579942512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 8855364995867386429492) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 1157540566243360838) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 9002902910864219226148) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 981871590655615114) (lf 8043618169236979400728) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516153) (lf 9150548943038434689100) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 7748380183268449107976) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388927) (lf 14093533252) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 7379481348182792060968) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206509478091) (lf 88520081833996) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 9002758783581515202574) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863553039) (lf 3375473) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879653521) (lf 8855419034664868462636) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 11140382753) (lf 5436416017) (lf 5436416017)) (node (lf 8255332435) (lf 135250265948186) (lf 8255332435) (lf 8255332435))) (node (node (lf 116560313417860) (lf 6862900443329807499280) (lf 116560313417860) (lf 116560313417860)) (node (lf 67624059232283) (lf 9372026953419035902006) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 1108000965712068690) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979507) (lf 9076870031144286797860) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 14832345229) (lf 6420223628153316507676) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 9298140911126400680014) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 8781541966586139164680) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 134153975529546) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 6789194545579406164104) (lf 7896107275837910876200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996941) (lf 747675612126429198) (lf 5167996941) (lf 5167996941)) (node (lf 137454927306954) (lf 1107963581578117134) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 8855274920576303972398) (lf 12685058213) (lf 12685058213)) (node (lf 7718215763) (lf 13556596769) (lf 7718215763) (lf 7718215763)) (node (lf 139104933028021) (lf 9224416956638909235226) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1253401) (lf 9371729694952907980816) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 8855401027962940342330) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 9002641686692668473352) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067032763) (lf 945847186716393510) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 8855355975473992138780) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 9298276023513268551766) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 693631312992616460) (lf 729169) (lf 729169)) (node (lf 3293453) (lf 137455329034356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624369291) (lf 3277139) (lf 13624369291) (lf 13624369291)) (node (lf 103365704188044) (lf 9298239969427482083368) (lf 103365704188044) (lf 103365704188044)) (node (lf 61029271330891) (lf 1157552657113350158) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648379043718479918) (lf 9076743918260092289038) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82208726765350394861289480) (lf 927848735823216664) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16577405111) (lf 8855401021365870575662) (lf 16577405111) (lf 16577405111)) (node (lf 14564368595) (lf 16510099574) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 115459727441956) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 7895909108658213191704) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 9371873840927309676616) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 8559982879317617229832) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 9002920926362240368678) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125906229469349) (lf 7527046288075924013086) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 141304022384673) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 130851279847436) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490073) (lf 8560199086184591867974) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1122439) (lf 3211559) (lf 9224471030620763357266) (lf 1122439)) (node (lf 127005875364007) (lf 9371864810638310735902) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747592) (lf 1157555955245629448) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781959) (lf 7453223274187839537166) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 3178857) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 8043699245025388494892) (lf 3288703017) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 11006148641) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 7305658335394219212826) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295474329) (lf 5829855753602429288464) (lf 14295474329) (lf 14295474329)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 1157559257941311558) (lf 16577716439) (lf 16577716439)) (node (lf 66528440393833) (lf 8781559996377811468324) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9298140910026889052236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 9127362568) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 16509747268) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188989886728896521) (lf 3440961) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 92919941079177) (lf 9150368779262130241576) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243915) (lf 1157536164304470028) (lf 129206375243915) (lf 129206375243915)) (node (lf 136905372803241) (lf 111060204470286) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1216014783430656015) (lf 3539313) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12483739828) (lf 9298239971626505338924) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 1157536166049300518) (lf 16174948559) (lf 16174948559)) (node (lf 68727329415253) (lf 1044919782925172762) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175623) (lf 8043492064049366286352) (lf 12282175623) (lf 12282175623)) (node (lf 138001394393243) (lf 8043681238323460374586) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 1157559260223012968) (lf 14564384921) (lf 14564384921)) (node (lf 68727732068411) (lf 9224480012531250675748) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 52231030431771) (lf 6715398554930970476572) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 9372026966613175435342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 9002920909869565952008) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 130855977467986) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261243017) (lf 3375433) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 9371846801737359360040) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 9530515470) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389238829) (lf 8560181040999756775438) (lf 8389238829) (lf 8389238829))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 9150485876150976970798) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 14093533217) (lf 120410953392339) (lf 120410953392339)) (node (lf 134705544077493) (lf 747687702660694052) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253513) (lf 7600959357463881646096) (lf 1253513) (lf 1253513)) (node (lf 12685107357) (lf 9371927876426256826426) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 78074452492296) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663447770) (lf 1107976775717650470) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1319069) (lf 8043744272225569259548) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9298239996915272777818) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 8560027917512914272268) (lf 1827025) (lf 1827025)) (node (lf 3244303) (lf 1098987168514752580) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 9372080988917983051816) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1157560353694859278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 9224443971639603740686) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 927848737299611694) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577454263) (lf 9150566940944269787182) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 17249026170) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975031351) (lf 135250937036836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6107389979) (lf 6641539518842936737816) (lf 6107389979) (lf 6107389979)) (node (lf 8523341855) (lf 9150566955237920948296) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 738665110243147784) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 8781596026274342125606) (lf 2089087) (lf 2089087))) (node (node (lf 810742502202318980) (lf 7600842271570151194654) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 639585916092006408) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 945832893065232396) (lf 1876163) (lf 1876163)) (node (lf 3293467) (lf 8781695123058330501190) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 1138823) (lf 3522845) (lf 9002956974950468698186) (lf 1138823)) (node (lf 1368103) (lf 7600896314765679738910) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 9127075848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 6051225688587089690638) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006484530069517) (lf 3440993) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 131404458745999) (lf 9297942734051098345516) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 141297579491354) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 90170288537626) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 981891933633462330) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577454263) (lf 9372062977818008420398) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822162) (lf 127554154201156) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672215) (lf 1044925280483311652) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603019) (lf 9150296712871999160344) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292335) (lf 9372081006510169096264) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 8781388844198808289288) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 9003056034351061729318) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 9224480056511715786868) (lf 13355835527)) (node (lf 1035927981531652230) (lf 9298140884738121613342) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081294923) (lf 725164211797442572) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 9224110705267177717774) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046280383705464964) (lf 3195245) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 7822347323339725979692) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 1157536165915082788) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 10335322138) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295474309) (lf 5829873768000938803216) (lf 14295474309) (lf 14295474309)) (node (lf 12416622745) (lf 9150485880549023481910) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 1157555959674814538) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554793) (lf 9002956954059747770404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164998020239958028) (lf 6862900449926877265948) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105535) (lf 9372062994310682837068) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 130851011411976) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 130855172161606) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001325703) (lf 3178821) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160359) (lf 9371765736944066543656) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634004080183119200394) (lf 1157559254048997388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 135249460641806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365063) (lf 3211639) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 8043591159733843034158) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1157562554328760358) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 9002902905366661087258) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905055) (lf 7527046280379342618640) (lf 14429905055) (lf 14429905055)) (node (lf 1126004373065261210) (lf 9298077849736501100602) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 1157562559160598638) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445950554) (lf 127554489745446) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 14966579355) (lf 9371765730346996776988) (lf 14966579355) (lf 14966579355)) (node (lf 1459212463857270853) (lf 9298239993616737894484) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 9076842994153359736840) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 134155988795496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767399558) (lf 3244363) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020201997) (lf 8855364989270316662824) (lf 3020201997) (lf 3020201997)) (node (lf 120960239378572) (lf 1157533965415399438) (lf 120960239378572) (lf 120960239378572)) (node (lf 1957999) (lf 7748542316153569624078) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 17248878696) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 8781397866791225835556) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119309428007049) (lf 9371864802941729341456) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 8043699260418551283784) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 8559928836122088685576) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 8781541983078813581350) (lf 2072701) (lf 2072701))) (node (node (lf 160531650773029) (lf 9371927859933582409756) (lf 160531650773029) (lf 160531650773029)) (node (lf 127007486173319) (lf 9372063014101892137072) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105565) (lf 7305658327697637818380) (lf 2105565) (lf 2105565)) (node (lf 3440913) (lf 1044950569250865220) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 9463472261) (lf 3522847) (lf 9076843030437243453514) (lf 9463472261)) (node (lf 161631833489447) (lf 9297996769550045495326) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614601) (lf 141296371531784) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 7305604285601620901902) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731410574) (lf 9297969755648862617644) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 1157552657918656538) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 7748371185964799000602) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674566190327676371080) (lf 1117005970372755534) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 7527172400960118521908) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 141303753916484) (lf 14564384967) (lf 14564384967)) (node (lf 135805189939383) (lf 7453376408669798318116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120409073901723) (lf 7600842268271616311320) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 8855392030659290234956) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 747672309497905160) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824415) (lf 9224480013630762303526) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 9372026940224896368670) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 9395511308) (lf 181425459003467) (lf 181425459003467)) (node (lf 1621361844068098088) (lf 7453232281387094294542) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 8855392013067104190508) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 1157560355171254308) (lf 5436448841) (lf 5436448841)) (node (lf 7852679251) (lf 127553684439066) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558702772356) (lf 7895909104260166680592) (lf 116558702772356) (lf 116558702772356)) (node (lf 16711622809) (lf 9371900852629469298742) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1157552661676752978) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302006923448) (lf 9003056033251550101540) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914386186381) (lf 9150296715071022415900) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 9150548944137946316878) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 945830694041976840) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 115462277578826) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160357) (lf 9150422822457658785832) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458688581) (lf 1157509776159227918) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846282987) (lf 945833992576860174) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198713999) (lf 3375481) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622757) (lf 9150404811357684154414) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 13288128545) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272185396) (lf 9224317877447106904090) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 117659959279768) (lf 7379481334988652527632) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094074909) (lf 9371873833230728282170) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 76974940848136) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 137450094542886) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8191210140627843104910) (lf 9150422815860589019164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 9150666042126304673878) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 9224470989938833129480) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 135255903092846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3359055) (lf 13624254603) (lf 13624254603)) (node (lf 103365905588388) (lf 9150548923247225389096) (lf 103365905588388) (lf 103365905588388)) (node (lf 52232104534087) (lf 945833992576573454) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826438094895) (lf 9076707889463073259534) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 3506559) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544570728486) (lf 9150512897748741242926) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327403610181) (lf 16375513121) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440377399) (lf 11006410788) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 50029859676187) (lf 9372080975723843518480) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 9371864833728054919240) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 693629113969360904) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389615677) (lf 7748542329347709157414) (lf 8389615677) (lf 8389615677))) (node (node (lf 99517413531813) (lf 9372080982320913285148) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 141300800765985) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777825) (lf 111060070252556) (lf 1777825) (lf 1777825)) (node (lf 3408153) (lf 1108019656671526980) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 11074117765) (lf 3309861) (lf 9003056058540317540434) (lf 11074117765)) (node (lf 127005338443943) (lf 7600977379558972555294) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035209) (lf 1157540562082611208) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 90169483231246) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 3260771) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719405) (lf 8043618180232095678508) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 1125984577425514522) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211025) (lf 9224110711864247484442) (lf 7584211025) (lf 7584211025))) (node (node (lf 679963) (lf 1144046259834699888) (lf 679963) (lf 679963)) (node (lf 3825541145) (lf 8855419039062914973748) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 1044943976006484038) (lf 14430134471) (lf 14430134471)) (node (lf 1117028512710705334) (lf 9076689887159191650340) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 981886983952629915) (lf 9371864807339775852568) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 9298122895628379537484) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 8560036922513145774088) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099734106334) (lf 15570108484) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3506487) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7600842277067709333544) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 141296639967244) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899593) (lf 9224119712466432475150) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 9298140892434703007788) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 11141390374) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 137449289236506) (lf 2007157) (lf 2007157))) (node (node (lf 10671562887) (lf 7379409277394614468624) (lf 10671562887) (lf 10671562887)) (node (lf 67624193450011) (lf 9372062982216054931510) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 1157560358258262098) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 9224443983734231646244) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615939724) (lf 9150341751067296202780) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 9371927887421373104206) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 7748542312855034740744) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 135253487173706) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 8855337967672552390696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448837) (lf 1157516373229092878) (lf 5436448837) (lf 5436448837)) (node (lf 8389533773) (lf 1125977980356034574) (lf 8389533773) (lf 8389533773))) (node (node (lf 113811198697607) (lf 3473785) (lf 113811198697607) (lf 113811198697607)) (node (lf 1548469) (lf 9371783754641110941742) (lf 1548469) (lf 1548469)) (node (lf 6107619411) (lf 13557309514) (lf 6107619411) (lf 6107619411)) (node (lf 136905641205941) (lf 9224470999834437779482) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1261056277933719577) (lf 7379517363785671557136) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107741) (lf 8855419042361449857082) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 9076428662987640897544) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578791611) (lf 1044926379994939430) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270361) (lf 9298077833243826683932) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 9372062999808240975958) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 6125057699778824273932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326221) (lf 137455463252086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 909811796654784651) (lf 3293523) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 846773498580074636) (lf 9372026945722454507560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 1157555955648282638) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 8781695092272004923406) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072140) (lf 981891932425502760) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 9150548926545760272430) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 17248993398) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975260759) (lf 127554355527716) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3959676955) (lf 8043483061248158040088) (lf 3959676955) (lf 3959676955)) (node (lf 8523341879) (lf 8855401035659521736776) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 9002704737087451774984) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 9076707902657212792870) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905424130181) (lf 7822194193255813709854) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964805) (lf 137449759055994) (lf 48933166964805) (lf 48933166964805)) (node (lf 2900082) (lf 134149814779916) (lf 2900082) (lf 2900082)) (node (lf 3522841) (lf 8560235114981610897478) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11208302727) (lf 3227943) (lf 9224480037820018114642) (lf 11208302727)) (node (lf 819750800968704134) (lf 8043708244528061857822) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1044953874296258696) (lf 1157559253780561928) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781927) (lf 7748371179367729233934) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 8855355984270085161004) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 11007172644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074417) (lf 7453232287984164061210) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147957893) (lf 6641512492847125954576) (lf 12147957893) (lf 12147957893)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 16577650887) (lf 1157560357452955718) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393817) (lf 9002920925262728740900) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 33537051025421) (lf 9372080980121890029592) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 9150666036628746534988) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 108860778528776) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 16778215492) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728962057) (lf 3473729) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104447402149) (lf 9371729708147047514152) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314800843) (lf 945844441829752844) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 115458251046926) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014783430770703) (lf 3178869) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1491124) (lf 9372026947921477763116) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 1157552658723962918) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415221) (lf 1098962979258925082) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429659271) (lf 6346436645261274316816) (lf 14429659271) (lf 14429659271)) (node (lf 12819325083) (lf 8855337977568157040698) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 1157560359734657128) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 11140628518) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 6862972507520915324956) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1630403) (lf 9298276019115222040654) (lf 1630403) (lf 1630403)) (node (lf 14967070927) (lf 9076707886164538376200) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 134154512400466) (lf 3482023) (lf 3482023)))) (node (node (node (lf 6198790635083801870468) (lf 3457353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 8855355982071061905448) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849485) (lf 17248141326) (lf 121509793849485) (lf 121509793849485)) (node (lf 200119438671948) (lf 8781541969884674048014) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007221) (lf 9371846805035894243374) (lf 2007221) (lf 2007221)) (node (lf 981902380739748034) (lf 14094180434) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135043461982748884) (lf 7305658340891777351716) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1515673) (lf 9150485859658302554128) (lf 1515673) (lf 1515673)) (node (lf 16980091067) (lf 9150666026733141884986) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 639585918440816648) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052860663447738) (lf 1125991174495567910) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319065) (lf 8855401011470265925660) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 9372026973210245202010) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105567) (lf 8781388846397831544844) (lf 2105567) (lf 2105567)) (node (lf 3260687) (lf 1107994367903711300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 42334217707533) (lf 3424599) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567662002190) (lf 7527055302971760164908) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 1157562552718147598) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 9076897040647423164430) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 97316511015053) (lf 1135014320159031342) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499303) (lf 9298140893534214635566) (lf 1499303) (lf 1499303)) (node (lf 1761367) (lf 108862456250436) (lf 1761367) (lf 1761367)) (node (lf 13798732086666477846614) (lf 137449960325156) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 10404369013426501156891) (lf 6862900447727854010392) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325111) (lf 9298239987019668127816) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243729007) (lf 9002956955159259398182) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1026919682631073957) (lf 8043564129339985739806) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120437257) (lf 639585922534457352) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 8560181039900245147660) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9003056051943247773766) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p35088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe72509c6950ce927ee50980b5016627ea509ca1301622b62889c25504be1854113511183de097a887c3bf07c20032886c49b09421944344510b8caa1812884c06d0145441e3e1888ea20b1ef446951038bae20044748884a2030854144487991d221e2445c7c11116175a475c8ed11d543fe79585551e4543f612e802d0841328e6528ca3077943ee1a082f905851906320873098572624362898698530abc1b081ef185630a41de4cb1996232cc1de50f9834e0b3440188d5106143de65b8cb9077943ae32790eaa06b40d481f50f58d3e1a2a879c2db025943c61c08346a13b17dc84e820ca1df1f7442b50eda0622192875c6190c09437e1ab90dea1d3185c30250e7903e1f7646487dca1cb1e3430b8718a1c7193c30250e18c32184c79643e9877e0fa23c5c7a10f15437e3d18595073a069c41d90dd91d2200286dc7a70d360e7445b88b9107d436646488e09bc30b6c16f8de0a1af23b443e48b5916a23b443748a591ba2292868c2e50409433e30b8716a05b1ebc3d587a9178619ac5dd4a878f562a1c5734a4f84fa317a526c3b9074e19441454a498be2179c00e800d001e119a3dac7af0f5a293c524862714991ece10387af0f561ea41dc83a70f6a193c3ae854b205a1a1c344846904f20a2406c80d7092a12443d950cba15e0f5a42cc88110b11ece66d8cd3086221943d9881d10aa0f6c10884ff05ce054a816cc850f6a185c8168cf6a1870b6c10150c18dea18b41ec502d8f6a193c3d587a9074e081c1dc87af21961a3414482790eba17e430790c12186179c2ef857d19ce186430087ad219e434438e8cf120ee1b84650902d058a435610681e921a7424440d50d180d6081c3d685f10bda0ee41da8023001a1064666801707f240b412b8a58a19f422c678871d1866336c3d685f10bda179c20c8463199a0fe42298b6aa19b057409750cb8f6a193c3d587a90eba152c30790c12186339c2348cdb219310c443290c78f6621541eb90c587f23332861c117218542a63d787ad2151430e3da864f0f561ea43ae857319c543063da861919a542fe83183d68f731ee441150bd90460f6c85dc7b910b51f6e46f87daa17317c42ef8573093642de28b802b02a542d60098200a16711cc82950b18f5e1eb4321864507e608a41eb820d215f21644408820a15b183c32150ab80320032599c7af0f5a18ac3168b3290e721cc1ed50a98c5618b45e7487390aa237c4395053a0a617da563c8c910cd1ed63d587a9158e1ed43ae48198f7220623dac7b5214f338c08b8c84825704ac00650a5803a0032851c88110ed21d64588874a14300ac1f6509f8bee427640e88df1125426e11881e8a13309f410847b5958e15cc3da509787f20f5a84ac0190269424e22a908ea123237440847cf91ba1f3a847c7b7085d423657e8866a1171eb43d584fb0dbd422602281128f6b1ed4676508781fa006c837c06b01bd1ed6837854b0f69421637e8b06a1070c0c38a47b599b61ed466650778f5a1eac830c2dd0dc1414e44c907908612a1e3d787ab20a62a1a3dac5f908a24184217907719e2219c30887b519ee420644a903ea0df0f0c2a587af0f5a1814676906f0c0e18246668cdb20fe328467883f308a2192c217822910c6219c3d887b51022211c44a81e9079e1b042fb507f88a241f6217907ba0b60f2a83cc88110d541be837902d0a96182c83bc5e70be211843d787ad0f56336c6738cf1199a1a542288ba1173e10bc83ac6b90f6f21ac2fb87b7113141be3d787ad0f5617c42f3906f0c16118466d8ce719e2333434a845117422e7c52f86c503ea2c42837c3b50772081c12b83af04de1ebc3d585f10bce339c34a8a7514661974835c46114bd2b1e3d587a90ca62b1c3b08cdb20d622543da886720dd41ce0359071804e0032837c54b085e41b62288ccca0d7336c2f385df0afa152c2ff85fb0f5a1ea4676906119e240fc67b871120aa13fc669906988e2419e218906587b6418e8208864a0c31eb43d586df09ce333482fc45120bb10bc1e7905b90c6416646e8846a0ab1eb43d485150e21414e3d787ab0cb619745824a87950e195c5424ac78ca61d6c66d8ac7190a414c2ff87a90f5a1c4c10383a707720a2c2fd8cf119ee33b481f8891112622543d887b30f6a204440e886720b641546198455085e10b481e84712072334a82ac60320aa005c82c505b8f5e1eb4114864519ce1a5438e8b3304122c0a82ccced041a09f462f806b20af008c00650558bfe17ec65082bf058a07a43d787ad0452191481650538bf641463d687ab05be1b82827c00f0c064136035904b80360032824c06b0019411e22883cea07f1aac2fb4ac78bf61eac3d682bb0dc2180c5638cf1060640fc272903909fe33dc6768cd30d5640cc822c5f707b6410e449904191be215281fcc8519b640f62aa8ce2a06740cc669503b8f6a2bae44a85f6958b1eb43d58ac515de1b145784ac78bf61eac3d686e1040e0e9c1dc828b0be2177c81d8499207a2b1c5758d1d1a5211c46a1503d8bbe17c424c8ced0f5e1ea46698cdb08e22edc3358bb2a077321481790398c06145c27250378cb619745ee4ac78f5a1eac56350358f72226a57ec8c911292b1e57e8aff0d8a2b1a819c47119b540c646f881ca05f045c671502d99ce08c4650502b89660a8c315869aa05317c42f683dd0831) (ReplayFast.packedGroup 6 0x1b489651a38a3e1c428b2c15d02a1457e4c9840322bd41862f685f108361ebc3d687ab0c0e19348308b28a1f31ebc3d587a921f245945f451a1802a467e037800ca33b18b453b519b8c16080a8cccd0f08a234aa8cbc62914b946563d687ab023a046c3715187806a306a8c1c7ab0f521eb45f587af17d217c42f68423170e189c0198c1aa2f71eb43d587a917d61bd45ec51798bae1c948828886a2eb1eac3d487af17d20ee41d7827722cb196c56150f98f5e1ea487c515f87f63462892c7af0f5a19343d48be7133a29dc5c0862d006e306a87cc657174f197455f4b298f5e1eb42f885ed07720ed412a841b0c2a190a474c5f107760ee41da8043165209521a8c6c506a20b2c392882f11d223425d1c3090e292e4637685f696df0f3c589d16503d12a963d787ad0c2a09243224a63809a013c3264a1d845e32fa4ecc03118351f963f28b0b230d265e007800c92cf410c2fb47e585b61eb43d48ba70f5e2e8c3f28a630c52423400b87ab17522c4c10186c50c16182469e47e583c61ea43d68ba70f562ea43d78ba30f3e1f945b785310c4e196455281ef16261b141a883150e4a23443dd91248fcb1ea43d58ba90f5e2e8c8c187a90fca01744cb805b12ce1eb45d387ab17521b148ba47e5a11a005c3d487ad174e1eac5d487e50d8a1b0c5898b9103de04a42f883bb077202b4055806b02251f96846801700f2078c3d687a9174e1eac5d485f107760ee43f28967022601ac50e89d9015616541ab81ef16260c54868c1d521f1287684687a90f562ea43d78ba3013245e2418c60b21a11f963d487ab17521ebc5d1917b0f5e1ea45d184b7054a0764846807903c61eb45d387ab17521e7c5898351062a45d44cb82cd105e20c43dd87bd0fca20ec40180f7073a28748af89d8943b02bc3d687ab0f520eec0d4811d225a1b8c50e81b9192545d63d687a9174e14d418a87ab17520d440ec81e3059a20bc3dd9174a32714d40ad50fd8be217b41dc83b5009243f28c8c02d04b9461e3d487af17461eac8bc8ba8a3072c4c8bdc1ef22f3196455251718c121ebc3d68615047e1912846c3af07721ea43d78ba30f562ea432c82731549412e2fb908d08592cde012800c966b0f2c8b281e6965f200447487ee96571efc45b4b29804a044a0fcc3b9075e2ca40fc800f04ed2ca61dc83af001a2c2c0f78063011a09ca585c3b9075e09ba549c7af0f5a191402e86428c9b19342fc864a9327304c60783f91835256645c885e91a7005c00641bb87720ed412b825d0026412a04fc7a90f5e2cd43d58b3911a61ea43d78b350f562ce48bd87a90f5a2cdc04f89930636075c8c18b290a621ebc59a81bb148e02744ac82a5230e45e2523c5f1138f179c23349058f8620aa0ddc7a9013e264c8c18b29005e00cc8b88958813f027c3d487af166a1eb459b91831652189c29887ab16721e7c1dc83af148e2414091811d1616271c1a883150e4a06ec46882770f76078c8924905813e1ea43d68b370f56241459c4a478f521ebc59a87ab11a62ce2482c6c502462c2a469c659152506ee03c87a90f5e2cd43d68b3723062ca431385310f562ce40dd865712b20274595409f8f561ea459c87ad166e2cbc3d78b3523062ca431389050be2179c1da865716561184233806f00f21964549809d013e02844ac89c711a60c6418d8315148e264c585800d008e00a489a51838f521ebc59a87ab1672460c8bd518f802a46328c1c7a90f5e2cd48c1802f0f562ce448285f10bda179c32c8a9308c2119c20d806f013e4636015800c940b005400641bb8f561ea459c83570b2a1ebc59a84b7054a07643d68b370f3e0eec0dd48d38f561ea459c83570b2a1ebc59a84b7054a07643d68b370f3e0eec361852d03771c9446888d30f761ef440087e7110e069407b85d702d206ec057912d1409462e03a800ca31303ec8c3c7e70f7a46163f88158a3071ea43d78b350f562ce42f885e70cb2195c5498b2b08ce01e404e80a112b2271c0ec82a50b2a0d5c8bc87e50f7620040d3517980f202744ac81d922f146061ec917f879a45f682c8852a2f7195c5955179896e03ea8bbc5591a4545d63f78156a2e72344473c8e911cd45c62f883bb0772027408a516fa2d60f3a3d8c7b1102207aa8b6c3c722d721448b4c81903d5459e869820ea2cb205c8b1c881109d1fde3e187f6a2c301c482b515f8b2a069a8aec3cb108f17dc423868f91ba2242346c68f0bfe1a328adc3450585456635885f6a0ef182c83b4b9b8f5e1eb45cd865717b5455e038819aa2ab0c0c38951538c2e1a1a8a8c3450325453e30c83f0a29b07140ca514b8f5a1ea430b8710a29301b4006507d88a641f28a3c5f10bda003c2115145807a206c3e3c8dd0f8d450e3d587a90eba15dc3d950bb904642ec1ec514187720e9c0168027051144fe1dc83a70052008c144513d8a2e0fc289dc02b07e144e6038800ca26f16740c381b683170e0c0c581cea26b0abc0f78254a2671e9429485ab0bad0fc61df83f0a263130420d512fa206069a886c5df0f524432896c3a70bbe073a895c185001944a603680a6a24f175c3c388eb110544760ee859d2239449641782cca24707741ae837f077944863048202a23f0a9c139511d8b7e17d2354c7af098e1aa288dc21504a930d661a8c37077944663d786a8a22f10cc24d51159076)) (q (ReplayFast.packedGroup 6 0x127c24d860f07c2190a3f4c1d9016616e407b87e30fd223b445c8809100a07041c981a0905f17c42f38460884303ac3d587a90be217b41dc83b504be108453e9187170d203e0368a049017291c8d348018a2e05323f7c1d7063614d40ab91bd0e491f0e30984228ba317444f389d302f626ca2e8c5d1142205bc5ae443d809e04521b7c2df0581070e3e1880e81e7070c1dc83a70f7603cc07a843b086e10f41b7828f0bce0ebc1dd81b701d61eac3d487ef13de19644dd47ef877644b42f883b9022203ac3d587a90fde19644b78b09178601ec05a8c248fdf03ac3d48aad151227e455c866d02de32423ddc3b9075e41dc13b45d182ea05b4514439b8d2a03aa1b7c7af0f520b3630c8686838701d4079c5f10bce11948d340eb838600741d780f30bce0eec3d487af01d627b40e18011036e245c0d3c1a70019070e0e185f101e6271a0e1c0f307761ea43d791a7059a311c2f883b9022a25b460f80e918f6070c07a42cd8f521ebc07589ed0f562fa43d68be70d861b14649429f80e241c20e1c5e701e60ebc1dd87a90f5e03ac4f681b700e2245c1dc827701df006482b40ed80260032075c0eb0f76200407687a90f5e03cc1d783b901de09dc55f82671941069e2f885e707720ebc03a827308ca03d687c87e481df078c07587bb105e1eac3d487af17d20d5c3d68be701de0b6c58f40f180e60032077c6c5062a0b32076c7a90f5e1eac5f483570b2a07540d340eb8f521ebc0ea87ad17ce1fbc075899d0a6a0c6c0ab40eb81e61ea43d785f107760ee4075896d02ba0452075c7a90f5a1ebc5f380f517a614a4442880b0f562fa42ca81d501e61e7c0758395061e027c09c815d145e16d42eb81c301e203b45fd40eb91a21ea43d780eb163e1eb45f380f517a614a4077883b0f562fa41ab81d50f3e0e745ef87210dea027c09c8a2f06de0aec5b140ef8f5e1ea41cd82a1053e29dc55f87a90f5a1ebc5f3879f17be0574077872481eb1ea43d780eb163e234441d87ab17d20d5c0ea80f30f5a2f9c3cf85f107760ee409d8141145e027c1878375073a2f7c0ae8123022a2f244b6852d05420a7c3928a77157e03be312911081d720ec40587ef0f561ea43d78be906ae075407987ad17ce1e7c2f883bb07720c5407a899d165e17442948bd302760504517809f06ea0e740e180af022225b407580ee872f04fc00640eb8f5e1ea41cb80eb038604ec51740ef8f521ebc3d68be7165e14c45c0852917a617443f780f5133a0c5441d880b0f562fa41ab81d501e61e7c09d8141145e027c1ba839d03860a840778a7700ba2fea597c7a90f5a1ebc5f383150f562fa4362879f11a21c943f780f5133a2cbc31287a90f5a1ebc5f380f3122e17c41dd83b9076a057408a896d00fa4234868919704ba097c0148019189e0032868c5f1174f17b42114b2f8c4a1ea43d687af17ce0c543d58be90d8a0d5c2ca80f307720ed4868815d03c62fec12f823714ed03d618a81d50a6a055a079c7ab0f521ebc5f487ad17ce01e4079899d03ae14d418d8b2f0f521ebc00a80f5122e2e9c00651258f5a1ea430f8308904f1fcc45c8826a237075c8d6510f91aa1fc2880cc1314092cbe4f6859522be2cbc0ab4c1d907a0e72609c3bb00d6469207ac0f5004617c41dd83b9003a044a07ac01d01e92ef63d787a90be2443434640f581ea1ea43d7896d01e626740159101170200cc0118bbd132630063d787ad0f520ee41da860f0c8617ec304911b0d112ef66008c130f5e1ea42f885df0942307423c8bbca20300ac3dec5ed0be2106a25ac3b9074e440207ac7a90f5e25b4003800101e626740eb807914ee00c4150801d224a44bc3de87e701f603d425680af177a443c25a512f80621ea43d687af17ce0c6c29a81d72309437e0eb918899272f240948b1e90f717c42f38c928f831f0443d47c58c12190a25ac7a90f5e17c41dc83bb022625b42f684b508362e02079c0790f561ea43d78be90f5a2f9c3cf85f107760ee43e28137003a04f409f8023232a28bc04f871517a6044c4f681d3061e0dd429485b50dea25b42ca835721be44bc0798c208f8b00543d787a9122e17c42f3800d00d601b40378ba713da2f7c3e28c9388c2469a5efc7ab0f521ebc5f487ad17ce1b0c3628bc902462c7a472c8ed10691f163d587a90f5e2fa41ab8595077644b451787ad17ce1e7c2f385df192631ec0b781b917be160439987b30ee2330c47282ff0f8a027c41a830f05d546563d587a90f5e2fa43d68be7023a46545e486c30f521eb43d78be7027a04fc04f871517a61bd46a44ba78f561ea43d78be9012602445d387e4a207440c0d24c4f8f5e1ea42f885e707760ee41d78463087601cc03a843717be04440db912d177a25b44f68a2f016605bc62751bd91b246ee44687f4a3730fe468785031a092cde0398b36a30f18ac8c351b78f5e1ea430d82850d11467668c8d2508e234ea184c3090e25457e1ab81a69327457c4c98d0107fa34228cbc7af0f52465c313919ca32f1ebc3d49197170144461dc83b52221276631489d8a36b1fc446a88868f7f1efc3f451b391da2022062c0c5001946c62eb88830f8a20240df51af82ba267a8d6c15b165e069a463c8df118d42862f883bb07724284030808b018a04428d1c7ad0f52468a8d5c2df23530bfc15f51a78fca41dc58590f8a34b) (q (ReplayFast.packedGroup 6 0x1eac3d487ad17d6246407583bb0be2179c2ef83b90032069c089896f0b26003404e8b870126189c63a80e9188612c48a4806f0fc634ba04ec09d02aa164c02780950f561ea43d68beb0f5e0fcc3f486130c12191411487c518f6318c01f87cd107221441e686c705b62c823e2c7af0fd218243d6804f0c2619143e283f3013a055402287ab0f52246400c800d0b2617c41dc83bb034e044c4b781e3074e03a43f58c1314620a240588b088fd708a404a87ab0f521eb45f583b5074e30dc623803f0f9a20e442883cb079a113436380f518522c823f4c5f1034e2e9a3e2c5f1034e17b48b88422813b1eac3d485930be20ee41dd81a7022625bc4cf803114fa027411f9182813b1ea43d585f107720eec0d3811312de07643d68beb0a6a0c6c0ab87f111aa1f9c3fa888d1176164c0188a7d008a246400c800d01d612dc152879f0bbe0ed41d3825d0c4a1a6c04e866710f60a4458488d104fa127c0378c2c8b27069c027859322e218242c986130ba6145c04a8c1f0f5e1eb43228229180a21bc61086ab22f61ef684f820e8f77226c2fb45d3981e025460f87ab0f5217b42f38c1709fa13b45e64593812a307c3d587a90f5a2fac07583b9076a306c314871d14fa308412e851f1745069e0f187ab0f521eb45f580eb005e069c4e3859300b6016453e899f0c520c642e981d70a6a209c0ad4593834e026c4e3802f003201143d587a90f5a2fac075896f0b2618a453e85d580ba267c18d853521be027603c87ab0f5224642f885e7013a119c4f7807d1751164e3d487ab12de07640d3809b138e00bc0f187ad17d603ac3cf85930cce1a6c45b88bd117221143f9882b0ba629f402e89d3133d174e18c823a8b27013c0d38415003201141f0823d02ba017a1f0cd3b18ea1eac3d483b9074e0f8465f41a7805e006402783d1008a1eac3d487ad17d603ac3cf83b9074e2e1c25986270a621024430888d1176024c63a81a712de018c152823d0d3632fc33383e184fa0f820d3c04f01261eac3d48b87003201141dd85f1077204440d384b18032013c02287ab0f5224642f885df096200341f583ef00de186424f41a781d61eac3d487ad17d6189c04a85ed0bce342427e81a7179912c628b804e834f1eac3d48919078a20ec5d440938f5e1eb430987c4809f024c3d487ab0be20ee41dd804f022625bc3d787ad0bda106c0d38b87132645c430490ad0f79069e2f887ab0f52179c23391751751024e02287ab0f52246404991011461024e02287ab0f52246400a919f0f561ea404989ef00f203ac2f883b90776013c089896f096e0a943d785e70bbe126c5e180b30fd231b40b4816f02da2f8c5b2858118ce11c43d9875b18ee315c30d8686812701143d587a9123228143d487ab01d602440498ac30cb62ea2027c7a90f5603ac3d68beb009e189c5c385f10bda189420c409d8776179c1d781a7036d013e3d587a90f5a2fac4ce87bb133a271c04d87a90f56013c4b781d9005e027444687eb01f203ec2c988bd108a20ac3fa87ad17d612c453e805d2326267a2c9c07901d61eac3d4879f0be2179c34d89bb100e3402258c0790f561ea42f885e707720ebc11d81e308ce09dc5d4807f158502763d487ab009e25bc4ce89e70136271c01787ad17d603ac3cf882911761a6c33387bd040e092453e83190471013e4ce802f008a1eac3d487ad17d60eec2f883b9009e044402d805914fa267c18c87a90f5602745d487ad17d614d403c8919001a022c04689ef1586164c4f6409d8f561ea448c883a813700bc3d587a90f5a2fac07583bb0be20ee42ea85d3096e12c44b78ba90222016c02c809d013601e453e899f158627bc18c89ed86a6446a4f3c99d13b317c42f6841893a70c6c8c949c781d61eac3d482a3054a29f402d896e933b1eac3d4899d235d26ee3d587a90be2177c333847909422f0a3dec5f10bbe0ee41d387bc933b1eac3d48045123205540088061001a17c41dc83bb02221eac3d4808f011a43e45d44045803a01123dec4a105222342022c02b00890f861488b08808b1ef43d487ab0be20ee41dd811312de01143d787ad0bbe0e9c32683e10942234410a829091a31eac3d48bc301d62c24336899c8f7b1ea43d5804513262e1a1f0c7af0f5a30043264045808a0f8400e87bc808b1ea43d588d112de2f0c022913f133b1eac3d48bc30f5e2c2434680b518ed25b645d8917911a1faa468c3bb0be20ee484440458f561ea407583b9074e199c3368b0900520a42021c7af0f5a0eec2f883b902260114021864c90f70a9425b80f682b3075c0ac486f8f5a1ea430887109077023c0064831a28e0032404c96f13b229f2403c45b08ce2ea23f1cd250afa323c2aa8be28f770c6418d8a7d084301744cf40958f561ea448c85f10bce469c04a8a472342118204ac0950f561ea40008831077617c41dc8023003a00ac089896f20c2108204ac0950f750286008800c812b469c3d587a91232005404a80a10019163630381a38c221812050d1a710f61ea43d5809d12de02844f7801500f20ee41d78809084a03ac25b81d90f561ea43d68beb005204dc51887e3178610cc5f1858d02de068c4038845111e44cc09f8bd88fc703ac25b82a503b21eac3d483b9074e02cc2dc80f70fc623b4437847b0cce19b41458b08901304b4172826e900b1ebc3d685f10bbe) (ReplayFast.packedGroup 6 0x1ce45da486b87720ed41d783a70c1e186c30b861919ce43dc67b8cd30d621eb43d585f71126226446f888110aa20744358211041a10bc860844d17362f8243ec77f10f9246600790a491a3179c2ef8581075e0e9c1a3827919fa336c642855911a233b4403843110ce232444a893912322d2249cc5f10bbe126430e915919ed246640387a9205a1ce45db48d18f5e1ea430786190d1a339c6698469219122ee3d587a916922d3c39b8b4c916f1eac3f28b470e6e2d0a459c451190d21f63d4804516021cfc56b487b95da1964578486f950a19a4540485f8be2177c30d86210931213e5a28659168d20ee2f885df0baa127a41ac3f9079520ae11e8200905311546224827952a1d1454e480988aa312a403c66f0cda03aa401cc910ab2351a3fac95112c202dc49c47f38f561ea43af81910eb91fc616d90948fd7321466d87a90bce177c67e85810ab21dfc5db47e9973a2e6432c8a9c8fc717dc82183d68d371f943d787ab171219a454d86591719023e60987af0f562bb45108bbb016225ac047808d1712197455445d58bfe17c42ef869a81e717fc2f885df01e601bc03585d50d3701a430c849a8bab03cc0358c5f00de336c2ea8ce7199a1ebc3d485f10bda177c1dc83a719da127c14784770d36334c20c83f90e3f2b645ba866b16e11a6e1dc806b074e0a3c1da83af0c42187487b869b19ed03ce2ea8ce7199a1ebc2f885e707720ed41d783a7186603cc66d846308a61f94139871f0c32188430e8ced21ee0a2c67b869515ca1dfc5278cfd00e21eca38fcce7199a1ebc3d585f10bda334c20c83f916da2a6432c8b6881e7175467385ff0f5a1ea41dd85f10bce0ee41da83af074e01cc03a811118be06dc3f180690e3e33b4147847919a6188430e90f719ee293c3d98cfd0efe2c1c079871d19e11f8e1d78075077217c40398c330baa339c66685ff0f561ea42f683a7086e11043ae827319fa0d1c22d80f50fc6122c669841907f22d9c5b6873f16751f8e2f885df19da12843bf861d19ed1c7e6428c5f077644b46738ccd0bfe17c42f683b9074e01a4676828f0e3e32e43108cd308320fe43e2c9fb12b91c7e1dd912d075e0e9c52787b313fa270c1a3816d15a1175666687a90be2177c1dc83b5075e0e9c30786130c2a18441458ced19a643dc67b869b18661c7c66d807300ea317c2508a4f0f6611e42ea471f8f5e17c42f385df084a11c4229849908c62e243f2866b15c11a6e67687a90be2177c037806b00da336c24f8c5f149e1ecc23b85d595e61dfc67e40698f5e1ea41dc83a70d1a1a1c30d828880cf01a4000806682b7075418b815a8ba70ac408845ab8cea10b483c88b28b2717043ce44b3959e421457b44b182ca04ca20fc2fb05860e0c0a5441d883a17ac20f44218972445a1f0c4c10b3217d21c9c7a70d350db62648110869314e42e284bb0be90c3e01180da85d7006489041a7878613ec271409d863614d42eb91b502ad01160228023013a0054022806b0f561ea448c800c813b0ee41d78a4704e603d204ad0bb041d024e16d91a8809f187482a404598be013c02287ab0f5224643d683bb0be2177c1dc83a7013a025420a811312de024c0d381cf027604e459c871522f63084074880f1891069e027809d012a10541dd87a90f5617c41dc811312de0e9c51880b116120a243d587a91462027402785f107720eec04a8415022625bc0598bc307ba01140d0c2ff02a5024e04983b50772013c04e8095082a1ea43d5899f0be20eec089896f034e174c0188a7d04aa081c07487ad17d614d418d81d9008a177c1d382ff02ae2ce40a587ed0fe2073c47688d502d220d440182eb07260db40d08b65030627ba0d3c7ab0f521eb45f5899f0a6a0c6c027809d012a105407585f107720eec089896f096e0a940ec86130c4a0f44022879f0bbe0e9c2668517227a055c5ec814d0fda1fd40e788ed111a21f445d85050d3616ac3338be30aea127a04dc0150265025604e87ab0f521eb45f580eb012a18a453e804501260ee41da825f00aa1ea43d5805b12de271c04d802f0f5a17545f54095813a024c3d587a907720ed465481a7133e057460d825f012a287453e41a78f561ea43d68beb0a6a069a04ac093012a34f402780450f561ea43d68beb07720ed4310912505fe34fc112871f04be10840d3c30f005e026c0d3430f81261eac3d487ad17d603ac1dd85f107720ed4089825f1011069e3d587a90f5a2fac18d80951a7a024c6548bf107e603ac3cf8c1b02b6271c3fa8d09111a236441488bb0e461a6c355866707c217dc1038899112208e444088dd109e20441e5865b03cd027602783d10f561ea43d68beb01d62e1c25986270a620274204885f11721fcc0d38bf1061e267c18d815a861f1ea43d580eb0f5a2fac5c38627013a069c0ae8c1a834f013c30987ab0f52246402283ef012a17b42f385170ba613f4008815d025e4284006409d8f561ea45c38093009e011404a87ad17d6246407587af077617c42f685e707720ed4017811312de076415280e9006600d44cf8a7d04be184c1f783ed0c86145c09d81410bf628c459c84fd061e0dd45e6809d186e311c2768c40813b03ac3d587a90f5a2fac31384b30126011448c85f10bce177c1d783a7002a45240068b0b00de2b0c24f857d0cce1d7486d834706922d92049c04f008a)))) (q (q (ReplayFast.packedGroup 6 0x2cb410c8a6495f3346423c8d3a927702d405b893a90bf1eb442f4a1d8f5e1eb450e4af7964233da3dac5790eb91c3e3d6870f0f6921ae43586170c2229ee2598a7b15eb334c10b8ad988f233b253dc21714aa02bc1d383b90522177c2f884a10f5e1eb45768aef146e18a46734a3d875e0e9c3d9834690ef2c2456c8d1a90d721ac67b443d887a1d7a42fc85f14f628f43138a3490d717b42ef8521042e02bc1dc83a7051221ac52a8b2110ed21ee3d787ab10f521de04f82e70bbe17c410b80af094203cc30085ff0bf21ebc3d687ab0f522ba457a8afb15f22bdc33486eb1982346c698821108e620846938881089621dc2a584db09ce1b0c36f8d4294ab32e413e8cec90d717b42ef85210c1e21ac2598a551643338c2818cd294ab257467344b381e618041dc83b504ae12cc12e495d8f5a257452a4b1f8ed20112584c47708f2344a580c2db05812b7616d82be933b1144847495d8f5a2574854899c942b04f4096495f942a2b74058895e95b311cc6934a5592ba2de43148a54902307ac347c5f70d1e2042567c01108452b3616286e0958704640c94abf957e45dc6464abf8aae154c6454a9b8f5e1eac0758bdd0e722d5a53eca7710ad225635687690bee1d2c86c88948e3f1ebc3d4871e94ef23244574a738d621dfc3a64a6d804604aa534d0311091299e42383ce81eb34ac3bf80f49007179c2ef85810f5e1eac693880310521fa24f6c8df10aa0f6a4f3c55908611d363a688e1a07623824cfc123029d219e3d787ad16f62f6c3168a7290bf1ebc3d68a7683db08c40f6470f8c522d0237cc02314d10e6e5e08aef0cd62ee210ec7af0f52279c57442178736317c4cf8c85205e1ea42ff87ab14861884669861f19ee186c676861519ce1d742a5857310be336c4ec870f08e2087410b89ed0862254443386f92075267e521861f19ee1884669861b19da185467380250f5217fc3d5875d0ebe03cc2f685df0af2063c2bb885f19c614840728503043a267a521c7a90bfe1eac3af83b9076a0ebc1d3843d21ed267e01280f30f5a039410b8a67133e19a459686f3175d267e3d787ad179e1bcc598495d8f5e29b2466c60101e600341dc83b5057e087c0f98a7c8e1f180401280f3001a0ee41da80df05fe0afc10f81f3009a444a21ec3450f650e6e1dc83a70736257462f870f0c420a2c4cf843c8e1f1eb43d488cd0e1e420a517ca110f5e1eb445d87390f6a2d7c3168b3e91771ebc3d687ab11751c3e1d783a70e1e28ba466cced19fa33dc3bf80eb119a185451848cd99da33f467b877f0d62334c3d483b9074e0a2c31188cd157e0b9c5208a4319c6140c54d4a438c0213942198a42919b03cc27f8023157e0b9c0a3870501ca23342348a84957f0ebc1d38a2f858628bc1a34a9b81d62bec382866d119a2a1642c83da94db29b48548b7694231eb43d480eb232e28443158b8494fb0044889499f81e618042ff848d004e267c2254a398f5e1eb451c4a7b8c5218ac56e4a77960628ec3168ada94e318042ba84e4945f07140118a2e94d307140a94a678f5a1ea40758bd70c5229c2531c6b51a6d28e657b8a390c522bd2076c3030585012612b825d009203b2529c8070f5e1ea45a5866b169d10f607986010bfe0eec2f885e70bbe0ee424680270896111c06f857f0a2e00341f580970879291e17f82c2948b224c81f4a4381e618042ff87af0f5a0eec2f883b9088e008c06f800d012e298c08a4a4181d60114510c6570fc925761cd80f30c0217fc2f685df0c2e186462f8491089625743d787a909221a3413c83b9074e0ed430d83af21ee33f430b8cf70d620d1c16182e712dd25762ba895d0a42063c5104897912e17da510c0f30c020eec2f883b90046053400680dd002a012c08a49518f5e1eb44a88b33164a18a459349518f5e1eb45218a450c4e2902435c6190c1e2762259c01321490e6e4358c5f19fa254467684b30c2a187c673839b19ed12ce6768cdb01e618043d787ad0be2177c1dc83a7051612cc308861d19ce334c24c84710376276451089ee896733b40798cf70efe03ac259861314631a5467344b387720e9c14584b292a317e43d687ab07720ed41d783a70c36185c87b8cf712a209e44ae8023038a28bc17382bb04221b84411903519e1254630c8cd30c2e33dc3078ce701e618042fc87af0f5a1eac3d4868d08d2008c0e2800d145e254415d86e119e240fc863889292a303cc4a882c0945f1804079800d057e047c0a54a2986660b0a259c5f10bbe12ca510c9ed0cd6299c5dc862d16e128765338a690c4e294a508c7ad0f52465c53d49fd8efe19da4fcc1190295027e3d687a9013d27be3d787ad15de2bb43138ad893db1eb43d491971781279e5d8866b175912ce24c89d2813f12cc04f86f30de22b3204fc7a90f5a12cc04f86f515f5274e01181c501c922b646f88ac87371dfc1cd49c788d210c24ddd0bd0421267e07980e5031e25724cec62714dd2576079860112b925be84f821092d7224c2fb495d8582008c0e2800d12a304940c9493989fe0f6a468c7af0f5a1eac32e865b11772f9453a862d16fd1d0e3a2873f00891cf63a1873d008921f68ac8d3e90d7179c2ef83b9075e0e9c1a3858111a233f466d8c850ab221ac67688bb0c421874145887d19ed22ee6768cdb0f561ea42f885df19a6126423888bb176e) (ReplayFast.packedGroup 6 0x1ca20e7c1db039d1e6e3d4879a8f331ea43cc47978f521e5a3bcc7ab0ef11dde3d587768eeb1eac3ba47738f561dca521c01d22c920f611c839d107a209646a882490870e742eb9107108521161ce8845108528e60e280dc946f009c1f84a2f80d603f40534a298462083a4e9c07113a522be281855320cd128e2fb8afd115d127613e8f408527128c2ee849c851b0a341d1829293df11441e548eda2e201243d787ad0c8a2a94594482d91da20b24c7c01b0141257e1eb8951a082204a4a1c01508cd238e3588a62912322442fb44e58786139244dc75d0a96414a0d0c0290341224e8be83d890ab418c21846bf8d721afc58d481d8bee224c46f8855103a0f6c403821090fb0fe443dd17f07ad21ae8be83ca9077083c17382be904701243d687a922a91fbe68d8d1f1a32348452d877f01d51fae02486048fc707148ab47b58f561ea43da47e187f2192e27683cc8bab0fe41e344b380921eb43d487130e220b9c27f89ba87c722043f043df80921ebc3d685f10bda0ee41da82550836192a10ec2312139086e1fc87e284330044852421785b60b7c30641f38d621eea079c3f910a641641e3406987720ed40fa8256809301a4079860107720ed402486150436086400682bf03e6004412f409f99a64314673404980d203cc30083b9076a0124309886a8093027c57a8217013e29542ef85f1015e12841d383b90522087403480f30c0217fc1da83df147e0f8c2ea8625009227ba1f1c5ff0f561ea41a2875e87bf085c04f8a550bbe17c405784a1074e0ee414883df10f62a021efc3af074e290c1a382c100d207bc585409f80d2183c30d84b280d301a430a8ce700d221f431085df0be2085c057861b09421fac50e406980d20ee41d38217015e0a2410e85ff07be1864309861d14aa32fc69f9143013e208c6a043df80d2087410b80af01e618042ff87ab0f5217c42ef83df09420f8c51f85d50aee1d722eac5df0be2085c05784a10f520ee41d3828914aa21dc57987ab15e21fbc30885d519ed1fbe5768cbe8bab177c2f88217015e12843d68aef0f3e250c44d8afb0baa2ba415d8141158a1fbc4c743e3842e0f7c52a85df0be202bc25083b9074e0a243d587a9075e0f8c4718a7b068e184416182e715ea2bcc5788ad10baa1ce46a647eb95b2334a2eac7ab0f522bcc5788ad115f61ce466389bb1a410f8e10e85ff07c6450c65c43e3842e0f7c43b85df0be202bc2508a7b0c2233b43f58cf687bf01a43078ce687770b9c51440698c4a0ee41d38217015e0a2407986010be217b4034861914aa28e2034c21d07720e9c10b80af051203cc30085ff0be2177c1dd8069094229545658a3680d301a430b8cf68777189453d8217015e175447183ba80d31ba431283b9074e085c057828901e618042ff85f10bda0f7c0348a551472188a1efc3b9074e085c057828910760f8c30c83df14aa217a1f1c8e3043a03cc30083bb14e215d42718cfd07c6051c0a481950e1f049c00643e3843a18944ec8a1101e618042ff85750892254437983e31492264a1f1c7ad0f562e0c39b8b7c877718941dc83a7042e02bc14480f30c020eec2f883af225a0d1c4ec8cfd07c6044c58490a487c7217c3d68a2f0e1e189c31583e28e1f28bc50887ad0f561c3c4af4b09877617c41dc8113001e044252dc6951a3521f6310861513b11c3e38786290e72296a411c2e70422208c41c887c95f31da43654a1d8f5e287457c862d0c522dc257cc7af0f5a2ee43158b7295db085c43b821d0bfe450c3d687a90c46346469d8d411a4a1cdc218886511be215440e83db213213fc1738714959f08cc107409f843a145c04f4acb90ee28fe2ba844a92872b2c44dc7ad0f522bcc3798aee90fb226c43e48e3843a17fc466c7ab0f5215cc3ae48cb9162232a21ec8b111c50f96006812102990f8e4f980b1128508761f1821d0c42184c25943e3842e0874310861914aa0f8c05783a707720a4430e861301e618042ff8acf119a28fc5768d3f146e11dc695844b087a0f92576c21d0c26188430e8217015e0e9c1dc861905220f8c52a8acf119a2c8451fc7ad0f5232fc6628a37161228fa1f2c8cd159e085c10e86210c32295405783a707720a4430e861301e618042ff85f10bce2be45908d3f10be0f9451b84771a56111c006914708cd28de3d787ad146e2bbc3148aec964323345678217043a188430c8a5507c613fc05783a707720a443d687a9013e0b9c84c88231072226c57d8b0917222c1a584c7af0f5a1bc43348b0295f71eb43d48af30de22bba57cc7ad0f5232fc6628cc70efe28fe0758b070c5228fa466c217043a188430c8a55015e0e9c1dc82910c260f7c4664acf842e0874310861914aa02bc1d383b90522184c07986010be217b469d8a3990be0f94567800c87c7087431083b90c2603cc30083b510d60f8a21ec5790f650f8e10b821d0c42186452a80af074e0ee41488613087a0f8c466c85f19cd10f610b80af0c420e9c1dc86190522187430985ff0f561ea457d8a39197e34ec69f877f087a3502435c25704ba004c010800c843b21ac30f8af7042e21ac30d85df015e17b430f852107720e9c147821d04360864466421d8bbe17c410b80af0c36128410e861515f227644ae4a65803e003210ec61f0c3618543d787ad0f522eb45d88baf043a351469d86f30c52)) (q (ReplayFast.packedGroup 6 0x33f43bf8cf695ab19a456a51779a821dfc69f5175805a09528b2c96b113218ca8afc14701c5295643b8a54a17f11c4689d0bf0859319e23b847118cd32fe1dc83b5075e0e9c6698c5f21ee295652a888099371f3442d486f8f5e1ea44374c43847a2b6a3f3c0f9063614d43f3910f02b12c1e39a873720a52c0e40387af0f5a1ea45818669160d30ee6928c1b9a260fe46814c05885e152c3ae473b8e761d040224aad8f561ea41e5884b22c62b1c2fb842f0d5a152c3ae8d46951317b42f88419013e1c7a437caad10de2a2256fc3b9076a0ebc1d38c4318760fe461a4aad900e1ebc3d48aa90cd62ab23f5c3c10fd52b6e00f822290bf217c4038a1c8e3f1ebc3d4871f100e2b6c3348ade837700940dd486b87f221aa601d17d07ad21ae43583d68193012407e80c9044630146018c9b046632a2602ccbf183608c46024cbf845e08dc65f483180d620c28acc7e50e6e10ba8abc3230e5d44fe00380030222043c15a8064a27b06dc1b18132a26f168c89ac35d036d44ce2cb8580a25f0d9c13949d7943605b44eb512d805a089a890c53f0a6e0fa2631c6951802198a630cc6118c617d2072c0e501ba446e1558114a22f1c6c38151118a060f6a886c2ff043d441e2818ba8a20317f400650f988e210b2871cac7085943463eb886ca1931dc4473911498db139c63650c789fe431627384e0a18301dc00650bb88d20f6a623c451188d42c61e19148a15b0f0c89c50a986c20a9c1de50a18c320fb2647c473174522d63b2875f0b36323a23ec47d116a0e4a846c71d0c65422627686d0a10b1c743665083898644626f2c45508a2379216ac2d5169541ee2288b74a06b185481a507182ba04ca832c473085941860ae8060a0b70fec6ba5055a2c60f2a821c50307b140fe25e83eca0770efc8715035847e088a817c40313dd40b616e82bea057005c8244939927213826b8c42d0cb619d2690c61307d9347e2a584e509fe2ea268cc4e7208d32e62288b30815b145c57483ef09760fbc272841117e102a605680030151324e3b1875f0716164a648c7650eba0d7c3bd4c8f86ca1dea646c3230e59321e28b84e08907120c20683ec98db152c271450187ee14041ec4c5780d62812627c45118972bac2fb8ac722c6311e217854b188d312627f83d8988f138c27383ce988b145c2724b31974617dc2349163166131062bb84e2986f145c1f74c2d89f2138a5f4cbe907b530a62188be989fe2fa2612c3c31827193c3078604980322944484bfb8786438a5f8c55d0ad217d25f5c7630ef60e7c3ce4be98a9613925bacaeb0bee2b1c8b18b7489a7134c1e74be781fe028a123c615048d2f8e3e4803a97bf17dc17bc4731509091e12382f704492f660d7819297af045c7444bd388e2412a5e6c34511b92f2608b8e8a978721641ec4bc18d2a18c25dec24304452ede0ca81dd036217d25dac6070c092ec63eb8850975f08bc0f34bad92ce2ea623883da910f152c218487190e2221a5d3c96707b12e8e228904a9723211c4f74b878a761cb25c2c15d16fb00440324b7ba0b610b25bcc22f21392dde1fc83d896eb0f3c269842e95fb1c0c37f87a106ee2bf43c44b7382ba01925b8c3fd07b12d9e2288b65885a11a41f683f313dd2d8e2018d7096bb1c743674b4f88e641942164b4d838a0c3a5a5c33b05810d0e2288555211d0cf619e8342968f11a4825434386860ef25a2c2e304092d0e22884ed078d2d060748086967f0b1451f4b3b87f60f6259cc2df147d2cce11b81e696630fb41f983ca965f09e4349868a965b0bfc1134b29a0f610b2593c2ff22b52c964258b21913a199258dc96b118e1c0a584c2e715b92bf644588ee95f71d9c57ac6930cbd2bbe08b8e84947f0d1416048df88e60f64831842c91bb01b40d4819891870efc46148d588aa10b245cc333117122fe19988be919304e40cb48c38056452245fc2c5058122e616082c503d522c623983da915306a400a8134813b075c04e43518f460d42446c0492219220602490b090c301d451f415b8a5e056a258c011096119063d686408e4b1e9439247238f4a1c8a0d2c1d503491e1e3d087868f131e843c447218f4a1c8207dc1d901f503de0ec80f682af075c0ab47718f461dc241cc88d10c12036446880c8faf20e43eb47cd90721f323fec8810ff91f5644087d48f9722043e54871917221c243fc8d510fd227e45888c28ff722c43fd489d919222a23e9c8c90fa5226646f889e8f93237c3e4488f91ba22fa444c8dd113917de44c85f68baf223c2eb48879112175a442c8870bad220e44285d69083220c2eb439d90820e7241fc83f07392bb63d780490f521a1a0dfc1d3037d07060e981c081f3076407c44218b7e10822c9c7a90b25174e0f085d286db07841b64a9380922a4a574c02b22792b660248bbc959701248d14aa58a7e44c253dc1dd226d062e0ed818a94e30c9489a4a63900e40b208ac1e10229043e0f0810e82270784089411183c204420dbc1dd036d111e1e084468d4f1ebc35346a58f5e1a92351c7af0d451a863d786a089c30f0c27044df8786137a524c7a720550fbe1df83ee87d70efc1f543ed877e0fb2271c3c309c5110e1e0844288970f04225444587821112224c3c108911dee3d5877a8e631eb4398479d8f521e72397c7ad0e5d1cb63d6872c8e571eb439547298f5a) (q (ReplayFast.packedGroup 6 0x6941f986250f3e0ee41da837717ea468c663837b04ba308c53c858b03f10dee6968049004222cc5a383ec86ef152c3d587a90ec22b2c1a287b3198a41dc38e91e883f31eec3dc85310c5a1014445909d041e23bc1bd868281a709f484e40c58c4e014431283b9076a095c31687af075e09bc51983f30be2179c468906a80a3302c02883f310560efc016804907da06943d787a90be2177c069801100c2031407e849f0d12193c67e40c5877217c4062811081a70fcc313862d10560efc01681f9075e0ee4137805101d60c542d78531034a1ebc3d5879f0be2179c069800f08ca27a455e8a33131a2a7c2c5821303ae12bc4458a9111de0ddc341c6f30f0d034e02883f310560efc016804907da17c42ef8061019e127c341860480a30fcc41583bf005a01241f689df044a44b4028800d01a618124f4cca104ce30ca4efc3f3105600b4024814107dd266e2f383af00d601c40db40d38be2177c34180d3093d07e611e8013040207e4101482b8c4a027a18ac62701d60c54375882319ed1ffe009882a8edf01241dc83b50edd0c563ff8314916734b42288d108fff41b466d4315a11e0c523b7c3ed0e8700848c843158be2179c230862707e6189402487af0f5a1eac5cc889710ea30ec6818403182a00841f784ff062a348c02784dd0dbe473c69543158f5a1eac26d91a709ce22ca0d2c7ad0f561ccc5cd80eb0e861ce439b87350eda1dbc3b48315034a1ffc84788b38dbe34a23ffc7af0be2179c230889120b22e6407580490f5a1ea427391d90e222e4c37883cf1a1d1e2e01383ec834b03ac3d787ad0be2179c2ef8bdb16be2e7c2c08189031e11940b489e9145601e41be85bb034a47cc3ff43158e861da45cd87af0f5a197418a8abb07720ebc137907723d50c563a18b9b01d61cdc39985e70bbe0ebc1d3831502d216041a38a9a862b2e6c3a1876901d61eb43d583150b6e22cc228878b159a34a2459c0eb160e340a3c5c62517361d0c32e80eb11661cd4201845108b630ec61e8c1510220efc03680212156329a18ac7431166266c29884af0eda1e7c441831521ba1e2a4cdcbed08a22fba459c8b319151e2e39983f3173603ac3a187370eda1dbc3c587690c4a01243d687ab1336100c2288c3b1a52305436f802123b20fba4cdc0eb00921ebc3d687ab0f52340c68684550dbe06948ec871113be1bc48cc478b8f5e27840d2845b08aa340a18ac7430eda14c43cf84af108246cc4458769173603ac39b83150e862e6c07587370f5e1e2c0c1818914460df40df478b8e861da45cd80eb0e6e1ce439987af0f5a1eac54d91990de22d548ec86df16a60f14686431591b223bc07587330092179c2ef86e90e420e5418d83150f16199c4cd857b0786442a4cdc7af1336046c58b4743973603ac39987af0f5a1eac3cf85e70bbe2f942988adf0af62f7439d87430b5e2afc4488b6102d2229432f8661095e162488189eb030646c4516510383aa0d4c0409102a363074c1be91b0a3e746cc0df41c38386175a8f5cd2908a2343256fc7ab0f5e2e6c48a80490c0a18941f988bb0e6617c42f383af074e19548fa8b61068e47ac4c991f308ca2b7c5d051eb87e601241dc83b523d609740168c36a3d70fcc02491eaa3eb1eac3d78b9b122a012430287330caa0fcc2f385df0e7a1d0c4488bdd114a160432f91f523d6302a8fac3f3117618944c98adfa3e630ec22a8adea3e7003c82790b1096a2b625cdcb9b0c4e19643b4865719e21eb42f885e707720ebc83b826f08c22a828f7d07719e1479601583ec8dff1dfc37f439b809247941cd4b03809211a48f28b0297372e6c31391eea3e3427466151ef8f5a1eac2f885e720da47b62308ba49797223c44841ef83de09ba5cdc6270c561ccc1f9862500921eb43d585f10bce30ec6818461077e100c60a802107de2e6c5d2865b078a2f2c8ec8be10e761eec44b8819113e079c3658ca720ee34a25cdc7330f5a1eac32c87690cae2a8469487e50e6e2e6c8ec81f90dc547ae0108c36a3d3330c3d98d4aa3831ab48e051e784620832605cccd0806302a53cc3f30f5a1eac45d862b0c4e29e28f2d1bf07d9478e42b83d69a5f1aac3578d3f009e34ba8f0c6ad0bed477e6958d2923bb1aac2fb51db88d226ea8ecc5e70bbe13742bd51d7908e0f1a8eac4ed2311434e11881e721a608328dbc7b9114542e68db81cf05fe42e28e9c2e7058a0afa8e8c75f0eba0d142be51cf8e3a34a24cbc021132d45ee8bd8ceca39b34ec1fc8d1aa39701243d787a907720e9c145828909221a1a69bc6ab0d5e208c69b51c98aea3112387c3c10aea065438784e2a2d745ac1e551c780921ebc3d491c589161a1a8e1c85907ad470602487ad0f521ac41848d48a37f0ee41d38027005a0a428decacb19ed46d62f685e709ba13f28d7c27d041902861df80a0a35b139c64351a78d5e13b426d40a1804202828d2c8e31a9b352c69cc6ab0d5e35340278d38a34746946a6804f1a721abc8d151a58d56468e83b8d4a95ff1eac54d866b15fe2b4a1a8c31506a1465e4738882a32b190c673519389ce462642383cc95ff19ac57f439b96061ebc3d687a90735461e3348b04a30b1c048c1c8cb112d2bfe39c8afe95ab10cc2bd4ad195aa2b4256bc51f07e12b563d787a915aa2b5a8bfc049186d293e1dc83b5075e0e9c52790f6a2f7) (ReplayFast.packedGroup 6 0x17c42ef84990f5e1eac2f38a9115562eec32d846117192a4651583af077209bc03485f10bbe126467685e7153219745484a9994560ebc1dc826f00d217c42ef849919da1ebc2f38aa90cae2a46230869a894727f435884a2951300b41124a798d62460c37f4a5ba2c60f32515ca2b14af01a466d4a2b8be201a42f384610c12182c67685fb0f5e1eb43d587a9145634f468484510fca28b46978acb1a7e1dfc6a0875d14a62e845cf8a1d0de246d45c94a538f521eac2fd875d0a9619a4528c7b7085128b62f880690bce1184304860b1a7a1eb43d585df093246745c6842d20ea2e2a515d06d14550e6e2fd8069009e0e6a515c69501d617c403485e708c2182430580490f5e1eb43d4879f0bda18a45cf8a5f063218b45b4841914562fcc1e38b8f0a5a163c5168d490e421c4446c9029171216dc236888a945b0c643bf87850dd6318c1aa829d21910f1e68685ed0bce139c27e83c7009e458c6a486eb0bed28ae3d787ad173e17b42f3871d143a1ae436184fd1122013c82c83c71a1d28763d787ad173e1b0c5c746298f5e1eb43d58ba114c218a45d249ed80da06a405549eb84de2aea37bc0691a4e17ec3d787ad0f5617c42f383b9075e27b46a1860b1a16118422887e5143a1bdc3758ba513d62e7a37bc0690bf6351437b804f0d6a0e6c6a34a1d9a1617c42f683b9075e10648e6826f14230dec54c49ed8d5e1aac3568d311a8a351c8929143198127ae32c826f154126361dc83b5004245d23dacc010cc901a62fd87b5238e334c3d480490f5e1a1c23480690d12472c8928af719ee0f6c42c898d0d6617da3dac7b519d9277e03789d9802a17f48c649938c56079a4c6c06919c525762a5874a8f6b1ed4399866707bf208c1ef490d808a1ebc3d5918715e124260d4813491bf227433148d381d6195c02248d189ce1b8a466c89118c6229469f86650c0e1da46a447b5919a1ed467e48cd80d2429a446d09f21311ed62fd87b490c3006c856482b845e02523f7cc7f18fa1dfc07580450d2a1da463a860718f51d0e03a857508910f7e676917b03f603ac3038a3083f733f48bd8b1f19e103265298ad080d317ec46683a70bfa01a443083af068e17c42f381fb058601cc01182ff088e00348e58467012e41ba034c3df019201a21efc3df0e1f13ec27043df8bfa139422080c9001a15d427085df074e0f9400c80110242073c3068151091a0bfc1ef40c98bf61ebc2f8802b004600a48e5888c80d31c3c16285170a3213fc23485fb119a17f402487af0f5217c41d783a70e86181c36e860b09c611042ba800d068e0b0c17f8147239601a4344888d0fde328418780c913d207ac4f6881281931ebc2f8888d0bda10643d4800f0192264c6768a5714ba19ac51a470f8bf623341d783a705820afc1a3814700ea1c3a3a1c2db0bf623342fe85f10bce0ebc1d3860d0e860bfc16183470aea203c03a846708911d0e2fe85fb0f5e17c48e583df111a1c7e039821883f717ec46685fd009217c42ef83b9075e0e9c576886115d21d0c14781cf068e0b04161882b05fe05040fd871f07be004410c806f0222017c31c80608e3f0ee41d385fb15da0a3c2fd8aed151233b20fdc5fb15da17c42f6860903ea07ec20c806513261c7c676482b89c2048c0a647438bf623341d383af0bfa21841a382c3058217c42f383b9000e000400e8149088e044c270846702520b6c13780a28c5f18bc3338425034a17c42ef84990d2a189435b87af0f5a1eac5dd8bb90d8a2c544ec8a1d03ea1832381c5f10bce0ee41d7827308ca30cc22a869b19d91bde6a2804f1a611a0e23b8cec8b5f11cc689440588aa30ca1eac76919f906ee27f83d4834b336c82880510c4a1ebc3d685f10bda179c2308419037613fc0d28d0d08a22da43f28b6b0d2a1bc46a1914b1a9106962f885e708c217b43128419034906ee02885f10bce11842f686250832414466d84050376069683687af0f5a1eac1dc83af16d22db45b5837b0d8a18a454c81a5161d06ee1e185ed0be2189420c87af0f5a0ee41d78d1d1a1a11445b48b6b06f6237c3148a9918f62944137827300d606ec46944058bda17c4312841907720ebc2028d1d1a1a1144484837b11be2a6463d826f04e6008c81544059a6e25ac2fb904122c60f6468a8b431a010dee3d787ab16d219645b641a583de2942062d1430735014602880c51835014606285f10bbe0694024837b07861814327849900a218943d787ad0b5e2ee43418d1b239a1012341c7ad0f5e2ee4317c47119a516be06281a500920dec1e186050c9e296c1fc86951a1510162388d0a86f7031402887af0f5a1eac2f685df1046148457b8bcf17aa195c1bd439b8f561ea42f385df23a10dee2ef80c50bda208c29081a500a201243d787ad0be2179c230890d173e2e5430291b90c9e296a0d2c1a519f903160d28cfd062a03121bbc01904ed031667683f300a2031467191bd0d660dda062c31500a20fcc06281f919da0dde02485f10bbe0ee41da83af074e1a54581839b093e2bac4b5802714ee226446383ef142618bc27f827904521c0c111820921ed0c56024903a83f3013c67b40c5809e0efc02883f3009217c42ef80c50c0a193c6a2839b093e009c61b40c587e618941dc83b5018a1d0c1f9917e818b284437b851712b9014606280511056189c07583150b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc3d687ab17422e7c3628b10813f0d542f880690bce118411a8d431a1a1a5422880eb18c60dec04f876f0bae11a423a8d4a86ab08d430681f50dee33c434a87af0f5a1eac1e38b1d0d762f9211ac7af0f5a33b42038695046a19346734235880e102432d8ced06aa011434a8235152228ac22b8ce708a2181c20a8ca51a1a303c29886ad1a721aac1cd8d0e8a6311443dd8475103234445d7877f197612be8928d0e88af0fcc20384090cb633b41aa8695046a2a4451580690f5a1eac6538d250c0e340c6948a9b08ae17dc3dd916310320f340f584ed0d8e348c5df83dd09c110266768355008a101c33586950d3208d45488a2b00d201243d687ab0f521e7c2f885df081211b45c68ae714c22e9424f83dd01b20c643888b9714361bc429485b303a60df46578d3f0e46181c20a88cf11b630844758845045e1e1c1328cc523822332204c35500d21eb43d585f10bce47b43d787ad0c9a0d5403487ab0be2179c204846116d9102667684070d2a28ac1aa80450cd61a5c11a8a9107a201a429884091072236403487ab0be2179c230860d14c21adc18c872488131eac2f885e70bbe10242308b8d15ce298424f80cf006a2592203c355046a2a441e8806900921ebc3d687ab0f522f945dd8a75063218b4374871107ba19345bf88bb0a62349439188d712b2101c2368ba0880f12bc22884068c5b17c403487ab0f5e0d5411a8bbb0f5a2f940228a911456179c316860708c22e848cc86f117a2295c814845111763422316c7af0f5611b45d087ab0f5a1ebc5f2804500d218348cc864d0de20f745e8446d80d220ba1aac235152228ac67680690f5e1eb42f885e708c2295c1aa860d0c9a11b4075862d0d7e2e7c5c483dd17261bc467b46bf80d211448cc8d0d0efe1aac23a88b28c5b01243d787ad0f5217b42f38711009e0f7427e8bb917122eac22886c31a1911b61f985f100d2179c23080490f5a1ea41dc83af0cae11b438883dd04de1a6a236c6590cae17c403485e708c21f9436e846d1a9634446a68a99196511b62fd87ab0f521d742a5842910c64164236435599da181c518860715220d541cd87a90f5617ec3ae854b01d6295c2f880690bce118411a8a2b0f5e1eb41dc83af0c5a19748cc84750dd627aa316c0eb0f5e1eb45cf8a5f0852218c563905915d61bac69f862d1a1d0d56075860714ae17c403485e708c208d45488a2b19da1ebc3d686bf22ee0d5436ec0690efe1cd439b919914a11afe07586070be201a42f384610f5e177c027857b0d7e34246a084510e6e2e6235fc5e700d2177c027857b00921ea43d6871101d617c423087af0d7e1cdc1aacd11116632cc5cf8a5f06aa18b631683ca8d7f1ebc5d983dd10cd175e3bf88231a9111d63d487ab0bf6226a1e3c7af0f5a1afa11acced00d21ebc3d585f10bce118411a87e508ea19a45d04235878e17c42f38ced046a11dc2348a910bfa17b42ef83b9076a0ebc1d3845108aa31846848c35004e20c442f447599da17c403485e708c228840758a2b078e183411a880708d22a442fd80490f5e1eac3d483b9076a0ebc1d38a5f15ca46fc1f683f308ea328c1e5884b22c62b1c2fb8735180a32ca23ac5f100d2179c23087af0f5a2e7c075835508db0f2c666435586321adc4259163113a17dc33187350dd60d540f28b110dba2e3c2c7852d0ee245cc39043c78be201a42f38461046a2a445158ced0f5e1eb431286070c9a0fcc2eb8a210be201a42f3846108ee11b423a846907720ed41d783a7078e328c656845114650f1e2f880690bce11843d783c71552297c53584510f090f1e07585f100d2179c23087af0f5a2aac2288b9f14660f1a555c5fb00921eac3d485f10bda179c2ef8d0d18c21da40138d1107e246d43ae4aa98f5e0ee41d78aa9171e19741378aae95531ebc3d6879f0b1e1e142288b9f143a0c642968bf322f1234688288848f0b343450e86bd0d92197440845d78f5e1eac022866920da2e8211acced100e11a45488a2b00d217f42fd80490f5e1eb43d587a90be2179c2ef8bef194e2344022890d0cd216dc8df8be514ea0fb41f984611a062e8422d8c3d046a349430384151a5230541178cbd044a115c5e386c709da2c74691880f0576138c3af858088af01a46818a910bda179c27384fd079a013c8b191de846b1ebc3d585f100d2179c2308ba108ae11643d68be50632189411a860d0bae139c36e83cd163a212c0f2889d0cc1175e35b87ab0f5a1ebc5f280450f3e2f1c371852d058a222c2eb88d90e421bac3c2881104ca211242fc04907da46fc42f48d199da01a42f885e708c22344510c669144123460348a2b194e340c2f885e708c22a443d787ad11a234a4306864d07e628cc32e8a9915371abc3558d23009e34aa54cc7bb1122206482c81eb0d920f32519c7af0f5a2e7c1e586b9108d234667680eb00d228ac6538d030be2179c230880708d22a443d787ad0c0e3494468865d04ce297c5cf8ae5187a08dc31691bf182a0f2c0079163153217da468ca2b07720ebc13780690c0e34940758a2b194e340c2f885e708c22a4467680490f5e1eb43d58a9f10de2aec519845b237e18b461e83ed228e2a64448881120b20b1446883cc953301a42fe85fb0f561ea42f385df0e6a1bac6968d2b0eba013c8a4857c952301a4676903314560ebc1dc826f00d2) (ReplayFast.packedGroup 6 0x1914321825500aa42b451e85810695101e062805d034a179c2ef857b19ce0d2e1d783b904de08541038cdb00ba01243d787ad0f561e7c2f885e7076a191402d8255152611841aa840513d2251c4c58a9d0fca2a545508aa3153e076425682a50a6a0c6c2d6858b06e20d2c42140c5842a101c32780c4880f101c10a87b3040e17c42ef83b9074e126414589d280b7017402487af0f5a0ee41da86450c86016c12a4407842a081c02e85f10bbe126c1e3825f19a6295462f43df99b6319c43b8c7687ab017402487af0f5a17c42f686450c86094420d4215842a097a1e3c64f15d9097e02e825e842b0ee41da83af074e43dc02e88ec8087336c02e80490f5e1eb41dc83b5075e0e9c0038001078e00ac0d28cd321ee339c012864522e220140218c5f042a09bc2398ad90e0620bc05343c78056008c66987ad0f5e012402e83c70c8a081c25a8c5f15b229521e3c05d0056097e0d28ce6846b01c451c40d78d6217da04fcb5b02da279202ec05d14ad01a61e38b9e80bb027c00a809f046a01b488085fb0f5e1ea4024805d0d121a1c03485f10bbe450406b849a846b41b403485f10bce177c1d783a7046a321467e8581068e156423087ab0fca2e7439c88b6813f17ec3d4809f0f561d7c1a282358f521eac2fd875d0f5e012402e868700d2179c2ef83b9076a0ebc1d387b30afa42e487b41f78ab207c6356908e813f10142f385df00d2027c2c085f108ca07c467e80f5080a1ea42fd80490f5e017434384690e76412a0f8c5fb0f5e1ea4024805d0d120ebc88f40f58f5e1eac3f4409f880a027c03485f10bce11940f880f519f907c61d783b904ee1eac4f48aa281eb01a42f885e708ca1f9439a8234813f01a42f885e708ca17ec3d787a90092017434384690c16182420287e5013e03d469e8d4b0c521cd482540f583e203d20fac8a510c507c604f80690be2179c232840507aa18a207ac4050c121ea42fd80490f5e017434384691a821ab4825409f8c12339c0fa81f1080a182403485f10bce11942f6809f01ea08f421181f70d5a08d63d485fb00921ebc02e8b470d0d07de404840681eb07dc2fe9161077217ec3d787a90092017434483a70511027e114860b0bf61ebc3d4804900ba1a2413c868708d23434228842d10ca218c8189059205e307c11e820d1985017612f82350bda027c31c85f1084608f40fb90fd00d2177c1dc83b5075e0e9c02e849f07be03d43d990f681eb17f489c405d84be08d42f6809f0c7217c4211823d07720e9c145805b083207d487e804907e201748af82be80bb17b42f8809f046a18e412f841921fa01240fb85fd08ae003407a8ae900b903d62fd87f280bb017404f82350bda18e42f8825f084601a40fa823d0832182c2d983b9074e0a2c0f8846d045246942eb87ef149e03d423b8ac523e1175e04f825f0c160fcc03485fb1a4e350c6858829155916ce2f685f1013e08d431c8acb0831115e04f82350c72097c87e805d03ee01a42fe90c080bb097c11a85ed013e18e42f8842300ba10640fa81f703e2182c23680690092179c2ef8355093e04cc57484fc84bf17b42f8809f046a18e420c83af077209bc04f8235076a18e412f805b00aa43f423680690bfa33b42d9912913d244e422b45b380d2336c04f82350c72179c03485df0f521eac2fd85b30eba15f4027854b19da11b43d787ad19ce333467b869508a203ac5cf86eb211d16ce5658069074e0ebc11a809f0c720ed41dc825f0c1a09bc12b90fd08da0fcc11480490b660d541478b2c8b67179c2ef8581074e0ebc1a383b904de0ed44f4880b100603d42d98d1110122cd465845b38efe466441340f581ea34b2298c2ff0295027e034809f19b5115e2f885df07720e9c24f828f10dd0d560078a2e813f08d403485f10bce177c1dc83af074e027c304846104de33b41aa8007000223a44c680a7093227a4437821505150d5604f8609075e0ee413785f100d2179c230860700923334228845707da0d546784409a0f2205a1aac4510c120ebc1dc826f0be201a42f38461081217c403485df093e179c23087e50c120ebc1dc826f046a0e9c4f4806b06aa19ac32c8a87051603640678213015227e405344578be2177c24c90330d350d562f880690bce11842fe87af0f560d545d0812b143910263f287af0f5a1eac5518aa1153e1ae4334904a813f027c30584571956102468544578a621a5422b4531813e182c65484091a11115e04f860b0be201a42f38461161641b422b4409813e182c2f880690bce118422887ad0f56102437182c50a621f9411a82290bf61ea40f48817102a424483c889d0b661a5433488910852152c39d875d1a8116ce22b82610cc514c611a82290dee32ac23ac68f03d11026676809f0c162c2c27384510be201a42f384610812115e11a83b9076a097c03487af0be2177c1d38a9f13d2003c517849f051e1a6c4038ae4881317c403485e708c211443f2866906f72dec823409f846a01a42f885e70c1a11840fa809f1a7634f46848451145a1f941aa8d2f1596294c8bb409f846a18340fa85f100d2179c23081f1013e0dec6858451080f0d541e3862714210f1e3d687ab174a1964550439b88a6412a1bdc09f046a18340fa85f100d2179c23081f70bfa177c1dc83b5075e0e9c34a862f0ede127c013835508a211548248c3486ab)) (q (ReplayFast.packedGroup 6 0xf3c8b188c4808b33f406480450ed21cdc075865911a61a5402e80490f5e1eb43d58cf119ce1b7c370864309ce0b141f98ccd22da41dc65040458cce031402180490f5a1ea41dc83b5075e0e9c022917b0e221c4c27f82e701a2298c89290f7149e123440e8cd281a3199c022917b00ba01243d787ad0f560ee41d381c30516034458284690d2a06948ca41c38f5a01243d48667008a0c248bd41a580921ea43d687110cce0ee41da83af074e0a2c87b80d109660f7466940d194c62432064c05d00860f0402486050cce1ea41dc83af104607ec8bd907701d60114520826f0cb210e455c40c599fa1eb402487a901a21c4c39e86ad0e76010c1e0805d224a181452691ef008601741e080490c0a0ebc1dc826f0f5a1eac06281a501920aec3708cf0834b010c07ac65119d9031602184350189034635686b111c606946a440c5887e03d2047cb13079901a623483d680ab01bc1e0918e80a31234225404f80ba1faa021c04300a233f2021c043002a010c00c89e900aa20bc04783b9075e09cc66d84050f562a8c3d78a9f00d2017418a804f148233b467b8a210dd6412a047c043002a010c1dc83af06ee010c04780d1018901a63d787ad00d1031667187af153e290466d80c519ee1acc82584690cd20f1c67640d1803227a2047c40519b5010e02a83bf0086336c006808f00d6101402e8055077e0124021800d011e01c430283b9075e01ac139899b105e070c574903901a21d6c0ff8c848387015402183bf001a023c03883b9075e01ac139882f19b6179c2ef857d0695023e0fc804300aa0efc006882f009217c42ef83b9074e127c14782150f66023c0e18a410cd619a457086571219085602a88c30429023e02483b9074e0a3c02187b3011e070e5968cc0811f01dc1d385df07720a3c2f8849f0386023c62f434b81ea40f4642429b8b760df4893429192d622645e042158be2177c24f8c5f19b61a0c38141ff8f5e1eac0ff884f0f5e1eac4eb8659143205b44ea41ff952a26e40b689f483f3015402e83148387336c23b8c5e838303f403040c59596015202dc553211d01460ff86670be2179c02a805108c201743d780490f5a190c20a83b9076a19143998cdb0bbe0e9c520877f03f209540e09199080a013c00b857b018a154c145805b15fd07060fc81ff0be2179c02a805108c229043bf805d0f5e01243d6864307e619141148cdb0e66177c0e082150af6013c6878cc5079621244259031158e08344038428838307e40ff85f10bce0154028846114821e0c3c0866700ba1ebc02487ad0c86336c3d5879f07720e9c2a685590e6e2e845d2866b0d2e19a45738b8d052203641ee80af14362e5c0e981c10a52070a10aca410cce1ebc1dc83a7173219ac1458ae283f307fc2f885e708c229043bf805122e217c42f3805508c21ccc2ef83b9075e085413780f503f215ea07ac7af0f5603d454e8ab70cae2ad210ac05500a201743d780490f5a190c1f98cdb0aa61cec10a804f1722341210ac73b00a201743d780490f5a190c1f9919922ba343a07ac2610f5e1eac81b80f483ff07fc10a8cdb08a20a6c2f885e700aa118439987ab0bbe33dc027857b0696338a0ffc29b0f5a1ebc024805d00a219141dc864300aa10541da81ff095e095214dc3d51999085602881ff0f5a1ebc024805d0772190c02a8cdb08a21da467885f10bce11843f2873707e61ccc02187ab075e09bc07a86df09ce47641e483f1109611a487141ff80a201743d780490f5a190c1f98cdb22e241dc14d81ff042a0f560288cdb0d6201743d780490f5a190c1f98b90842b1ac43d687af0092017402886450452190c02a87ab0f52343465d8769008a25ac84e903104f2083c34686fd0de608520ffd07700a245c42f885e700aa118402e87af00921eb432184150c8a1ccc66d87ab0bda177c0ff8d0f1a1a013c3b4857b09fa34142a98b9d17ba2f845e2865b0d8e2adc5388b1883ff336c028862500ba1ebc02487ad0c86191411483f30be2179c230907708a207fc2f885e700aa0144230805d0f5e01243d68643082a1ccc66d87ab0bbe308460f804f0ed215ec60b834b8aa62e720ffc45113de212442587c9158e00fc01e91590f5e1eb43d58ba103fe2e9214dcd431a161ab45c841ff863614d425b82a50e460e4c59588d6834b0174845405180aa06940278cf703fe339c02e805119b61eb43d586b119e21b7c66684e708a2475a12fc233041907fe02a81a5009e339c02e80510f5a1eac1dc83af0d5a1da467b871d170625ac44b8899113e18cc8428229058a097c0ff8203228e09ca12fc7ad0f560ee41d7826f19420794560421587ba2f520d2ccdb19c61ad42a98cdb20da423a062c4511a09016e02a83bf00860ebc1d39149068d015602e81a519ce016c1ea805480b70854103805d0f5e1ea42f885df07720e9c24d82890d1a097c1ef8cbe80ab0ebc1dc826f042a081c02e81a519b601243d787ad0be2179c1da80af00aa097c322805b04aa00bc2308355080a27a453f89470fca2a7c14d866b096e0e4c4b680f880ab085402e81a504f20154673805d1102334a02ac215040e0ee41d3828b00ba069402180490f5e1eb43d483b508d21a1c30180c5080e28f4038800d19ce1914321805504a9031602e81a519ce031410a82070086017402487af0f5a179c2ef83b9076a) (q (ReplayFast.packedGroup 6 0x1cfc4d8405d8e6617841d287990dd21e6c0f081dd0d0a0cd402e839902de24ac25b84ad139a19ec4e4405d872a14d418d85e9075a1ccc3bc805d0f4615442a781e103a207742f983b70f7e222c31288d922321c843b588430b6a05bc49582a5139916d60f081db126a0a9450543358bd20eb4399877900ba0e542f083a50f361e6437485b506691a160ed81dd141a05bc4e7405d83b6077402e45b583c207741cc816f06f224ac4df84b70cfa27321ccc1e103b624d425b84ad141619ec503439583b607740ef897302de25fa19ac395073215442a781d10a6a222c46c868482db1ccc2f083a501921e6437485e9075a1de42f983b703be16d488c874502da2d6c4ca8b59063614d438687f702ad05b60f081db03a20cd419b883f02da2894513893d0e46288a3a2c1e103a207740ef89cb13ca278c498897713c20cd419b87238f460c6c29a82a5108a1c3646d86858ed21c822dac7330bc20e9406487990dd21e6c2f483ad0ef2076c0ee86250e8a0cd419b876d0b6a278c0b68a248b6b20fc37481e103a207743d2831b0a6a1c8c46788d711b62394595884511a21efc4c2816d0b7216d449889db13ba0bb414c86850e1a26f24c2c66703c2076c49e83930532288c33e89fe91a3199c0f081db11a205b449e8393095a288c33d8a1e91a3199c0f081dd12620e4c25689e10cf6276a3b6c5e9075a1ccc3bc81db03ba23443b689e491a305b42ca8a26907f076c0ee81df130a05b44bb47bf8f4a0c6c29a88d10e451d1633381e103b607440ee81df1412256c5ad89cb132a2d643d18595063614d439188d711b22cac1c98b570cf62d242dc84ad111518f62f983b70c7a4462064c1db03ba03242e847378f7e20fa064c5e9075a1ccc3bc80c90e6e076c50481dd02d6272a064c1db03ba1d1439c80c88e6f076c0ee873700bb01745074a5f907207e252bc33905812016518880494ab1804529c01b227101660ea81d903a6249c02c89a8949f0fe45d34a4d8b3a06da520c799086a1e7251ec3290db21cc2519d14f0d064282518c3ef09760fc2517c4490972112a516c899102528ae27381349443000c8a645cf8b9e1e6250ec2dd0dcd286e2ba84e494330b0418e82c28f87176c2ee83f10f860faa31cc653192114a61bf82050c72466a1d3c4b9074e139429484e289bf13d428684de9423194422549f986820bf416149f5801e41324f7caeb14ee284a4f5c02701b927a613381e693af1e348a949d585ba466a4e8c14b029e00ac29049b987e608a4324499b8be617a4233498d83c2076c4c5c027091a03724b2c3fb12b308bc59a480183b6077c40049478e4e1b82486c7690d5a1ed2476c157221e3072475c26103d523a688781568eaf1d5c3cd48e388060fe460848d3864a0c7411248cd88061c741e6882f0c65038e16d82ea81c3038400380e29177105401083ec84eb0afc1ac82c284e309c41d58274916f0ec41d4831d04e607f2459c479212d226e004800b056a0aa406f4393854a12dc1c9488187860efc1e085c5093617ac29048778a721482437c31f0552084c12e4867803a054a42fc85f05860e0c0e7884f8a26213a42fc389028e073c427c5c309c920e629f853707dd20de134826b009d20c61c585c70e1a1e72417d163114120a6039848d088d209e354903f2231208e310802d0bae0fc429c8422903b19442488446901b185411244bd897a1a82405c23d0026007c3048615206a080c3ff8809844a0e1c18e8042900f1f748f1480588460fba401c59b0ef11fce1c5879a8fdf088c2fc82008fd717043ac8798855b1a1c34882ad22311a0e2de86828fd31a5433147e588a60f2a3d9d1970ee10dee229837a8f5f1f2442483cc8f5b1f3c3ec47ab8026093410147a988060f2a2ebc02d0bad1e7e074803c8f0f004c11e87808f0b009430d8285044d1e0e17183c68f0308041b082028edf147c0a8475b847e1854100800104491cf601683f08e771ffc11e85f904491c0e38987190a761cc237bc5cb0f351bae3e688508dbb0fec1e546bf8c4244b235cc5df0c651a6e2df85c509c91a662b984e48d2f092456d46838a720c2232bc477086119061bf8639863e18be157835b009d18b611f86150c9118a61ee849a8c4f07840ef801f0026189a298c1db03be14c2313c23d00bd17d600c81dd03be43ca1dcc61d077117c60ee81df025d17b62d287768bcf0fe431883d70bbf216445045d78c420fb22d9c4c70d41162e00e91488a5314dc25ac5c503f112ce30b878d0e2112be00090410f9240c41ec803f041e13fc24fc15505ce0542236c57308911196818904107b21bd410744578e16323221cc53b0e5d10d6327860f1769101e28c84e0880b0cb432043e18b8e0e2c386879887bf08cc31991b7041d0f5629c854702a10f265da877a878f06cc1dec01502590ee60158ad6831717240c543b58a921cc21d7c57309c50e9e2cc859f09c50dde05580a50562044a1a5c65100de117c2234043808642a2056c04301590d260218bb6867b010c5f8431580860cf2184c04307c10856021834883ff010c88e41fb8086448a0fcc0430be9013e02183bc808b1bf433b404380860114329804e8387007c85541a58a9611a422540f5889a03ae234844681a3203441b40c9813e289a02ec16f13a101263288604808b010c1e0805d0092011407a8604818b) (ReplayFast.packedGroup 6 0x1382412c01509c20e5e1cb81329017139c2768801802a045c4848e1284ff20b413f47f789ce38d42768e310fdb005427081330fd7050415f47e7879a1efe8be90428f130fec23dc5891ad107fe3c4866708f607fc2fb9163079a0fec1f987bb0f721b4c6b1800f057e0b9c1078229003a2dca2ddc3fb230116262fe891886ef17f410c8d6483ff01bc2fd85f714ce458c2dd844d079a13fc22383fb090217ec0ba806f088e17f400a82191aca0ddc27084f503fd140627a81f888f706943df8503112e17dc533887510b2136c280904307b616241fa84270b5a11ec6358c6910e11efe3698e6e834b17ec03787bf0a061f9c22683cf10922134820887507b6069426d47e780de05d4223854b08d221cc26d47bf8bfa17dc8b18117079a38541fd85831ad51e263698e2f00de17f42fb9163079a0fec00a90a51ab50d4e14c8e2306a6386c3c484ed235a387a3c4c6d91c3631442fd806f0e0b122c223844b0d9700ac51943539c4a17f41a98e1f0d96139c862801502661c1470e806f072d1b2e36c806f0d961e223d9c57308da0e9e1d3844a8d9713fc34c84e51c4e152c3b48897113e10f436586f10e8d1e262fb85bb8bf621648b185ba86a717ec27686d900de0d4a3b6c54109c11dae2cb81f88eb71eec3dc883a8e9f1eec17387b9041d1d1600a88c28e7f01b44ec473d8da639b239dc021082a0fba391c9d91cb51c8628f870d80560fba384c1e90d8e18ca383c8970f76299c44f88190da219740f5470588a2139c27186ff8a96423a36cce1d0da71144533468587f2462233fc55320bd19f611883f9011d19ee62484e08cf3077c0ee81308c7b122c1dc463b87f608bc047445f88be07e231cc683089518b67248e451c7e138c3b4895c8ba301bc2e841bd87560d6c1ae806f0bfa17ec0ba8447037a02a22e8c57308da117c31c45cf8a7a0fa22ddc3db01ea0f3a056c61301590d2603683488a53182c29445b58d621bfa2cac6af2111162e3558b5c813b1e9404e4585863e22da2c1c00f0b15154632790e88383003c0e0405d8c22017212dc60b1439096612d83b104b1153e32789d68a6b01cc4c54533802a27b2236c65308d914be00f873a8a0f18243ad44ad8c1218b2241c619090506e61c281b888cb150451e445780562002210c07313191016310873c8793184c45d43b58722173a1ccc62710150e5619783b486fb14ec22b4379870a1faa123c029048d0d5e232863286a717dc851916310b2140c1ed91a701ea134a1a7c40307990cd625f8110863716843bc431391a60afa177c47904fa26ea0abc6b102ad0a862c285d90b05062e003815d1486062c0a5429b94ee207a14cc303057d09de2cd877684770a9c14441ef9cba39dc2388e68837b12fc0898111001e00340558021084105660ac82ef11ca1fb20dcc7590b821e6a0bec1dd03be139c098417b9122223c368417783b6077c000814c82eb01bc22441718a3213920b7c51509c9056e2488a1082af1dfc38240fb8d6a2042018c1db03ba065c0188c8281930eb41db85f504dd027e128820080bb181c3938642806722b43394031806605f401840338062076c0ee803302e6269a019c1790063076c0ee80c9141200c45ab803306fa0de42e8817115a500ce0ee80c91396076c50489070be60edc0188b570d4a44640ab809f06ae165433381df132a00cc5ac8535063603ec0f0895b00ba07440ad85d10b761e2447788f1111621142568299169219fc569415b8be60edc35281e112b6076c50481d102e219ec5698b49053216e4256884282af0eb42f48779086a1dea018c1df019226540198b590a6a0c6c07d81dd139607844ad81db141207441d685e9076e0a9425b8157013e1de43bd816f02b60d3c1a9819f161a2a5c86f803103de292a0b7c90703be26540f0895b03b628240ee837d03720de41ba85d10fce2b4c591816f005e00c44378a4a82b70a944764157854a14d418d835702ae06f447641578b2a12dc04e403381f6032448381df132a07744e581e112b6076c504805d0bde0ecc0e883ad0bd205dc0198317061a0c4c5258b23161a18f40ba8b570ba212dc2dd81570ef61cb4202809f0dd22cf42ca85330535055e0ef899503ba272c0ed8a0903a21adc36c86d516a2027c2c8852f0f6503ee064890703b6282402e81dd075a17cc2f483b70f4e1e843d18bf716ae174404f874f0d4a446433c83c88067032419a817702f6077c4ca81dd139607844ad81db141201742f783b303a20eb42f483b7073a445460e8917237600cc4738825167a055c525803102b62d44150877b0e62027c312863b04762d5c0f184b70cb203ec54b807904ed055e064833502ee05ec02e8156866b241c0ed8a0903ba0df41ba85d102ea2c8a0bbc1dd0192272c0ed8a09075a17a41a78357161a05dc04f415783be26540ee89cb03c2256c0ed8a090bde07441ce91152376239c0198b3d080a0a845a8852f02ad00ce8dd853300650a8635b86d3013e16543b8417b83c2256c15082a5149618f45ab41778daa1dea0bac5ef0bc20ecc1d287090e5e290464641718be60edc33e86a4806700cc0ac40c982e203220b7c5e1074a1d3c2c68a408193076c0ee8177135901762f081db074a077c39980c90f3201743848707029d05b6442887f0a0d017606485e9075a1ccc3bc81db03ba05b402e817b02ea)))) (q (q (ReplayFast.packedGroup 6 0xfe47d8493d8faa205a49acf1f0c0e3c6a498cef50c163efa495c26722d1245e22d8267011124163c6876491df23bc44848bd856a0cd211cca490472241445e490988b620d2483c2671bc523c612e81fc91df416441a48ed8af2112a45bc3fb116d23963b3833691bf039c03140eb889a03ac1eb48db8e3618ca051c0fd0145235e12682e103f923463b48594919f0b140f448c58bf617e415648bb84622f0245bcc030db922161fc8d848e1308dc384487f87f60f5a41fc5f715d622448b1889d212220fc1e543198632198a034d04100d1090e5998243079521ce46f884a90e30fec43d429b8cea0a6c8f348458556013a41fc9930cc50a761fc909120b222240f388350487196c31840f781ee090c14e48258b7e44ca236c4ff08090a7607b846d05391cf6118822f1acd11b639e91ad08d91fde0d4812e8db301bc22f81f908fe111a236c2c50db21cf4162806f08da21144128891212207a411787071ad11cf63fb89df107d1b6639e87070db121162fe8996908717ec2fc90f4902b122422f436186c209ba14ec0f704860a72400c3290e6118b6423834e848f07740f080a28487183412380290bf20b5c17f85310586089c11283810486013a23dc22903d10a7607b88451002139c14e862d08f63962316c29d09ce138c2a584e109fe17dc42c83d9078a423c71e447b89c6152c4ce433783d6199418cc89d10290a7671d8e1700de0b14306829d1c6a224484881e9045e11ea14ec4e709de13c416284e109c6152c2ba85730c4a0c6427f84cd1122225c2fb9091087a21640f581e907b60f6414e822d07ea099462e8c590c5a382c72483370ed2210c2db8746907b1da43a5431989fe314c62a8e091c6e1da444888970bee4244447843d10b207ac0f486cd0e960f64132826306320cdc1fd883c90df0e1c161446d9c4601bc4489059111e0f3c368844d0ed211b471348458fee200607b8801107f1b6439e82c50e0d202e181915a900303dc400806f058a20fc405863b0e0e3982405c5fd0e0e202a41fc2c5104b1c1c71a480b843235a2400c06f002a17f470d90a51ab20fec8c441b58212029a055c1b501551fde71f84ed1c89117e22e845e8a23122428887c28d7f0dfc35f47f38bf21fca35fc3810d7d1fce284883909c11fb61fd8b908f1311445e947438ab2423a25ac44b145e12d239bc01f04491c8e2388e428e1b005427c81b502691b2e0ef81dd0259044e15581128d370d6c054467983f604b231bc69d098219322e8c59b0ee50e5e34d849a86ef0fec52d88c481ef46a407b43538aaa10ba163c48b089628cc22341a58c6e1c5a0bec301057d03de07b81a502fa0b1c8d684e706a61b2c2fb885909c213fc04d8ba907b20fec0ae8d6286a7139c7358e5f09c217dc27184ff10b241e42a583d9078a10ba163c4e7058e13b471f417d86ee46b4273817d0bee21642708e6100de13fc3c4417d89ce1384273817d0bee216403785fb09c6156c2b3850d03f2117422385d100de17ec27f84690b8a12841ed8a2f0a960d4a1bbc3970cf201bc4ec806f09ce17dc3e582c709ce13b41bb8e5a8cf301bc0be84e70bf638d42768e31002a138404d813509c613fc29e81b50ace07e422e844708d211fc8228e2c872f01bc27385fd1c4613b470f8397218906f628b870c834b06943698e3c834b06f40d245d180de17ec2e88573089628bc2e584a0837b299c22681bc86a70d4c73241bd8bf601bc236874305820afc0de850186fe0d1a208c7f30e2d0d4e44a833305810d2e1fd83cc834b069433c834b0bfa00ac4078500869717dc8b183cd0bfa1b4c72c83fb1ac6160c28041a593be06920ffc02b0822143c1f741a58fee01bc0d285f722c60f341fd85891ac9069614c81a482eb165c2cf844881ef0d4c0ba81ff06961b2c8d680f687ff114421440f789ce03dc163c8011ce503de27384ed18de31cc04d815502ba35942fb87bb045e1f2c40c87b9213a00fc01c81e903ce083c14b837307fe03dc16382c90e6d1b2e2738e6109da1fb472d434b89ce38d471684ed190e38c20bac17503fe0d2c365851713b217e400383ef07e64622365c9d900da140433cc6d31ccd14062fb811722c6411c708434b8da639620bac1ff0bf617e4037883b02ea139c280848b0696112c223860d02fa19e41f485bd0e461b2a33cc5fb0bf219e2391c1f90a121382365c72318f21b2a391c4ed0e451406273806f0bfa398427688251cb505d62fd883b03fe05d427f880b18ca1fdc272850109c1202e2fc848b22751fde72d85fd022e383c15f81a9101e005450a4679882218d40fc85c10d0d05d60ba86788a03156c2b3850082eb17ec41d806f14ce11340ba84470ab6159c2458c6503f21c1628684f509c119e603785fb0cf2396c63887048cf317ec44b8a6710ea113426d854b02e907fe1a9829903fe1fdc405867909ce20fc27f84e1013605540ae8d6507f608bc01f87c912d520fe273883f09ce17dc42c907907b20fec1e284e30a962114001842f20e2358a422c4e10bfa0e5e00a8396907f00542fb885907b20fec099815d1ac91e263c483d88cf3202c2738678907701bc240845d088d20b63e3885307b119e603785f710b21f2c33c84ff09c20dde1bb801507f608bc0998155007d19e633c806f0bf60f6c1ec846907f60d2c225844708ba0ddc2b381f90a1a) (ReplayFast.packedGroup 6 0x327402782b500ca0fcc0478147130604a44b8408f858a075c0ea808f199e140c4ba81291331023e39d8ce5199208c4047452982ba007404581d703aa0764030891b124a14fc1e3c5a309f9043618182fb05e633bc00e808b19ba07440ae8133025a0f1c2d18739009e06dc08682b5147e01943bb853f191a07e40e385288e7306ac08b8c80878f0f1c4d64191885e4344042416580de0862045c19102ca0b4416b808b02ba1ce40948a4d09c51ce60eb81d503a207640e9897112360e2442f8101009d022e1e181d703aa074c4fa885f011606160ae897081170f0c0eb81d903a600bc08d891d01162b8a0b2c01120e206444c382c106fe07540e984fb19de2624272837d0e720d7c4d281d703a6059408e818512f9059600881d503a207640e9812d124e05944d649898582269c4c484f503ae07440ec81d306ba04741a3891d02120cf24c4c1d503a626224d3c1d303aa0b044d2d137131306144d24987858200441e1814710be13844fa913704ef05740964191878609dc1608a57147e06440d384e509c630b4677837d0eee051c39cc1d503a614a408e89a513621b144d7452983ae074c615897c84ef0f0c0eb81d305ae0b7c15d8cef032e15dc13b8cf90a521ce4094811b09c2260c4c4837d0d86261a39cc1d703aa074c4b889a71362048c39c84e107c226ca294c18d0431065e15d84e509c604a40a3819689ef13dc27144df83ae07540ec81d312e2012c4934185858a0afc16083c30a52301c00884df15c60bcc0ae8c9d026604b427c835d030a07ec0db824b04d207f2294c2c5057e0b9c16081d109be0a6417f8c9d19e632d400c86410a5218246778cc919ca1c7420183de8ffb04f40064191802207540ec81d3032206240c7800d025a010449344df858a0afc17382c10786075c0ec829905fe33cc65a8ae5041e208481887cb0ffa00e460384df147e33e4573c6b112d5137e15f82c10666075c0ea81d103b2074c640817f0a9600440ae84e509c6283c26f8c2d025a051c0fc913702122472572c2c5045207941178c07003a2b94571801102ba04b402f8133011644da572c29919e607540ec8a3f0b0633e461786b101061f4c5754ae38432301a32dc2310cb52b8626a896a815701bc12381f908be02aa32dc86b0cb6179a17ac2f505a20afa56fc2bf05820c7c0fd4adb8f96458c01f83cd02aa2b66273813295af04b409985a3036d2b4e30986048c830afc16082030c820812568c22f21a9105e0868253082e019a566c18f10bd155e5668ad10aaa155c7f24ad19fda15647f04acd9d823aec2a98eb894bf297c74b8e8f0aa63a3252fd0ff0ab2155c78c44a194be1282507c51309c912d625a8f831d4215647b744b5896a155c2a98e9e896b283c752417582ea12d2565c2cf05ea0afa562c3030e31267e20385190606267c14c4abd85e200a455e82be957f00ac1634abd85e60c9c0a54abb83260e2416146a789961a9a2d4c5a9036d2ae6014910c82230ae40884ab78a520b02464d15b068a23221d3c5ff074e112225ac53709692ad6229842e955b06a40ca4aab9f3209f479f4aa984ce07aa551c25101c5035606a819a9543182c3048fc690570fec41540f780f203da3c3c4bb0f0d20560378814815b00ac05649cf8782273a313c01f0c4d1ece32987b2928f181c4a34a418c0e290246bc01911ad070600d81c091db01d447641ff8c2607fa41dc65110751cee309873a8e4318743904531805214c254fc00f01fa006c0314a9d80ea3a622e7c3c1004e03c22a3c5470b9d2a6e0d48192953300547024a97877e41ca54ac06f058d2a4e15b8826952329a41a74a87880608dc3cf4a75889a110a538c019002235fa535c48b229d202630488088e6f1854124873694c7004c101442180e61234013842094c30f0459b4a37891a28da3c5c48d0f15284e5098a7d07ad23b632988ec88f70b1423d4a5b89ce1b9a525c3f904620252406c23f10191a9626182b70d49292632890e8901318544044a418e4e1b7a51ec8a10c6528be2aa8430944f42647054a258b8e1e5a511c2b504ad273627389cc943f1ee484c4a158452083a46dc2c511b61b92507c5551ef128368ab86e4937f26fc505c6b50d663f5a504ced90d66272a503c45b079527fe18c81e693db171c3cd49e590a221b45b3442187da10841f849e38ece1d2a351c6a30e21239616288e493c306dc0984157912e232c0ab49dd8ece1b9a3c3c5e50bba13042bf84448c4f189c3c346398e4e1b92210c421091a18e441449db8ab210ba3c3c787188608f43ff822504060a9c1c388d3009d202681a823f0406202410049d9870a1e7236cc6530db10b1e32882c693af0fcc1f549cf8ca618124e6c2c50dcd272e76686b11d9d272679486b11e5526fe7e086b11f8526164c2860b0c123ffa4dec5f90a3e1c5a41fc45b04ce20fa4ddc27d017d26b6083804e932f11444c94995927a07aa242c493090a07e24c9d16320f22d924c6c47720a522ee41788ba8db71b6c3af45ab88ee16aa4c5c0fd01491b6640a856d0ac21b6240ac44b102a11224c2cf130c0e3c5237bcf470c0e3d2a351c71707161bda2d9c6a30b660ae415b806292ff0c8c398485588e62154458429b8d2a0a6a4b9c97f0c1225ca4bfc97f1d2124d649a86090c1640324bfc6071d2525ce3058ed092bb3bdc3038efa92b7)) (q (ReplayFast.packedGroup 6 0x154c217409f8026027a055c0150155076e16f86e6837f0b7c56b41779032233a0a4c0731039034600880f0819311cc8e140bd802204ba058c7b110c5020613e84a280fb08bc8a2820e80f708bc0f440378782086201ac477145d00c601a803103b6077c01b8003000e02040a54037806e032403d8247186101ee0bb80378a620edc1d2807b0516076c0ef80370046052c173814d09fe00d401883b3075a43dc15d807d13d6270c668407b83b6077c01b8023029600d401881e101b6000c040403780f217d401b85f30bd2118c298807b18b6332c66b8453076e0ecc12a8c9f076607841d683b7074a43dc604822f01d2250203dcc5b03be076c01b801d029a0edc1d28531051217a42f9807908c603242f0807b09360f740088b06806f17d42f98037000e000401a8031074a0eb40ed81dd032a0d1c32984490bd22bb41238466806f00d401881db03be052c15d803700fb000c3654037806a00c41d283ad03b607740ca83470ca611241e0800d0be617a44a1403583c2076c1db83a50a6200d401b802300e60c3c49b80dc806f00d41d683a5006e115c2ba8573068e0b0c66880bd016200740a4807c816300dc05e80b1006a115c66880d10aea0e941d68573068e0b0c1738c090bea327c4158cca82ef005461840d1817a02c401b803508ae15cc2ba83a5075a0d1c16182e71346334205ec531196d02c62988035006e076c22b8cd103be13fc0a6801d196e01f62ba83a5075a15cc1a382c11812138427382c5199618ec2fa8c9e806f01f466f81df03b613fc0a68007029e05dc0ee80370326020615d86ca806f077c0ed84ff029a00ac0a78303006e140c08b8c8880fb14c401a807d000224b42f785e102ee14841db83a50512000c2a585e103b607741d28cf519be045c641857903261e6467d833314e633ac328861909161a4203ec531196e077c0ed807d05ce249460481df0bde17840ed807d05ce27440a7851f19a214c401a81df0bde17840ed807d05ce2744492814f0a3e052c1db83a50512316c058808107b102c617381df0bde17840ed89d1006a0edc1d285310512053c28f89250296001c58986e9186202c4040c3f3010102c642b87dd10a61f1c0f081dd01d200ec01e8317041202e405e89290b720dd40b581bf01a20bb203ec531006a076c0ef807d060624b43b7892518b617bc2f9841b076e0e9414480b10103001c58983c10102238c21f826c816307840ed8957159202c4501426d8bde17a42c684fd0be102061d683b70f8a2c2c4cd827300f501f601a807d00de2c4a03ec3b7075a01f42fa826c80fb077c2f785e103b627441db83a50a620a2401a83c1010223cc006843b088201f46388117189901f603d8c3f022e309a03dc1e103b6077403e87f5072e29fc03d89c0872f02c405a8a1681030edc1d28531051200d40f081db03ba00740a48c5b186230241cb80e9127624bc4a68969010210cc4b1439783c207744e2895300f62a0a01bc117192900d62f085e9006a15f42bd8aff147e24cc2f885ef0bd20b7c27e403599ae115c06485310a960ecc0f081db075a17cc1db83a503be334487b8b15072e0a2462d8473162e10ac587886509fe4104818814f029a0f5c173801d041e302401a803712452c5e0f081dd089a01f40548c30962b0e941d983ad0a620edc87b845719a2076c0ef8023029a052c27f84dd05ce2c544e1c02303c2076c18789c301b92c5600185f0962703241234b11800604ba583c1e103be2c1a587c4731162418c21549ab817a439c10649a3802207840ef805f00c2252611483f301292516355908e9267000c2f081db03ba17a401881930af924b60ed81df161d01f60f081db125a01f44a48081126602dc4a2494983c2076c0ee8929016e249a03ec1db03ba01fc059807d134524b6496807d135524b60f081dd129202044964b0b87660eb41db83a517f230e41fd8c3491c72c2c4718cfe844308fc30a8220961f0c0c0a54b0d87fa0f7e38e83de9617238c68383fd1819270e13c91da9357076c0ee89c3016226aa583c01d00c12c0e1df90ea93d707840ed849513d52bfe2f085e90afa0d142bd4af788f20f6a532c01114c927ee16284e716dd253e2768b6e8f8b07840ed87c481e30f04078493789220a2a471c8e318320fec68b47c593f61f144a780b7126d1f160f081db0f892bb61d683b704dd2b9677a8ae3822e3a1a3b7c02b0edd03c600d80f0956f0e141a349b38ea61b824d8c2cf057d269600c8609134926be161802907460e0420f8ab902ba444a4d6c3f92301269e229905c934b0bac31782049333170427247758eea1dec2ae85a109c510e639784390ed91de623c8676844b0894154822689ef1dd440184f70ef11e761af83468b271e742c985c709c9262629e854309c1200629d8800930f08fc1754983856a045204fc609013d25f61c4815092eb1e6c8678798924b00740a548f38782462a147c2ab051d2116155868c8eef06040e7473980222b5a265c387108904460c3800c821b44ac89b408f89960442045c15d011e043400e808b19ba075c0e9811719020b7c09682c1030623cc895452984fa33a20e8c2dd156d0436017810c811f00bc047810d80060014571408f99de022c66e808f09da3322047c2ff196a00740458cdd03ae07540e881d306060bcc17d8cf30a5204340ae82db05ae) (q (ReplayFast.packedGroup 6 0xf144c8418d83ae07540ec81d308a602143e887cf0f921f6c431803b017627541f98469214233a20c0c82d199e00ac08b8c8103ae0754045815d002202840a5915b11e606040c68cf919aa154c4bb482d83ae07645698c0707f62afc01d84d110592b4e08b8c81011600740ae80110296456c47981c519f2335462c8ac988e6162255fc1d703b20fec3d7c7af0075033e25f80ce952b0b7c14c4a8985be0afa541c78104e529f641082e7159e339430483c110420b9c84c8ce90093183c0244a5185b60a6251cc37f0712064a509c479142528ce1fc9042945f01ac5f349b190824074358901a90831ad435990268eaf29f41ed430f85e226c2028c07300a10c2603581c5061e013c1848bd8861f01ac14180ff061d1a0630e851507e3139427083f1146216fc2cb883903f1172e30e83f10e32172c1c286810ead10ae037842a8a0b210486b8504944316fc25c81f88a8b15143964a17877e2b4a50ac06f07b92826140821e8f270e7c1d582888957185c255475988e60f5a0b2c3c102c9112e2fd85f9088e112c84185990d0e0de43c987590afd142e27184e10ab6142c0fc4a0388b61b72067c0cf022527ae154825507420a224f0c6ab0e3a45924eac47708a610b24e8c2bb1925272e3108a8892bf00644ea44a787fa257c599445981d200e204ec3f91042206c42c87cb22c622241eb83d9007e20d431984a70b62116404e49c585ce28524e1c9c307f2416a4e1cb631d85270600e8b8493470074008815d134526ae59d917d0db9269622d8a669347019402f84c90831266e272898389c2152c273905e92fb258c2fb496d88a637ca49bd163126d25a68b381e892c721648b1895787b2254e27f90c5079925362738a66928b114447745af88a216ba4a1c47108a221aa4a0c45b04ce45aa07ac85922c60f5c07a83ca927b0fe449e40eb92d623bc82080ea927b100c6d8403d92d642743e4904107fa00f41eb49058aea2414272493b8bee21645f49052848f145c12349398abe30b2367cbcb0d9d24de83c8c46926744f4097492f8bee0ff45e149058bf615d403a890491270fe44498908925b14f409740b5841a00f605a803c848f091c27249298136278236dc5fb05761b6a491c4e5120b05d427148e38c76217c4cf48cf88aa2432344c2c11432010a255c78d0c9e1a22224c653089111f6255847c8f330d043b2838b05850e3e1c78798917f0e8c3cc439386fe0cf207cc39312da03e2442c009001628e20e8c1d1205921162fe86010c8e190c154832d009d16de2db84a911151f0e15c88448927106c24987c290e3008c62b484d854a3a1a41eca2122c120de2cf869b898207e225bc35d0d3503e625b80f890573bc41338dec904b3e9434a8fa6903b09f4724481586b20e04027405b8d6a016a2c4c6b50b11202613384550feb1a544ff47f38d66259c82147c5897e260a3d9c47904fa26aa3d8c61915d11dae7c282371dcd1ce626e86e68db335fc4428d7c8da3172429046cb8b922492053c4b9014d1a0e4be81ce889315842244669838a064a152c2671ba503e615280f8832f15dc8ad8197147d10162df87c286cf18842028a310b7e07e2048c00302ba04b404883670e71190601181c5029918ee4cf851901da063c272462f82822b5a2fac4e709fe26b22f9c61300562ba46228517015a07fc2df85e91462157c0fc40338d2a00cc4b545f182ba0532122c241048a013a2f7c64f120917a6270882509c9178650486b5139516262a990528afb3aa42a7c1171f4514c608b8ef489971abc5ef44a18ca61082242d0bd0419118e16182bf0d7e0d64027426d846623320ddc4631de217ec777826d08a23bcc226845b1bb201bc223846912ba06ec77a84ed0b1221c46bd41bb88c63bc42fd8eef04da1144779844d08b63764037844708d2152c4ae85731dfe1da435685f71122225c42c888f087a20f419982c1058a1b4427383c503761382231c26d1dde1144779845b13be3762018c0310c81074601881d088bf00c42654175806205d21d3c031074d115e0188abe887f00c44d2443b80621282219c031101110be0188484885700c436c4429806220521eec0310f650ede018845e876700c454a42c780620b1a1d6c03114650e96018883686eb00c4341433d806218ba021c031008502b601880ac862b00c419e430980620c52176c03106110856018821483f300c40fc404f8062013a136c0310a963bdc777895d04da3bfc1768ef106ea3bcc1cb80ad1de90e5e276905c86eb09b41ba8efe862f22d416042ed84da3bfc17683751de50bb61768eee84db152c1368ef312ba1ab418b8a5084db257435687690a960e5c77a83a51de209b477e85fb0bf2224444b88a5087a197c3a386930efa1dfc8e28ef8874b0e5c77a895d0d5a3bbc18b85f710b2458c1e784e712710e5e777895d09da1ab43b483cf1096213486c889f107a22fc2ca43758ae615e4572431788d225742fd85f90ed21ab44488897114a10f432f87470d261df433486871df10bb64ae854b05da11a42388ef908a22674217905d128a1ab435e88631dfa3bfc4528af50a9d0bb6228895d08522194431904120b20f3c27384ed12723bd2136c51509ca1454123c02b006217e41f885bf146213843f9876a82b701cc0ad40e580e207240724209927a2d020f0c00700c1077e23889e683bb) (ReplayFast.packedGroup 6 0x162e5e180d689bb0c0c0768519037211920bec17d0602187c26e4465857e1394270858b0e32184423249198f1a2ada2e5c02b077e0c0c076861d0b9618120d5c2ff005201c40e28abd03260b0c19f804f14120a0415a80da832706ac19c819290c3004443048d385a60b64027443b801e2a5a098c70f05be0afc0a0809b85be0b0438784fb034e04c404d843b0b3a44d2244c6530ae6110a23fc48908fe07e42a0850a905b01cc01382c681d70fe40754807809e0e9412581fc900b114c1cb462b85ca425211cc62b04711fee01390a08ff3214440c884920621f7e10787dba3a607a23ecc3f917811f460168621044510ce01484328f9f06a488447578eae27f20f0c3d710f64104570419d82ba0782044c7cf20b202241e7819d1455178e2ed85e315a9078600181e0819b0efc1e080cd09351cbe1df876b0e5d0ade15b82568e5f1cbc36c840307f63c4a397cd7d1e0e08cc76e45498d060532197c549065e1cba3e2cedd1dca0fe476f47c3845e08c46d2476b8f861dac6cc47c3845e08c46e147af800e05423d6cef51df613b477747558eaa200a39cc02905fe14a2372c65308851afe432904117511a3611889688b170b0c38b87150c2e06e22afc6b51121060628f861d0302101a294c2bf09bb089c1614175828204b4098800309ba05d2288c7170e260e144f64227844a089c469881486eb0d6401686210d7e08941ba44df85ae2d2a1dec1a90779117e22d8267164a0f3a21dc4dd031204c21f7c07307b90ed63568da886f31aac5e5858a86eb234c02741d98eaa1ce20ebc5930eb907562fc86e483a712ec26480dc832317dc23c8a84831b17e438b86d7057d06163558da881770fe4045c95316ed01f60418cdd00fa138405d83f31992022c60381d703b2139c3d74181805620e44028a3115d217cc6228a6b146e14442ad843a81770164667802b01063374664808b180e01f40eb81d907de184c2708ce509ce100c1a786eb0075022e0c0807d80b2333c041851719b9016603e8059076a316202cc08b180e02ec1f98059185e05740e0412b89fe290a05dc07d0116301c02c8c2f010633741e1812b03b2074c40380ba80fb022c603807d19aa0164617808319ba0f0c239812b93ea3162045c08319ba33240eb81d9011502e686383d880fb33240418cdd03ae076403e8c0701170fec01d87c90f8e2124429895680fb020c66e8059185e01bc1e1891880b3332402c8c5900fa04ac05c8c070106337404580790786075c0ea81d90586004410c815d01e2249466a80c108a6246c49091370b4e44f205cc4ff017233220bfc15d124904ae02c8c5900e2020c66e807d09fe33241e180b9131e301a05cc3fb06f101f602c8c591992020c66e81d503b21384272854b00fa32042ba8cd508a6064203ec08319ba0f0c0eb81d503b2074c05c8129024601f44b880c1123502e666481d703aa07640e982bf0582022c1998c0702fe0fec5f187f880fb04a4091812b1236031c4b8405980fa33241da846906ea016427384df19aa020c66e81d503b213740c28442810b0b6c018407d83b2074c66480af09be335402c818d06ea0ed42348085017209e423c8ce900f2020c66e81d50d32217c03e82bf05860d6455b91370d1a023c493407d9992075c0ec82e70116301c1fd81a1007632d43e5807d14fa3272042cc81010633740ea81d903a61f643ef87cf0ff602142268443088e217c2a584dd000e05fc0a6833302460b021daccc903b2074c05d87dd10ae0f6c43f84ff0302301a1baccc909be33540ea81d903a61944674847908b6117a0c6c0591992137c66a808319ba07640e9857500ea139427f81750ca233a423c818c830b11340428bb1079d016666484df19aa020c66e805907f6301c1ba808b015e01e40418cdd03ae07540e984e310be0afc1618359149a061202cc0591992137c66a80af00f2020c66e81d703aa074c1da84e310be156c4d48981036e046c1ae82c089bf07540ec81d308a611cc22fc0850f5a02ea1dac08319ba0dd62ba84e280b3020c66e8059042b14e4270405980b20fcc66481d703b2301c01d87c91092280a02cc08b07e602bc03c808319ba138c15f82c3042a0d645668a4d00b2137c09742159992020c66e81d909c613842ba855f0ad60dd466a821503f2114c23984c912c10de60eb81d907b2326c01d4083810633220c6c0bb21de0f6a0c0c08b1485047e0f48119858a0a62082c59f03f1033e22a904a810707540ec81d3022e32044168ccf077e00ac4078c2f0302301c041815f020a000c00c811f023232740c68379124e033c3e28ab9134208bc65a4379822e32044168ccf0302020c01583bf101e30bc6038105023e0de20c6ca3f19f20ee40c6837982720afa0c6ccf303aa07640e98193032a249c199833f0672152c1bc804f14e61f0c6744105877e23cc89c8cd5031a3162041c02b03ae07540ec81d3010605344b8814b123a143c28d81ab035a0bfc17d82f3009e117c0fc8cb512f6041426484bf18b242842944083980e00ac1df880f185e075c0ea81d903a6071462c818d19aa23cc00c8c9d076a11a423f80bb021e1f6448d87c70f9e049401c808303ca247a1dac019193a00ac0e28c59031a335403a845719d2075c0ea81d9077223b467983b519f2035c3bf87cb0faa25e401d803901060214092812703ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d46e98d6d1d0e2a74705856d845e2a32233c2710792045c6b78e891c1a375442680e9127e08bc74d83ad85fe272a156c619104e22fc1564375822e3a9a166c375021e0b3431e89be859b0eb424582cd1422186400383ed07e61944221844d22b90b36166810f08ae01d41ba800714d616f42bf85e5091618641f6806f058e19442b6863d07c2080430488c5117e209a1f0c63f15250806100878104e50b36087845700ea0eb41ba800714d6122c30c83ed07e601bc32884670d260b3415983e10f2a0b0c13a834688cf3bd46f8847d08b6119a2b6c63d0565151e32883c1176911f61338df088cf21cc1e5442384be2cbc097438f94d21ea2159c10f09161864328868b059a0acc1c743ad9f2a0dd624587b0852b159c4ec421783f2119c2de8442821f122c30c86510782151c08784470886001c2b6856107da29ac29c81f9081a085c302412f846618c2087c69b089a151c24588ed058e1864328882d078200ac8f2913b0a1e171c1d983ad098217042d385a508462ed43ae812f064e18648f2913b028204ec28784230ec21e44312861923ca043c1f98ae9058a199c1e8835906ea09cc02782950d3e0b6c23e8f950796214440c8f451b4601ec77a447d88fa23943d6916b1bd6265471c8b411b3923963d682671bee13b46f5447d88fa045c42645b99ba2099c70b447d93ee252c5578aa70b7202cc23e469b89160b1c30c802107660fb453585390982170434d81f90b4e433234dc5d908cd151e5a585468b8f479489d851b0d35151e0158619058e151c2459121085629ac47687eb15ad170630c83ed0982167c23342c7800600041634547891623b43288133026a151c21581b7149a169c22142b3891619442e385c114d6001c5084273a23e09cc159868a81f303e433147b381d21eca36dc63911ca29021c5c5fb06820b0c160838b0db622d2592c50311612c8e35586b31fd12c7e35589b0963b04e406d46c7951e1b1a019c6b10efe00ca58cc3f90fe52c5e2e280dc900320043894367805a0d9a3edc7db14512c561f989c0878f00440ae83c682ef05dc15f40bd82ba02f23efc8910f7642443dc87de919b08dc466476f86061dba589c6d712a22dc2587c6330e36312438b47e789da1f9a35cc23707fa1ae45b84b0b96962c1e0ae8ad695ff08442348afe94a717ec3ba875c90730b4402747778d5a22421e3c5f9078d0e860088a528183057400e819d00ca0ad4060825707420c943bb812c878f04cc0968839078d2bfe13c89d2937b2aac42d476f8ede0e544de44a78cb6129a57dc9c1033a288e1798a2295eb139c8c046e389c6181c16087550dc52bb61188ae587f21fe41e64ae184622aac3fc8a3190b602ea1b6c8d31491030e003800300ca017c06182ab06d920c6823845116491d8616187630ec2193c418439f873e0eac19d8a310ec2193c2c947758eea0d945a5412580060d1451f8579024a0662120c2411301295e16b8a5695ab11cc4574ad380ea0f72566c4ff0a9621524d1c7051345043600380030bfa0b6c09982c1021a04b2529c5fd14a52b061818716957f44dc0964abb801e29f2559c7fd057d2ac61178aab8f7220643ef4a9b80520bfc54d470b858a46a2113c025044d1b8e27082bf0dc60c8c3858438892717f42fc82990606124a552c851188d2a6e2fc85288a4f0c9440a4043864e010a282c5b107a6149c2824a8f863e0c9415f4a8d88b6099c10489e895170c8419382be950b01b454d4a7d8782467a3cfc4030f3d118e27d860c844b0c0411243138e3a1aac8c24225805a0894189846289271e34872855109261c4a524cb4b057e0bc40274a3185861d8c1608365063a013a515c4df009e0b44510c2f3057d1b1e129804e8d8b07d43f4448f891e07e2361c6c30d8a2ac43648ac08d8b1b1c3628ab28d872a3c54686c3151527be2aa898c8ceb22b433a46a584fa27ba1c1c38301b502661588099225d192632486a50c8528265558e3893b3156c0fc49af88a2411c1e584e707e6246a4d4c71b0c991b8637086e70a82455a4d0c0211b452646119840315b50ee6010851f077217c40ae85cd0d0516ae13e85aa8c530ff4119889906ad1756117896884ab171431442138552084c12a430d906e2a94013830c86cf165c41c83668727006430482db1602038c15f8393040902e61fc80b90ba91b5e11b81e889271b5c400430d8bba124a0acc30d02b11e8617d89ae83c30fe40f0476b83c61daa2dbc7a10b6d03962ee80e4810b00640424367805a0d9a4bdc33f15752576550895c8bc7178c4bd40cd8b9a03323e7c0150f9d210635788409303009450445f1803a17c23fdc3c11491189e00986268c73181c31c4393863e0e4a24ac4950ff51d561af875492f7166451048378a7e20da34bc6150d2d020e0418cdc80b3016466741578d62055a4bcc7270c0e1b7c1b2863892ef00a417f815092e30afc091814a821f1324087496184ce2eba4abc4c508c11a1e1c683870295171e2e285c70d0d254e25f9060925b14dc496491181ba125c488492789da26b2353c2b90d4d24864a881e6923f04e41de491d9d52140c7564915862a1392488c48703f1242e84f8a288b87170c1c1818f039d23fe2e389d891f30e04021472f877e44c2336c0090c02088c4858915122223fc47c866d0e5d246e5208afb00b90fa630e851507d1) (ReplayFast.packedGroup 6 0xb6626a88a7099a06f416c85571d820bf475f80ed0666225216cc4d5114e0b640de47138aa6147a16cceab05b21c4c35a8b328e272a4476b42d98e4e1e7414c80ed06060b622e5c4ed0cfd147e2fb91632146192c82983d3234d0b6616c89190e250696181851f0e4206942e546dd845e1fe436e4831a122426a3cec0ed060614423a9c4fb080d0bf61b782df1512251c17e879c89ab3a9c0de88a711b63aac3a98eaf04621f7c26a87f9208d06363b7851f060606342e54753837a229c755875312a21c9c418878d22a920c675887271d5220c48208ba909fe2b023a9c1bd1d5625443a987b092a32a4475948db9d123aac5488a951d251d4e16f836f0ea6251a453c8a71d59200614c830310022b12453c1bd09bb146426e486b88e221aa1a5c22f07f62764555896310a2205c1a586c103d120c642488a7135d1b6e22886db09ce20c48b78767058a251a46cc3f30b9114e6852817f1486172429c86d0918f42942e4cafb02fe290c2e480c0911708cc3de487588e222ba3adc2e7166d0de627383788e4b1aac75945e189c6138426dc54b09fe41a225ac8c7154906f60de8ea685d308c40bbc1f302ee1ef20dec8db1d5606f417484cd0bc22ccc76c42e991b606f42668eab05d212d426685e113390ba652f88db037a13342f08eab154e0ba426d83c51d8608c42af909109d71d6c84d44db9daa3b2411883f90a061f9c04a88e51dad0ba675582e90aa613342f08897078a10f4596860706de0b7c369833309ce27743a543c5912e21d42a985030fe6136c1e2805a84ef0d1c1ae827685d33aac76484cd0bc2140c64c8c970c4a25ac3f99041118e0fdc1fa83db175211bc36984ed09d63b5c57e888b0c0e1c6c46c895105d21c92553ca5f11b606f426685e1154e3aac599c553133926564ca8a68954f3aac2fb8b33014227646bc4a5f91b606f426685e11d56297c4ce4a9389da157c2c4905908d20f341f991e4837b06f475a4a6b88a24192513c2c515b506f675588db1d5a0f0c75b86b108a222442fb905920f206f475486dd20ca35b47058a8d154d06f622883cb07e606f246dcea71d6a289c46d8a6b15263a1a59bc2c50d192a4e35982e71d5e242c74c4a2791b6289c7434a8d88a6312a1ffd07907fd289e7558e9915262ba246dca6b11b63a9c75a8eab144e2a32599c007132d2a363598b2b1d65289e17386070d66133474c896b0bee40c44638a271d5224745524a27877e10d45468a26954b445c4a848db9d6a3a9c74c8a6b11b60b9c7558e8716662a9476584510d5647743de9163045208bc1e58b151ae52a9675588db154a2cce7568607184a2cca4e6c76713992cce7548eb1165f114487c836710c613fc82c8d1909c12a9e4fa8dd2944f289c7584a6b9d6a29ac5534b2d9d8e2cae27686d294d73a1c7538a8914d52ba67578ea908a22abe11887f910692a9e7538eab15123ab4552ceb3126f24dc8ee4a17942e0afa549c3f11d592a4627686af0da529ae3598a6a951b009c4cb4a6b857e0b144138eb294d308bc3de45d5858a175246dc0ad1d59187e0aa8ad686db43ec1b642258c3e08923e8c7bb1122462440c888909ce236c0f4446d8fa2272c13c82e70946055c234846c949b140c59d476f8a3e1dbc2e545df8bbe410a516c50307fa2dc42efc5df211905de1738176890b11e413e84848d1f1a3c4b04a23820e094c02f4a17858a426a493c503124d146e050819d1382288c0508011148605fc28d80c0905f192c417908c942708a43de4a1180260742507c01903a127de1fd87e68eb70b143ad49d9845e25ac4489031212226e61078995a3a601ea2e3c6090345137627284e109ba0c0c4cf90e50b8d14be8468a2d03d1141e11e801f0a5e23e410f4221844223e4283497f8c2a1ce24a8d04120620f644dc820e9297143449fc3151456057420b48ff9676254403d48e585ce2a22462ca91159d097e1a78a6904bd1aee35d8632917f08c43ef4873885e0faa1f8c51700560fc2427c2ff2059209e27687068f63181c50b47ab85c21eaa3cdc4ed06f11e4635785f722c61f8474447818bee458c3f0476184fa284a388c0f50bed1bbe1fc85ae8d9f11dc5d146bf89ba1392259c6170f1a12cc2a085a88d47216c3dc8853111208cc56786ef0c65041625c810483df07bc351900b08e63ff2351c47908ee3fd20e4c1c901b91a6e85e820e8a0b113c282463f87fa432c12f43018602187c01485288c7b008c1df8c568c6b3bd46228ef08c63071454245db89da1b3a2e3c84f226516a6388897f0e310da61b485a88a17142c2b384e2891f0e143cd44818ca2110c240848e86370d7c18d45c19c7a09f47a145a78002000c22385ff07d916967a2827d1c7d15fe039849d1c75085629f82148917122c4144235804608d2026c2b5098a025c02681148227131408944678d2a119a260c02720dd0146028848b8bfe28da23fc61d08fe1a8a214c4c10831085e2ec85dd0bb616f42e28429042d119e12f8457a36e04ba1f0cc9111fe2faa1d6c2cd07590ece3098bb4875b145447f431583f20c54507409b82ba026a1b3c6bf21f10b1e4368aa4856717dc23c91c2855b1884270836709c9080603a8575074d043e16681170ca2186424582c700560ecc8f2863d05660f84087913b0a36131c15686350402115c03a83c9105a0b340478467075a)) (q (ReplayFast.packedGroup 6 0x38e209ac4790d49030e061808f012e0f4410386531f2e08c408b8f950ae6248c27284e309fe14dc54984851b3a10a47cc4105833a0862061c08f1c72030c08b808f012e081c32983c11f2a36746f585730d320ebc11787b3034e13d461688e30f32144c7cc8329062a12045158105182618dc4f588428187045c047865309823e52047c08f012e045c0ba8097011e04d408b8447045e12241f380c3042512261f383fb045e3f046f88fbb0f3e02745678a930f961bd451e4447822e368c34c83af09fe139c4d68da482eb35741f38e3e826b025c04781170ca605a40ba813511c6368a0bac0970ca605a40ba8135845e0fec555885b10a20f5c1e683cb08d2139c22684470dca000c2b084df126629ec0aa8135007e0b143e4881300f50f9e34c83af09fe139c2dd42139be21ecc7de4175811e045c1e0816907ce05d46098da30ae60f7442f8699075e30b41c58a53000e14dc3c78329090207e421b8a2b12e218dc1d88213108505d626f86531b4615cc1ee885f0d320ebc6168799000e06dc2c981750ec90f9e6d184fb075d02d6117887f07f602d2061c4930ff5023e04781170782030c04b820707ce1a641ee83af09fe000c27388d923010f9e0b48fc11f7608c41fc801107ce137c0ae8fbf08b32b5c1cfc2c50a5d023e04783c101870864181818b01d901a626f8011003a08640ae841f15ae28ac162825303d62704061881307e601a4421408f822e023c71f85730ca6116427241d7985a252a047c117012e194c1e0816903ae273c5da850f0afe15cc529838b0eea1a641ee83af0f1e0e7c29b8003000e139c3638329011e0fcc41b887b08d212222bfcdf10022137c00e815d083e2b5c51582c504a62c544a0450f840e0a34287857314a60e2c2c941d7822e025c103865302d2183c14684490a1e15cc3ba879903ad143e13883c11be23ef422d847904fa11f400890a5150210dc53f44c18ae61a6422ccc2d0f32252a224c01107cd023e031808f0c99025e08b809688571abc7e943e789be0b7c58343d5802a29f21d6c87700cd025e1d6857f0c4618643098097000601cc0378fbb1f7a38fc11891af1036424441087cb02d207a41628b4b15ae37c40aa815d08b2368a04bc6130c32081c3298169012e1fd411883d510521124223828d1f7a38fc23485a5235e20841f180bf02d6137c05081b704b226d21eacfbd089a08c43ae8df0812f184c3fa8653085618641e08097088e0f9c50240979f7a17ac350823112b2009c2468a97012e130413c850f07d60fcc1ea82e70416206c4448bc092b3081c14685a50462081c1f082590d2a28ea3fac6131f751d7613387f48c473e8c2bfc573188a0eb42b984e309f615fc2b984e509c614dc2738653124617e41038fa71f52185c6128fab1f4a3e444668d9f0853000c61685c9085212022bfc57309ca138c3298923000e28543cc83ef02d2217c33383ed0afe18442c98765226e05d64b882bb02e915fe10383ef0cce238c31143ed8ae631121d6c3ad139d0f860108aba875b0f842bf83ad1f46277c2508667040e16947ca828d1c7e37c4138845b08fa29fc1f680a10ada368a1f6c007086e0fb41e483f312b2368a1d6c3c10ca60eb42bf4217875e1a642b98653042d15fe1f0857f1f46273c2508e3f13be09f47dd91e71036424411889e91be115fe1f883dd142a081c2bf8fa51056434a317c8e31f550f861f084639f46043c7de43e18782194c23183ad976a15cc34c83af0c5e043c10bc21702de0f842d08763075a1d72317ca1510560ebc27383dd000e000c34c83ef02d237b47c8845b22de0b1442f897109be18ba231c463021e0fc47de446388c63e8c1f783dd075e28540038ded02d2217c1188aa5102640c410782e712e12a9611889e888c72a947fb89cf08c60eba552c10f07e24052549c23107fa2c4c8e9809494bf11c48294a2194e60ccc118874f058522ee45d8ea30c423b12095c2e7025527764b58891206242443ed49afa35211ec55c41778d6205da4d4c5170e1d22ee30d86191d39200623489d7231116ae7538e870b56200408f8eab1d5e22ec74c861b12863ac245dc3d115d116ae2d58ea8906320c48f345ab823e188474c8ea71d56047c4008e870c3216ac45d48319062206a2d5c6191d5e3ac4118869508a220242d58dd30876382a45dcd6d1d5e3ac420188bb205d254622890be86f711c41bd48db8d2626a2443c27d13f90b4e1698a2089b7069c26d870e9003047c4438eab0c223ad430788011d62236c2fb8859220e3ab24a3c6b31233259c88348db8d663ab22f0c6ab0aad0dee1bd84e70bc11c963928eb4914f0fec17e48879d56047c30788011d622cbc75348018c263aa2194c72d191a0ca415f478585fe1e1217bc2f701ad1fe61fd91d48f3b00941408bbc8f2311dc2c44781804a315a35dc237102e228435d86d68e431574616467d85be13ec37145d589fe175208fc739023d17561738156823f047c74c455788e217dc82988591a3d1356357878089670fe417ec3d710f6215c2738ac7110e138a16cc4b309c106f617385d4823f0b6426a88a7037a0bf47448ec11d7a08c42af9091023d0bf60de82d9114e135475582fd0aae19f42a986b501da2004199877d0e9919f676a8ed709da0a643b782c50cfa3b222abceab1d2e3a44749879115263a2a17eca950379) (q (ReplayFast.packedGroup 6 0x17cc0c0c169016e1374730861f1cc504763558e54819302740e78069040e11246b18d610be6096439e8d670e422ff45ff84cd0e0a06046228517062a35ac2a584e10e1e12946af84e71ad21ca4355871d14ce4594537850520a502de0d3870f0cfa0dbc16f81d8813b111c0e78069023a027410681690696032405b8f9681930ff406440b788e602da1a5c22f090a11cc1e180b71f32137421a8f9d1f361aac49d40b7845e26f443f409d80d2073c223811d041a05a4103885f069609641e8841d045e3e4c7d883fb013a129c4f880b723cd0d2e1e1834f086a0d2a1f1c3fb12c50d2e7c9834b1f690d3e1178fb31f2611e48d790af10fd08361068da11b4a15fc6ce420d9b4211cc1064045808a2912106c3c302d2083421a8da909ba24ec3558daa841b369c0b484db1b5213742f08daa823b111c0e78069040e083412c811d069e0f8c117816910be00ac6228517216e152c2b4854905ce055410788210f9641e401f83f3138e0faa1f1c20d023a0d3c0b4885f045e10747c88fa5080627c40bc907e869f3e84117816910be42dc173820f1042458c0b5c51709c2139c7c9834f1f61047608e85c91b3d04766d0820d02d2081c21083e31b861dac42f84dd0e0a00ac28b90b71b9a1384387814d22ae372c08e871d136e05ac4f943e38f860f8a210cdb51b6608c41f1420d82d217bc11785f507c6188c2f9860f078610d43908705062a1a74260822f09ba193c10682790d1611a47c88fa908423eaa311c5f31f4d0f8e13e847707c646ba30fc6ab13b117d62f98fa087c720841f19079017e05e432b45ef8be6367a2e4c61907e116ee4cd84510b4b13fc5a74485a35e121441084ff20f213942a586568b2700444634447839e05a442f8449088e15b22bfc23108e60fe432d89210eb115b600883d10786081c2f8821902fe268c27f85c905ce2522064c0c9012d1126224856d039d158601085608af3426487686568adb00840b48561988a145c0ae850f0ad21a0a287c5170be1112603481cf08923e840b4885f02fe268c1738229041e13063dc82c71f2111260e7844782d2217c21bc721003a057420f894b0be1104e11889e083af1e3432785ef0ebe166c3bd41cf822e38fc20981d700d2045c7d7847302d210dc30884470f1a3e541818299158a27e416284ff0a3a23fc0e7817f1b45111e1e88293040e0a347de827d01da0c0c14c88fd058a2b446d1801103164292209c1d700d2045c7d78413086f3eec04b88590eb20fe47ca40978462025a209c1d700d2045c7d7847302d23f047ca8451174622dc3558da31f7e0824224404584fa11cc8209031115a22c4022909883af045c71f8069022e075c20980691f5e3e8c1df82071f7608c40158015140a10dc7df876f1f82278435583f313b217246d1443780563eec1188a891f2a0b9c228820f104241e44cb842d0c3211dc7de44139f463ebc1f3c613005608247ca8da315622792104c00f02ba007420f8a231455075e034816903ae045c7ec8dfd1fc2393c22a820907ce36ba0ebc54f022e37c408b8e3f00d205a408b81d708250b363558cb883af114c0b482cd0c2600ac4c9881703ad10863558ba28827116c1048db707cf01dc05043c780560f1a1d9c7b713a90b360b480770142368c7dd8a870dd61ea20ebc077014225846d141bf88b62cd2047c4df037d01a61f38a1507ce023c0eb80691dde15cc27284e30bea3bda034c3e70ae6023c034863483af023c1f38069042e3bc41f3808f1bb23bbc32985730f32139427f845b1356075c6bd42178ca60f0416683b3042d00de03a803687cf023c034844702863a3a1dcc9f51b4504964c78da2811f049450a808f00d2050c756412582860492104c26704122582092c125011e3a9a092c143024905d669a816c824b049404780690ca6374c756857307ba139427183e70006001c27f84e71ada1e645768eaf230221341f9845b079e45bc42582c50fa62d2c04386c711bd04960a1808f00d23aa41f68eac80d3050c03484131d0d01a62098069024a01bc753816502ea35b2092c06f0782463c75440e99d52043c75840d58d5e066a034c41300d2050c743406980d203a42bc88ed00e60f04092834501aa44e20deca3f037a456a074c41301d2374a0cdc4ed134903a60748069082601cc1e0898f1ada05d475340e980d2104c3298ea9105a1084414844d1d623abc118875c80d3050c03484131ba501a60a180e908263a9c0348eaf15da134444940698826382c07483c1040e01a41468eb108f209f4133845b116e09c45408a7f1ada10dc10c40699826213422d86dd00d235b20a1c075028503a620983b901d2066c03a8ea68337050c75340e98826066c03a80031c163aa46e98d6d021e08bc0748eb109be46bc13e882115a21f2c162861f0071066e20984c1028715e41e0812522b60d140068143033513067058dd30ada35b21dcc413006e01d4753807500063aa40ae83b909be112456b8eb30e4a0b144134413899a111a176c41305d9124e119879e89133bc40878ef889030fec07a44218c261082223c08f0a61025e40b88210fb5023e08b808f012e28547ca4097822e023c04b8a1500de05d4214c1651b45042608481f884271abc722408f811e01cc04b83c107de045c4c78f951b4605d6329822f07f603d4061c817104226e2047c08f0186) (ReplayFast.packedGroup 6 0x65c02280831f2e0f0c0b688711be505b67d883d100f2114c26f8721036e05b417786dd1b490bbe008815d219a27ec56b416d8452268c3e1406183a60bbc184823100c201f46708f9515da0fe404b885922c62ddc1eb88350a4a11bc235844f110605b443c89e109e50c2603080831f750bbe03080691f5d074e0e982ef06121054022851709c2139c1f88619188a3e64217863d1be910be2a589a6882b01141e1841510e237b220ac0831f4a08c40cb806909ba3eac1e1820700f2137c05b8fa90d5610544ec8d9e882b3e941cfc01102ba0e7c2c9430985de074c0308fbd1f46011424a83f300c2020c7dd8231077e21c46f8847d08aa2cd47ca42ef86120bbc0e98083008a10540138231016e1c8431e84371bee063428b87051bf210bc4eb89e0886f08c439080b7004e063428b8c450e0a13842a5842f09ce0fac4d383f31f3a27847cd44158462199c1e18871082a37b2184c2ef03a601847d1804500c208c431e88091be10bbe0e98061010601147dd8fa50a2e3114270854b09ce3e947cb863d12da41720e9c43700c201a402281d30b56065c7d741d382d2074c15bcfaf09ba3eda0e9cfaf1f42145c27084e7188a157401384fb0e0a3e4c7da8915085e23341f5840f1b4106f641088a10845023e6f989f51b4901860478061037a01a415b41bd80d2011404181170b5606f46d2802307a201c451f915b068a28640e282c505ce0bec3f1915112d215c41b182290022013c6f9916102020c2454f888503a61262030c06900c20ade08b85ab147e1d6c8ad4061888e020c7cb808f010601a4229806105de3692030c0450046020c103809d002205747e2841f14560ec4080828300be018415b83f309560f2c3df8fc8888f023c03484371f26025c42c8b7709a22bb221bc08300d23ec220acfa510123e9a1cfc3f308b10d2e2aa85aa811f0d2c0474199831a3e42047c1990106011403482071f223e5c7ce8231011e0bbc6ce408f9f2e18f41df84df0022057428d9161011e2b5c1f9839f1f3506660cc834b80d2202c17e4199882a06640418045086e0d2c0388a3f068a0b1416f8631088e02846ab8d550f36354a223cdff1c061e6c700443781060114229834b00e228fc16282df086e02843e1894f1b5110de7d58fa50d6620fa0ccc199082b01a4177c1bd05f906660228069022e16ac03882ee8107020c0228199078615dc6208127a2c2049c41e4199882a066404181bd1b39066620a8083033206f46d14199833206f404141998106066451f82df152236a21f3c4ed22dd06660418069147e0b1416f81991b790f8e27f82e70df10f264b590532082135c1ed4309a2b628fc18e82fb0611020e04183e700d201141a78d9d09ba02dc7ce861f1f35020e21b83e7010601141a78b2f07c60f246d3443787ce020c034841506cd0f8e3908c250716183c327870514560c54141869f090e1a2a1b3cda101870f8c11780c2813b43e485f836710ca0fcc27f903101390f9e20a808306963e541a580691f5e368c1e4c4510db9020e21b80ad086e10541e4834b1f2a01141a580271b46184c1f389e508fa020a21bc41500d210dc05b8d9f1f52187c26e8faa886f0d2c7d144218786263a20ac34f00890f261a580691f5e02b47d0434f804600440ae841f1456094c080805e869701a417ec1170b550bbe7d080a11b4107fe1f991930265075e0ae83bc839f02841e48415033a22f44e0409d938227145214045808a01a404e85ab22b60b9c51f82c5032e1a347dd8069013a16ac51f82c522b60b9c3468fb1068a073c0768fc8839f1acc83d8f96810720645d74045839e01a404e85ab032e011471f8069013a16ac1a28e3915220dbc722404580d202742d5915b05ce28fc1628197068a189439981ff08e6020c022866703ae33847ca8451174616bc4b4906507ea08b4115886510c640c48489059114a08440f5904704f6099488a90db11ce197c35e858f0ee1075e1b784df03ae08347e98a911f390b3628184ca841b2c943598966808b456c1738a3f058a0d1417e80ed068a0dbc1068f9b1f3201147ce420da2b60b9c0de820d0a063f4c6d58fcf0d5e08241d98df8841b132c1778fcc83ff01a404e85ab147e065c1a2834b03fe193c3078fa31f2a1ec47df88b50f1a3f0401582cc83ff02741a5864f00d202742d58345147e0dbc45a878f0f1a193c51f82c5068a08340c0c02b03fe120c0fc8565035a06043b1420d9f563ea41068f90869701a42d5915b05ce28fc162819706960bf617e8fbc86970d141b7915b05ce28fc16282fd1f322a447e642fd88ee09f484c88211036207c83c909114ee35c40f541cf80d202742d5819700d23ebc034809d039e16aa106c6b3104d073e1a28a3f1f260b140e786b306de209c7da41cf81da3eda0ccc4ed0d5e1c1a0c0c5a111922c440cc411d95861a1a064c71d0d710276064809d039e01a40c08169016e083472989d909ba0472106c22f15560b1a0ecc47105f90606064809d039e01a40b480b71cda137430f8e6e8193073c0b4806910be032404e81810ada35720c0c16909ba02dc42f84371ac635ac6b489371abd05ae57690c716ed032604e81cf00d203240c081d9045e00ac28b84e102d231142b4854902aa048c2a582bf05ce083c41087cb22c641e401f83f307d611a4218816a83b3073c034809d0192)))) (q (q (ReplayFast.packedGroup 6 0x1a400e838e84af01a41148a8f04ae0e8c1d5834705860b9c107881b11121f621c7cd591b16238c23c827d09463622186c069005e096420e88e3043a0ab47968f331c423cc423c8080855b0ff41198a5d055a3cdc79a86b105df18a44b542ad855a0bb623c827d0c7d0ab6713877f1c49091e28c86be8243114c5ba40ad88aa016a010c021077e004489c81ce80a7114c02d405185ce05fa013c06b0b3216744c540018002009c28b84e100a612342458051061a0faa029c51709c2000401383bf048e014c28b84e109ca02b4000802705d9014e28b84e509c2165c056800100a60ab2028c5170002009c24680510242122a176c3df2265014e28b8001004e0efc8b0864102c6014c43942ada266073426d4247838a01c41f240ad8a2e0fb415680ad1e8601841238ef2815b091c17689a90a2e138427380ad0002009c34082ef00c23bdc77e8efb0d5609b45468d7b08763762177c2ed1352145c1568001004e1a047a68f4b0d56127a176c517055a091c79f825f80c23bba0b6c6b102d9085e1338eda82ef0e3c567416f849642d20a6c4530e850006123800082430fac2b382ec808b116c82a4001808a043c0008121029a391c30e851502de085c2b38410829b000470b8045000205341d3810f1c861ac44ec8d5d0a2e311439d854b144239020a6c045000204840a6810f02ee074c71941779c52188401682ad0baa14a20a6c1d31c6d00060bb80010253238c77e4001808a097c0bb82ef074e1ac4000857500ea112427181950252028415f80b385ce11fa000c177008a0f442448045021e0bbc12f83a700d21ba410e8207077e09f43bf851700563114000814d051a00344c48a0108820a5457983eb016613244aa43a782ee011412f836580d23bfa177d1c910bd097e0bb81d31db505de2248176842f085c309851502de13842ad842f07d24484206417782ee0bbc4718487094905de0bb81d30242097c02242ef82ee011428b802b07e23114270820109ce00048c482ef07e611041f5425f821e3f2c7e88f4f0a2e0fc440e84e10402139c42f825f0a1e36b210eca2513321e5a0ccc57500ea248a0bbc17707a206647ce417783a60484022810f14123e7c3588f3f043a3e5a090c3ed008b17241b2851711c63114156854b008a3c7470e8f031e423b840908f230d6229cc1dd888c82430d9428b82ad1dc217cc78d84e109ce387413e825f1b02065c2b040458a2e0ab41b288e30be601148088f7320160184118817720250116622854b0a2e0ab42f988e306ca048473780451c5e39c473486b11441048628b84e109ce0ab41b288e3005604840cb85c11f263ee47db86b11002128a090c517055a238c1b2885f02423ddc03084da8243217c85b82e70a2e138427382ad00560d9409083a70bd20fac1f983cd1092458c81880d721323de21d3c3650be6145c156885f216e0b9c09084e109ce01847b8856100c2145c1b28d930e1e23347ba41219ea601842558fe48003000c1f883a70ace000428b84e102421522206c40d0529130601588f2890b151432240459c5e011470e447f9dee222c6bd440f88fe3a0c3568e7e86cb0d94123c24701090bae7f786ad1fe10b8617082ea86cb0d942078061090a065c42f8517015a42dc2708e211c320b9c27388c50ac23562242c5c906ca103c030819710be13042428f088983103c0cb885f06ca018426683d10c6a42dc2a582e70af11216030851707e242dc27090e105ce139c462850f1b0d113e23b89ba881f238c227840f1c4a389c358802b0a2e3114270854b09ce121470c440f889e391c265844f090e0d94212847f15d62764563851700563114270854b09ce165c260856b0862121423483eb042a07e42078d5e8983217c26d447f8d5611fa227c44f0996121a227c44f06ca132c7e98efd09ae22fc7e4444f86ca17242608ef9089e3bfa260c3650996172426082e7058631142e190b689831304355896b0f7a40c411890991f89136e28b802b188a1384899850f07bd135e3568fd6899710942f944c19faa3f34255c6b11119129e2528fd50d563f5a252c6b10d5a3f4a227c47701010d960e9844e85f30bc417c8405009e0d944e84483855e088a23fc6b11d01113e471844f08fe0fc462286191c563d747ac854b0cae2b1c84080b71eb511fe28b89831889113e471844e8823138417a870f09ea1cc420885a8889f120c23f851700560fc462284e10c32152c273844e8907112424f84870905127e28b84e109ce31142a5802b0909121e27d870f0a1219f454482df1419121640090528907120c7c586b11f19120e35686ab1f1d11fe7af86b11eb911662298b30889f2244829905908d20fac1f983cd1c5626347ac44498c260fc2223c01703a110de22989da878b1acc1e2442f821e11fa151c6af0bb508e61518238882b024c3d04405a1f62922186c53f06190f7e2de8404842f133410b41a58c2606921cfc63b09b90c263748b1e85df0f0c006425589760952154c2a90a4d033625f80cc80c3078c03041d38c421ce20b6c6ab1e7505ae3578f38812f018477a408b9bd627d46ce4083a2c6022a030c1d300c205b457080450786020c4388dea810705b4034819709ba011401183c3010601e404b88590f9605ac26f80b70462081c7ce8f9b05de0e7c6ce42ef84622a4c1fe83df09fe127c01f416d80d2) (ReplayFast.packedGroup 6 0x14d40a389cb1dea08a46f88f9508fa06fa01fc1ab051e00fc2d58785004a05f47e18fa31f7a3ebc4df81d8807f0a3c5308011004a3f0c0be8f951f46368c4df8fc107f61eec2c587cd007d0a3e0e9828f03560bf2147c449035600945308011088a045c0be8ea91d6a35b448e828e888b00940be8a610022045c6bc8ec9088a3b6222bcfab14e63e9a224c1ab06e901360268a60888b0fec3f942f180e200944078015035218044bd852914ae0bc40278281090628ba1ffc03b1e2103962df80e48773045c08f430981fa003c02f4285907e0a446f882370771088e33a896a834b0c244d886ad203d052630a879c81bf1214323404d8c3601cc24882850292009406f804d044506360d2818c87d3007c55d438f8bae1e1c4114209871e274a0ecc55914bd05561e1830c823b0fec388409d88a222da040c47107fe17da01dcef9023a00ec04082471df902067778081013a055405b86ab1df5055670b8479032e0f0c022821b1af63bdc10c820900ed02767778069075e1a6476d84e709fe26b44bf8ef681030fbc7798eef07860dec6ec89f503b235ea022c3fb12f900ee77f8eef023a091c77e86b10076385c23c821b1dee25fc0408eda80773bfc08e82471dfa3bbc1e1804507d23b6c01d89f5013a376201dc471084a008c777811d07a235ec1fd887f10a6215c3e38ac714ee279c4fe85ab04f2071403889d301b6039c25f803b0932055428986408883114c47740459dfa3bfc1e18ef300e6263c7778d7b07f63bbc1e188711bb2011406b41d987f60762217c3c310e10276229809c87d306ac1f44415879e0f6c226846908890fc627f8af484031ce401482ff2352080442f814b02460ebc1f4435d86ba0d1a1f4c2ff23520b0c13a82d1082a0d1a182c57500de0f0c40781a9032a051450d428f87f6162a08ec11d1df109264fa8dda831701a40a18e84823b047477a404b86020bfc03980f10482012c0e58440823b04745718eef07e20a6440582df1dfe3bec1f6871282c700440ae801d0e6e092434b8305051e017a08ecef3023a0f040b1830301da004410c80f10315058e08e8163022e10bc01b8e951d0a140c03480111d2e03c41f48e06885f0bfc39b80371d220fe4217444191a60afa21dc6b50d663cf20b1c01d022e3a2400888f280970074492886702c6012c58b8520823b3be47778d7b07f63bd408e8471022e21fc743885310ae4164563864b086242fc2a5855308a610ec77f411d9dea2b8c7798d7b1dea3bbc0a18eff0d6a04747778d7b07f60c04155c7f31df904762088075078211a423c8e17004645840e289d3046a0aac1458381023910ee51f8bcd1bc100fe27f82ff034225dc0e58155007e08a48d48981064e09d4027442f86021fcc74a4423867e21ba208c96710fd1036239893a87e3251c77e43ed8d5e1ad479d43df92ce0f7a1f5c7270a210fa623c827d0ead0f9623c888687bf11e488843bb87fa0aca1d3c2010e71095e1198a2c843b262427a82d1125100f610e803d04ae3c3a177c01d11e50bb603a821884af199c24441298782238c203829900e629b201ec21d007a3c6c0948f191e060fe43f98f210c2e095c52784ff01da0c0c562833321ca1df4791874d099e462212bc6af0d6a3c7c791836f068a0bb2094cf1b1e060fe41dd82570d621aac79180b71e3d00f6094803d0f8a3b7417785f710b21fcc1ec8eeb09fe185c14c83030e2e0b1416f871b05463ba2177c6b51dda050c5774129807a04a42fb885907820e9c77e85030fe60fcc1778f071676164c6c242ef8fe60fcc2fb885907820bbc51985931af90e9e3fd8a950c190d960088538861b01cc82b41298d6a0d9201ecef71db60c3401e8ef502523bbc0dec3f9077504a603483c1025206f438f8e26837b0f04358871f10be267c712403d8ca200f46c18f0507fa06f410d88910f760bbc23488890f720f9479441bd9e0a360c0de80691e561ab479383fd0ca20e9c3e580f5092601bc6ed43a790422394567403d874e00f41ef43e58c2e108a05cc5f710b2458c05c43df9c2e3bbc0a4844d11dd00f61d3803c87770eec527403d9af608cc01e43a7825206f603486511c2e3bfc7778d7b00e6124435883f91dfa03d430b81bc825301a40578eff0d6204a2186c65103323bd210ec21d1de50bb608b8eaa843b0bb4571821c85db3b6c10e8ef71df23bc417680750782263c186438fa23608d2186c0691dde3bfc6bd83f904661ad414842ed80d23bfc70b86b50269087610e8ef2855b115c567421d843a3b6c77a8ef1055a3bdc77c8e171dde0fe43b042ad8aea138c1e18126843b08747794257873e3c8210ecef11dea3b6c1868ef900d20e3c10e8eef04ae268a10ec06904b2107410e8e2705da362a10ec06911c608741568d891ab21ac423c821b1af90c361868069078201cc1d38f37131e3cb478483f9001a361c1198247095e2b9c79a43a7874e3c1c1e0807307be0fec4c78d8487bf01a479982471e621ac42c583bba18e46221d3c3c100e6263c03483bb048e087478683f904b210746c5823308ce1a541d343bb878201cc4c7830d00e601a412c841d048e08741dd83fd0db10eee34a83bb0efe00cc5c082790d4e12f406f43bb8d2a3624785823308ce0e9e52e866f0bcd0e3e7998e2108f209f425188e31e610c36011830d071e00746c3438f861a)) (q (ReplayFast.packedGroup 6 0xb40e98ee9031607cc08b880b1d0907ce1668eea83173b8408b818a83a702fc0e981f302d611cc1068ba31e1507ce08c803b0c9e1e342398069062e414c1a2834a83a702fc0ddc0691de504663578efa817f05b405f8ef507da225c44f8efb1dde3bfc3b481190b29068623985891dfd063e0b68ef4817f05b40c78ef51dfa02fc2fb90a322c6216401d86510a0644442348eef1df606668d3854b14ea134a0c7c0bf02da063c2fb907903323c145358f1883330834779418f9e523c845648f3c82db0004778802d02da063c0348eda831f238c0b6803b07863bbc77e8ef308e6323c3558efb086a12cc77b416d91c605b20bec7b908cd05b6016803b000205f401e86250c1e00ec0be83c31dde05b477980450ca235ec30281bb09c6059427389a51bb105f6206838f017d05b677f86b11df9058e3288198817f05b479e86ad1e7100b614781d3000e07d2014c6ad1cc1001e01488e3051e00a40168007032e0e9c0008e3b031e13fc72180bf175a38f2003c029005a001c17f82c304ea43c44d79091112204c42074007851e00a4016885f000e38e471e816312fe11220b1c0011c7502fe72386b11c9100b6147802911c600a40b1802d032e0e9c0c784ff017e05f47e782f71fa1063e17f82c309ca063c0d040bf82c62bdc42b8a7710a6424442c904108f200a40168197074e25fc4b580bf135e09e433b817d10aa12cc3a08fca82fb05f47db40bf9f3a035c7cf402d8052058c42f802d0b5602fc4bf82ff235206847e282c509fe2c4c0bf8da6817f000423c897f2352068416284ff15ee214c42b90910fba07a44d7822904f202fc0bc906913460db20becfb31f721ac40c84163851e00a40b1820102fa00a40008fa7000211dc0f989af04f2128c7d641f3903207cc7d64201840200a40be816300023e9c00086cf0d5602dc7d44201805207860008f9082fb00a400082011f41058e000862e800f0f741d7800705fe25c2016c201005300b471f8163005a00a41128faf0e7218543778fba82c7122c016c48502fa00b4112816303c2121c18085530d6a0bfc28f8a891cfd078614783c50d66246473e4163805a00a471e402d860200b401483df044a045c2d5847303c2058c593848907910f7e180816300523eda016c28f0059058e1ef820d051e0f7c28186b3005208940c887f3149e0fec805816307fd0f7e14783de82fb00a4213402d87be00b41808faa805b00b40be83f087bf00a435987390c423e847d389ef0f2216ac5938fac80530a3c1ef8e3f09220f7c1128fbd0e7246a430a82c51f7622cc429909103d600a423e449187be122e0e98fa2890f0c0474143df851e121411283df06020f0408b8e471c161fcc03a8a6507f635721efc301090a08941e083df022e3f3c758807505fe29945448da713ee3f321efc225090a121c1e08479022e26fc1ef80750322140c268887b14ca0fec6d543df87be3ad2244c6b512fe4092243c301090a08940a182ff0e72185408b8eb51d5e0fe454487e71d65121618081d31f5646ac0e9822505fe1ce430a82bf058a3ea43cd8fa487e3074c7d542259f2a121411283f1090e3934244828f1ca1122643a81171cae2c9c70643f1860208942428489022a122c1f88ad51f250fc61f88fe489170fc47f14489964e0dd2242cf95090a38e2243c3011ca91216180828f044a121408a8f9907be3e72242c14306e9045635a811488ff1abc3598fee88db1ad43578fd487ff06446dd4225844a074c71d4225851e3e447ca847f044a3e4c7cf87911f31089623f8225005a0efc7ce8f9f1f3226fc3dd846d103208a48d083fe88ff11fc0e984271f45120e3578da888ff050c0e9857c88cf214451844499c82250c721444595b20f32215d05f0d820be2202c45b12190ffe4f48dea87e311cc1e443ad8e4e1b7c4bc84f6871f1c3c56681a685230ff411b8290867711cc4f3402980520f52043c26708b6021a121c237080617dc3dd889122c620644448242862b167c23042458c2a091217cc92b058d0a161f884e2833b1c8418a8103033909161e18bb484830fbc01f421f931e35b20a4c8470f51032e2268b28807f074c01f404b9142423201fc28f01960ffc01f8fbd1f46012c7d78471043e37c47ca845110d622dc7dd8da3209e052210fc02502fa3f0401f845511aa412c43186ab21220a047df404b819600fc1ff8fa3004a05f47e08fbd0782194c0a48fbb1f2a0fe414286ab1f7e01cc01f865301963e8c140804b102e12046d141cd8d661abc80140cb804a05f40e6838f007e3eac359889121221ce406586151f49032e87d8a4723520cec16280cb0dae367a0e6c28f05f10546359842a81970bfc012817d04820914027821f064e2af40a881cd01960eb21b6cfb11626368217cc03f05f2109a140c28106d90be6012817d071e00fc329814905f23f248d58fd30d5e17dc8b187e11f390be63598653004a05f487d889121220a0420282f904ea20e2140c281135d0526012817d0c2a052417c8528884f2c9c17e438f9de200ec147c61b0e7105ae359816a83eb00ec77841d98fd207d487c41bf88e223520a3d1dd0a3e458c1e4842709a504563598ff0807f00940d5828f007e18f408a85ab02fa3f0c7d78df1137e1d0c2298f94822b00fc310863d051e06ac2e78073091a28dc00885d7071e0fcc3c38149022a) (q (ReplayFast.packedGroup 6 0x50c5854099813201dc042860b00ce05dc068814082ef120c6d1414180ee02143058141042638fa0a0c077010a019c305814302821abc213414187fe01dc04281a507f20f44033834b0ec23ef204cc3ff003201dc04282db057e0b9c0db81a480cf05dc042860b00ee0064033809905b6137c1c581410002367c7d488070d562b2c7d54141803201dc042860902ee05f403382db057e0b9c00081e3036e2614355839f20010266033817700320b6c26f819715ae02640ae80011b3d026603b808502fa019c16d82bf05ce006426f819715ae06dc0a0899b0891019e042860b00320b6416d84df16020d041d982f51b46201c46b8a8b049a12c409685a3013213f429f806685eb01dc04282db16020d0426f860b00321abc6d4880705ea05421d9c01900ee0214304817d05b60afc1738a3f03c606dc7dd86af022e25ca16cc17d010a01dc00c82db057e0b9c0d281b7010a006416d84df00ee28fc56b860b02ba368c35781171aed06de567899110410696304860b1f761abc7e3417d82ee0214305807707fe00047ee86ab073e3f7a0bbc08500ee081c0bb8721087e06dc1d982d905b6137c0cb838b057e0b9c0be82db07a2182430585fd0bf617e400c839f030a27d440383b1151e235c54581a509620a2409684e70132019c354841909761a2c43e84730e4506160c28daa85b305dc04280770c122a8435582d8876700640bb843f036e137c0cb82db15ae0afc0a0899a85b30e7c7e441b7810a182c03b81b70d563ed20dbc2d9036e10fc0bb808505b6137c1c582bf05ce05f416d80191f6e0fb46d042d982ee0214304860b0bf20b6403b41b7887e05dc042860b00ee112422586ab036e0b6c26f8197076636f2225c43f00ee02140bb844905b6137c0cb82bf05ce05f41cf83b31b7d1126304860b0bf20b660f189350d560b64580443f810a182c7cd80770d5605dc1cf8f9c82ef05dc042860b03c60b6c51f8931084f045c759417787fe021430485fd00ee1abc355842714a2406416d84df08a21bbc15f8a3f1cea0b9c0bb8dc113ea0eca213c0770d5e3eba1ffc0850c1601dc5918f950d5e29447f741b787f205f435186fb16750276238809c80ef01dc0db8269942a1a6413483dc81e703cc5bb4269810a0b6c3f5810c82fb05f456741b7836e25ac818826886db022c71c426985b60afc1738b0106820064107822903fa09a451541b780ee00042fb916320f206dc7d08c471f2106de03b80850bee458c390819709be06dc3f884e70c120fc482382db057e0b9c04286091f2e222c1b68d9c87e33ec46f789091f250b6680787050a3205c42d482d903710f1e27d862a874f390422880b8826b3e4c2388f9880ef01dc16d82bf05ce02142fc83a7026a043c2508e3f12d640c484c8fbc826b021403b83a7026a0d2e16d82bf05ce02143048b01068228fc26f8fbb1f460d2c4108acf1b4605941b6c2db147e137c1d9434b9f2a18247dd83f9003221648b1899107ae24246d184691be201bc40383b1089504d616d82bf05ce18244b590311f763e8c7de8acf026a368c0688e3e80ef00641d382db03a2021430482bf05ce17f41a5896b20623eec56780771b450d2e2fb907922c63e547dd8faf1f460d2c484836d13ea37c21d3c3a707e20f1a0cdcfb5033637ba1f8c2db010a182451f801903a217dc1f8811700ee35b21f8c99104010a7e1df829e874f0b6c51f83a70af90fb617a8806874f02143048b0106820b6c51f83c7057e006416d82e70f7a08a40fe85f703a20e9c08b8dd305e60e921d3d163074d066628190bb03310f7e50981fc87930b6c15f82e7040e1eec3dc8f93021e282410843c785b628fc1ba43b380322c1a1d7c07501e90c2618488b2874f242406a8fc6850f0a1c0e580da871f0e3c7d0434b86963eba1c7ce3b1f4e1b3c7c8436d9f2a29ac71f434b9f2a1fb46d143179f721ab47da4309a15e46ba17bc2e1043102ce0598afb02fd0b8657d8364859b08c435a89dc849f023c720422588da3f0c3568fbe843b27646ae4201822e3aba05fc2db067e02fa0e9c74f057906961d4821c834301a42d540bf817e10fa0c7c8410349060600d830882d70f04186412982520e7a013c00f004d046600a87f6818300fc77140bf849e0b82003c1e3000d00fe01f802c8167000c060407780020f1a02ac6b50e2500d6276905e8043385c0c78021005a3b6a010c0bf1de201dc02a802100d20dbc544834505ce16ac77c8ef3213243b401a4077804201545448eff05ce1ad44468ef880ab043c01081f300aa043c7794055821e0bf43a2818d08763bbc0908dd8804302fc778805500d23bcc010807702320b3477783b31bb101de02a802100d206343a2816b0341008608c81d300aa2c0c03480b3014201dc010860c8167015403482fd00aa02cc1a2864f062e1e3c0c041d380aa2c0c03481170e7e16aa0d0c5ab0aaa074c82940b38166456a0b6c345062d015602a80bf0402154c1f6816d133a3c020b6c055040205b42a981a104490b3678481211bbd08963d68eef134e37620d0c425002a0682100c3ed1e762cac78641d388ee3be20d0c117034101567798efb017e074c02a8ef083a70fb4777819b1bb1068646185aa817f05b477a80bf03a610940d081f3822e2ce42d541d3817e0f44016803d1de600ec0c5c60f0a8d02fe0b68ef5017e) (ReplayFast.packedGroup 6 0x183c7dd411d8c32183c7d280470c1e185c2ff826b1e6201848128055201e04746e38011022e0bbc769411d808e3cc4030902500aa403c357811d022e01d4769426b8c1e185c30c861b0c0227dc17e806105c209ac6dc84ed0a0646044fb8117138601d41a042e18c0213b4281918107e627dc02382e106810bf602380211b0a004452a80f105f90d0610c8da4806317e4018430d9ede3d8c7aa8f7b0dde38c20dac26703690bd610c8d8e85d71ab477d42e387e6281a16cc4691a4103e622d80f9010d0a563828294854303f45a64285845e0fec2574277889a084a139d16310b201d42ba84e509c613fc2738414842706a400a8533014a041c109426b9b8e0f146e44269845e0fec513807a80e301c44c7425d80420fe436c89f51bb9093621d89c8822b04547f586b11fd9092e11884ea82a7008c13a82c302a61be40e58346846718441f5421384de0d841ad82c080a3071402840278542009c079857a8417011c17e416d8c9e1e340b64103803607e4081891083fb1dcc2e88c2c83df100c09084d920f905be1d2816f0515015e820805707c62cea0e4c47310b621b461488b081e701b407e801b092e0722051c0f31da501ae03580a283b337c42298fae83a740248039005161a36da0dbc17702f906d622a81d883673e5435a8f9e8123024427241ad8aae3e4a0bdc6ad0ed205ea0d2c55920f905561cf815511c5066e6fd86ad1bed06661c0817c830b01ac00b83c320ad05de1a0817682fb013c1d2816e82ef0bec161411180260944541809e81e7458473c400380060f72069c28509c902ee4238a0280cf0824262823480af41048188aff10fd012e1fc8176808f02ec0258b0105b60afc1bf82e7010a18242fd85f900ce02a41e18019040e034c4fa81410e1a0d1c1d5878304d606cc3c981fd0fe208a4023805709ce29f425b844d08c2420c2ee84b90b021a2c27284ff01e62824105903101c625aa079c2bf05ce0004079817d0f7903ce34d80f303dd034e025800101a63e44033804b01a602a40718110828b395c3568e528223019c025808501a602ec58082db057e0dfc17380190f7a08a40fe835b068e218448281111f25034e025806701520004069817d028900a60148e6482fb3eb43568fa8828b2c0416d82bf06fe0b9c0338019028a0d1c1ad83de828b034c02582db057e00642c280bb16020dfc04285fb0bf20004430890506723e8402784510496412c0fe846904e60e3a069c0bb16020b6c15f837f00ce006413b804b0176021430480670152078c430890501a60c5c0a286ad1f961bbc724414592ba1bbc72240d38bee458c1f8840d074d02ee58082db057e0dfc042860900ce081c05d817d033102ee02580010176034c7c840e39f3e1ab47cd40d38176012c0428b0100ce0b6c15f837f040e0064304858501a60d1c05483c30606458407182eb0d623e7a071c0bb00ce012c0428b0105b60afc1bf8207003218242c280d3068e241417385fb0bf21eec3de87b91f2608a4108893b03fa282423482728177019c025808516020b6c15f837f040e0064304858501a60d1c0548905057e0b9c00083c30606458405d8d9f036e3e9205dc0bb030a103c18b8473114d034e1d5835b11e102fe32880be8153182c1e380d301c602a41b44111881a38e2086c06f08ba06d2084c3c30a26042408240e381ca069c40180d389f6287205fc3c321d102ee2fb916312d6410402280bb1b4902a61e1801909f60b940d3870f078e04cc09f8110812305140ca407788e611dc7ed404b80ce006402581d114a2063a025c077084a012c04880190b9e0f22048c04b1f2a01dc048804b1f22012c00c8a5103a23e6c7ce8d9d04ae3e5c071822905b6045c3de8ea705ce02fc15e404b80ee006402585cf07a202a416d806701a608a456e81fd05820d6c086419982820d1a086c02b11e61402069ce3f01a6118a025c077012202a400c8a5103a20b6c7d18fbf1b463f041fd810d1f7608cc4c8804a821b0fec16d801901c608a456d91dc815301dc086801903a200ac4798a7d022e02a2086c01900ee0f0418680770332024616d83c100320244852816502ba043410241998032074403381991faa36b43fc8fac833300640e882db14a2066c33381991f52367c276862d022e3e9407480e3017e08a40e941998ca2294400c81d10abe25ac2fb90592082428c0d28117035a01d424081991b5506b675a89f71ad906966d48a4d1fa5066e0cd8e3b1f4e2c24446419b803207440cd81a51aba39144fb8e46834b11e410d80d30452038c2088da48337369c7e689f71f9d02461e0821900ea02420bec01907560ea4171826b11e105de1fd8da481533acc06a8dd280ef00640e880670032081c03b80850c120b6c15f82c106fe05041a383ab075209ac0d9878303fa1fc42a1825d09fa015c2cf80a882830b6c15f85fd003201b43fe83bc81cb0064171826b040901de03380850c1217e403b80e51be23ebc7dd8453128a17dc7d1916308b21ea44d040e5833611440728df70b9637ea072c05b01aa3f5203bcf931f2a01dc6f540ad8aa6269a04cc7e300e2008c0e28669035a15ec2de85f101c901de0568f9e80cf019c134809907fe006403b80850c16019c16d82bf05ce06940db817702820f8417a8fa2828301dc042860b00ce006416d82bf05ce0ffc0d281b702ee))))) (q (q (q (ReplayFast.packedGroup 6 0x103c4b590311c8a081c023825700420afc17387bd042239240a28e4504ae0b041998241081e2bac86c8891114a01643b481e50e9219ac33041458136037e06f81451c51037e0148001005a0c3c12e8615047e182406f820f095a0854263841a841f2e1c3b6872c828b0904023802104ba103c10e4029805238a40168add00520bfc71440298262098c173802912d640c4107822904c900a612081451c8a011c010824100021ab40148ae11cf509960238021000225ac4ec90311452268c6b34263840e391412b82be84bb097471480011c76011c0108e390186026c6ae425d909e00b212bc2c500b209361208e48849307ac8b790910d7a224202cc0011c52011c01086ad0ed247840bd88910f762bac4ec885909ce223c3dc90d909c61384366854b09fe14b444a874706660dc416182e700b2392c1ec820f042228a41ed84a9081608ac337827f10b901660bd84e709c2138c2a588950ed21ab457590d90e8e0dc4448888f0d9a14b43d284ff2122478442c8001008e008427881eb03d20994131822d00b238ec1ce83d90b6e0f6a120c12b048103e613380f8848338a4100c04700c200820e9c23d14c50136026802c839b02547a0418f885e00b20bac1171f5d04ae049802c823b045c7ca4115812600fa082c1e30482001a018c15d0022138c01880bc80d3011c03440f5869e35ea062c44d018903ae28382c2819336ac6d28d9f1b52368c4938d9c8147045c7a24097807e3b6a042c1dd20ca3e8a01ec1171d31006e30b8085008e006c01e80971e0a3fac0308fed022a0ba204bc0850036011c7778617010a006c01e8f9d0d6622fa01ec12b0037183c01e8fbb010a025c0308617137e186400d8085007a025c7d182310bf20fe43e84097807a021402386170c0200840518097049a03241244097808e025a064c085008e183c01e8f250042186478885ff019201cc07540c988823c62051c617007a02140238f290c1e3c9430c8f111b0618a404b824d12d500f601e8085008e185c77e80c9007a021400d86170c1e18042fc80a31f9217fc2fc83f900c20dbc54482df05ce1b841bf8a2906be0d1c1d788208147018405183f9046226fc3e840a3a04a403c35a81171592048454c80a2819300f430c86171f5500f604286190c1e00f40648095059a3e92064c0471de100f628186b3010a011c30c860f0c361804527803d00c203247e583c51f610326300860f0a061acc3f983fb149e0d0403a8200807b1fcc1fd86b304ba048401e4095808e3bc40308fac810b021430c86170c1e186c7a08f3f1e9a2c647a340858c363d1200dc61b012a006c7aa8f7f010a3dbc30d860f1ef618647b186171f021aac4a240858c36186404a801b1eaa183c7bf80c9083a186c7bf80c91b2a18647b1860f1ef6185c7c085ff0bf210940428259007a08dc07a40c98c3618647b1860f1ef6185c7c086ab0bfe00441fc88ef01d6462410d844d00de01d42738469088602f40ae80318b3a44f200dc61b0c1e025430b85f9020a00c47ad8f5d1eae11fc281801b019228b476e82290032430a00dc61b0c02185c7ae860f1eae006c7a981171d3601d417a401b8a0624bc1068d8f1c56045c008801b22723a6a018c6170c1e186c0188f8716323e2a018c6170c1e186c27684d51f12140c300918107e60fec6cb80110432047416d8030820b186c30780950c32185c3338f51020a3db47b48f6b1eca1c7415182c5022e28fc45d41058c36025430c8617039a3dac3078f651ea23da4276871d0eee223c57c40958c3202547c880951f360254082812b8c1e3e5a082c6010c36183c30b8619012a0414023812b00423c2c12b8d7d0022006c89c8bd68257025430b8f9d0462180430d860f0c2e186404a810504ae177c1f980950c02186c30780470b263672082c0471fb23f9c7f58fe9020a0fcc1fe85931b5d04160238f0508263f9a04ac60f008e186430b8105012a3fe480d90171e4e0fe40308231136222444b5888906ad04760ae80b315f61b2c3d74095820a18647d480470c32185c307861b0c02025408e83f902561fcc79c412b823a011c03090270a06292c54982e706ca373a08ec0471e5e018481140958c02025481083c5201a1fcc08b83fb1da20bb46e24095808e3f4c1e28095046200f204aca3310a6424428183f9008e025401e82e7142d041608e810509da04ac1188ae50462186430b8fab09da011c30c86170c1e186c300826d105e0fcc17b8d9e825713b402386190c2e008426a8f1704da35fc5388a55179104163078047023a186430b861b0c0205d4082812b04b2107401e85ff0462063c7e080f587f21c748468a5911421ca439583950a7603d419187ae831f08c41fc900903a6474c297412b80220fe4023812b20123c6438e82310c6614bc450815d058a458c222412b9f82011c00880f1004208c41fc908d1142228c42c87b916ee04ac5144105808e186430b860f0c3618047888ffb1fe608c44f0804707e624f400880f102ca0864059810502ba177489f4175808e025c0c781751e223fec11889e107e60bdc49e4175808e0fe4135868509e213bc2fb885922c61f940ba8249004105d61fc83d708d62ddc2d8823113c234cc0ba426b87f217dc8b183cd0bee0fe442c91630eb21f94448896b212222241358d5110e23592135c0470c521c24794411d823a) (ReplayFast.packedGroup 6 0x278402282291346363201acf4308a6037401a8f4d0d66016c8478f4f0aaa2ce474c40359e86114c06e8035141e3b6a01ac0ef1e8e114c06e8079107e133435a8f4f167200d44838e991e921b141a940ef81de3cfc26680f3012e189403c81171d32050c0c689071e9e26fc22d890d134a1ed47a586f709ce1d9c0ed40f3822e3a6400c84c101df03bc1c98eda81df3cfc7a1845300f218940008f4501de3d3c35a8553015a07741cb84e710d23d2c37b843d06de0b7c373833313c503be0008f45120e03bc7a586db16723d3474c86b3068503be276811722de2cfc74c40e59e8a03760668f4a81b723443b48b21118100d654a8f3f1e8a3d2c06d8f43022e00d474c855302da3d3a06dc10f1e820f0479f8f451e9613b408b8e99153a05b410c82991e9e3634162837711a10106113802c801701b43e78041001503662768a66819b13b43578a668197003471440c187f6034a058c073078203ba004c0090b05029e008815d03fe2702013cabf0581005e00b806d03520b6c0a08203077a081419583a5067e28e415e400d801227d2005c00f001a00262fe80270f5617f4013800f02ce00240138047078603dc017836b0016029c1c683890722290c71483c3077e180c1e08601110204ec36886910a4614ec065890f1226240c47a86f302b1029e17d817e801703f40e580b110ce030429e89248013002400580cd01fa029c14380270bfa003c1d2817d03620812053c0cd01fa009c00485fd0016029c06d81cb01b1029e06680dd01fa0f0c07b800f014e0394058817e81cb17f401383c301ee05ba06ec0fd0bfa009c004800b210e03741c680d981ca05f2066c027008e0f0c07b83bf078238a409980cd05260a34065810311fa03cc08d8ac91e9d033606c80270bfa003c0668167874a2d140be40cd8c06180418387950e32033434840d981b203b2099c0270bfa0b540db40d98bfa009c1e180f70f260662066c009077e0f04007851d04aa254c24d40a7877e002c1e0838d019a03642e6823b014e126a08fc00b1559046e24e8f6681e717047b940cb81963d8423b8f66819711e42398f7280ef0a341df83c1052638a47a98a0900ee23f2060c3c300120efc00580dd10ce1714290406b920223dc0f288fa804f0f043008027023e045c06580ed00d60f043008027023e0f0c77a80610181032e03583c10c02009c08f83c3077e059c77a8fa31f5e01847e1855901820c0c14c8275068e2adc1d18ac5038213fc42a8e3e81830f041e18faf1f8615647ca89bf133901ae1e08601004e047c1e180f700d600847148117078603dc1df83c1001e3d547b18f6f08e605740608863212241640658b29079e0fcc27389c108f604ca065c3c301ee0f047b784511ea903061e180f707823dbc1df8f6314d63d52035c3c10c02009c08f8117035e070c1e180f707823d547b780c10196060454f81d307e60afc162806b04c211448b5406b801e046c03540cb878603dc1e08f6f1eaa0ec41d183bf067a226c129835508d203cc06541d3878603dc1e08f6f077e3d8c7aa8181153e0fcc0e982a705060d547be844d08e22ca20e9c0fd0012002c58e41c383820afc0e18321063e06020e1c37f001e07ec027835b00d5070607e800900160d640e088150706013a0e0c327064a06020d7c3c302ce06bc06041b186c601aa0d7c3c301ee06bc71482c301fa02c41e180f705820b1418e82d706de013c7bf80ed02ba3e040c081c10452094c1f9852f1ef506be1e180f71eaa0f047b783bf1ec60b04161831d0012003c23982d706de3dfc07682fb02ba3e0402786ab020e086c02f82531ef5059e1e08601004e0ee2058c00900160e1c1c480da804f02c401383c301ee0f047a14027878603dc0588f3f078603dc05883bf1e82009c1e180f7016238a40eb8167041a3d344058f4f0aa60b7c01a8f4a82cf0f0c07b80b11e89040e1e18f448163009c01083c3077e0f0410080b1020638f471d8e3f1c7239241e282991c8d040e15f83c3077e059c0818f911f2a3e7c56a82991f39040e15f8167077e06bc0818fac835f0afc0b383c308e60a644df8ba28307089454a89be82cf0b9c1e183bf0bfa0f043008faf1f423ee435a82cd12d63ec41818fb70a0612d2081c3c3077e3e8c07dc5530d6a26747c840b18162002c1e081a90f9e084c05e84c5062902c616280270042002c13b80858402098408180fb07860efc05884731f5a07ac20480848163098410080b1020503ee10083c31c7e03ec724410387860f047d780fb1f7102c613080b10859009e013800b054103ce7aa8f6307f23dea013c3c301ee002c1e08423035e0ec450c828905160d14013914d08460f0c07b83b105120a2c0798a19001606c40c1810302ce06041548ade835f108c1e180f7001e070c144804f067206bc344806a8387041c15387ce828b3d047a68ad51e9d03de2fe86010c4e00fa075ca9b03a5037e18782ff01d646a202cc3d511520ef42a184fd0bb217942b18137069101260e1802c8053238c024842504820514722802901be083c71480470786392402c81f7121a16ac2c185b880b3114471c40499c72012412681451c8a00a406f820f1c52011c6e885b90809012671e80591c86037c014820f1c52011c1208145081e0f0c02480f71c71016601480df041e0164714420f873200b202cc241028a)) (q (ReplayFast.packedGroup 6 0x4ee6d686b11b5504e64e08da6826f37ec3588df88267000422b8fac8247000405b8f40823f3e641dd8d9c8237009481540bd8786086427d81a7030e02f208cc0011f4237bc05d8da082273f2c3588fc88153182c1e180a909f60b944af843517f615440ea832d087104460008f431f420d9c779410d84ce37ba041c23107f20a743ec885301062282085c00d005102063698c6d01010426448909104ce116c4d281eb0d921ed2083c1b9070a27b4272410388a6033207fc26702cd0386376863281bb002c6f240db801a37a206cca0f1e95019e11a8067041213242d340c98a1a042204cc00b0131031e100881c801f003c08640c5808e0682055c0471e850296357814681230674210408584a2182430786470d3e044203bd04111322c3a036c31903d5016602380610075010e01581c70295005e3e181e88017005c081804300b200040cb806d1e8604c418b8ef31f263e8406e80c3023222a43dd8da1058a2064475800a80db0c1402cc0430206005c0d4806d00b23d0c52b897b1de63e4c7d7806102b23ee416282d105be013c7da815f11a213b4062405980ee01640a18225002e0f540d4806d002a0b1404280ab018e44240528261089a1eec2fb881922c607ac3d683cf1ddd021616281430122089400b83d500da00840428a8501921eec40c80d91f3e05ec273813e81b307ac1308533026e11344a6811881930f043dd8819043201ec6d4408585ae0b4416281430122089404281a9002a0ccc19f804f02be113406489d90f7636a440c81070245032606480d9112a3e7a064c8951f8502460d4806d002a02445428193032a0cfc2b7807700b20b4415d804f02be0edc4968161029d01de1ea82df00ed02ae542833f00da06a40ca8193002a0b44027815f145e03fc2f188f901c10246048807707a90246048811905be139c0818f4b058a050c0644091826e0f52042c103035201b42a588dd179a0654042809107aa01dc16282df015604fc7a584e7019305ec7a740ab838e1f3c19c833f05a2013c15c82b5020e0b7c11282bb07aa031c00b80210a6613140d48015015624b42608161023220dc2a0864d12ea1c540644091810a1f3c29984c50a9601b40d481950086040c7a184610282167c0898118810b152c46e833900da06a40ca8bcd0086005c130826f02be113404281411f723e4c7d782c505be036c7da40858a9601b40d4819507aa02142a5801704c22f3416282df044a02444088020812318f40ad881103e9021609b83bc8087021402183bd035201b415f8a5712f60c84027408580860ef40368015010a0f0c5594085884a010c454815f0b3e28fc0368085140a050408f857b0bba1182042c04300ef0afc09e83bc808706a403682d105ae25ec027815f012205840d4806d023606540e28103010a0b4416f80910216109408d8bcd00da06a40ca88dd05760b5c2f683a31e96005c00a813b0012230c09b81c7140a180430185fd0e5e010c2f2849b00ee04cc34f88450d1504ce2478649158a1cb203bc4251c520e5418687170289010e39785fd0c06180401083a3089a0b140fc89570972130c884826100860abc345864700ee0924336412391d6442208dc4250122042c08d85dd0b32118208dc5990af604e48ad410b8122048c00a811b2161024616b82d100da06a4048897b009e057c2268015023213e41e184e7020602141628425002e1184085910904c221c409941678ed20cda099c02122de3cfa048c11902660b5c00b859f012214ca099c119084a0b7c16b82d1035201b427e897b0bd6013c230815e8123057c1374085884a06a403680910266295c4bd815905a20b7c027815f010a04642cf84fd0bd61182042c091084a04cc0ac82df002a06a452b806d12f60b440278085145e0804112815f089a1bfc089c0850016295c03681a912f60b4402787cf0216058400a88c308360b7c5178201044a005c01082b9056a057c08988dd032a0aec0e381370936281430086030bfa1a2c323848f0e0603264ec80c8810b295c03681a912f60b44027815f089a0b1400b813922b6059c2cc808482cf113403681a9002e11842ee857b010b06540e28137004202145024139857604e4542415f835201b400a815e82b301b40d4897b14ae005415f83bd0642013c0ac815f814a0ac4299415980da06a40a08195147e22a42cb83bd0a8613f4273844d152a26fc5334141923e0afa09fc137023104ce0488f95002e3bbc0308f9f0aa606cc00a81331c7242cc4618f908267024400b8eef00c206cc006812993b23672048c01700f20f0c0008197026202447c88eef01c62764206836c8123005485880910232046e09f84e08123005485881a900da139c27a809100da06a44bd8a57127204c400a854b0ad641740fc844d014a042c094804f06520b441798a8f02be0cc206ec3050206005c06e8f428207005c178802c81bb13ec273819700da000418b8fa11de6030c53382771b4102de08d80a302060f4405b87211e961aac06e80451e8e36343828177127d040e081811b9e9a04a4051410382d2045c7a28f4f0d620f440988f4b01ba01147a38d8d002200740ae841f01fa0b041ae812c81fb00740ae841f00220b4416b86c7009e2df402f83f3020e4624273803081ef1ab435a8f4b0ea63d12079c0451b1903767a086ab0c4a3cfc49383f91e8a) (q (ReplayFast.packedGroup 6 0xf0c7cc8f3f0d2a023c71c847906023e74042811f15d60acc0c88223003e004c11e804914ee0fcc13c85b300ca1fbc3388063065e1bc404682b1066a2ee2042c0471e7e02148d58f9a811f011c79f8f99011e213c7cd408f8786011c79f811b1bd6009404285f720f206fc7c980732155021635583011f3900b604180030786078c042802d060204c40478f991f3a1aac0a782911f3e022c1f781b51f25023e0988f9a810b3cfc03088bf048e0502041cf9700070004038800301063f140428f47008e00ec0488fb1011e0a34720827d013e05946d2409f808e00bc11783fb083a096451a408f800601c40428f47008e00ec1e180c3011d02461e1845108e216ec45b824e810b000c7e2808300e20f0c042802d06020034047804b008a034c089857312a23ec2042c3c3023639040428fb1142a0fa402582b30602044a042c3c3023616ec7204083800601c46f9400380e202141fc8df50106378c1808df9128637bc0488029005a0acc35586b11bee37ec00181d081230fbc0a281bc810b024404f8447007628541fc81bd08ce034c40c857501520c041f48085027502a657081231d31020e02380830075027e048844700762b8404f8f4312863d2204fc44700762b841fc802d001a027c2288945106a21ac424814b1b4e22644d5823701c1027e180802d1b42090c233813d10320a02048c3c30122027c0238f4b023604aa04fc03b037a027c18084a7020a3ed44a18fcc813f2b847a54091813e00ec054818f15c202447a140a987f211442d78945106a21ac35591630d762b84003800d1b320c046e64007800e38a204fc093030a011c1fc8e290b5e02ac048ca151e9e1ab40de40858e161b5a038c085013e15dc2ba854b00e2116c04880a9008e02e454681091de502e635b83170856051a054cf4303e23d3a048c085013e15dc2ba80710d6e116c02680790602129c4778a8d0212024408c83991de5027e03886b708b6013403c809f1d320c0439288ef1d5e02ec0848d6d15463a1a04fc047018a21344868eb6810b01c422d804d010a138c27383cf22c6477475a83011d3203148f08eb6810b138c22d83c309ce0f3c4258ac7010a41940938028810b01c422d84e7079e458c8ee81711f6e2b4c8f08fd680e3116c02683c3010a139c1e788491096458c8208ac7013e3acc0ac80a91f6a24145698fd501ae3f4c05f84e51f9a13fc57b8029018201c46d440a988b6021427383cf10962b1c04f804d1d6605641e19065024e391204fc4fb010b116c04283cb1092410433d408588b60fec1fc80850ece02a47e38da9017219941308267013e3bea054c0850ece0fe41fd83f308b6138c27085bd02aa1994130826712ba057c21280a91b4a3bdc02387ff1e8d02a62cd81610ea219542c080a9017a35ea0b0c3c302c1057e22d876702aa197c349866504ce0984271804d078602440af81618c0a0914307803b008e027c6c6415f809a02443aa85ff0c861b54160415589c6152c02683c31156227483c8ab50122181c0aa83ad0ea216320aac15509c502161fc804d010a22ac44e90790172138c2a58ab5012229040aac15515d502e64559079009a057a042c04d010a41e405c815f9d66138c0acc54b0aea2ad47da40b987f20fec1f9845b009a01e4271854b156a024448d815502b202e42ba80bd1b41056630386e7058a199c3dd881902bd05560aa8eb51d561ac42b98eb682ab31042ba813c810b013440b80850cce05540ac82c502bf2aa412d803a82b31b8c373415589c213fc271854b1d6615d48348fb4810b205c1fc83fb07e6116c03c81551f8e3f346d480851df6099c0f38aa90cc608a416284e10d2619341be82be82ab0fe41fd83f3009a01e427180b90aee05547e580d7080e3f220aac4e300f201341f983fb07f202e42bb845b123602f40ac8dac817335b47578eb1010a062c2d540919f6215d4757404d8122048c02680b907de04aa05cc97f012246a4162809302ce250417c895a809b02440268f4f017225fc7e540b9809a02447a7830108b602e407ac131094d02460268047012203d40dd8efe81eb013422d806104ce25946d6813100223f540848155094d02462dd8029008e013416387d701ea152c0b984e509c6034c48b853707e60fec77f80911af503d616387d7008e0dec2dd8029009a2ad483e886307f60fe445280f91dfe03d477b404d82d21334399804d084a10dc229855910c6229403e905d034a07dc273852b07ea138c27084ff0b7a419c2c0846f0b0e13cc43c88830f4e1e8c32f404d82be116c3998169009a1ac40228aeb0f76225c8ae88ef134a227440c88cb07ee139c27084ff02c2059c13381e703d6198c3da831106a216d411c416780760a3c76d4161824625fc06f8da4809b116c0ad84cd1e9a0adc4bf82ff23523f2416283f901722504253902d0099057e22d873302b6011c0af8efd04ce24340988fd282bf011c22d816900f21ac406b804522ba26943ea83f709ce057c0188d7a82bf269426682670fbe042448b8811045a16440cf82cb09e61f04419415b91c60c0c28c815282b3035c6d540db81b6366a026c04d0075052e0a58f48829f3e5c3bf8f9b06261c741738a79057e13fc162837909c103ce0798f3e82970c047e7414785d63bfa0a2c6b11bf505067cf86b11f3904fe7e886b11f9d04f67dc86b11f6d) (ReplayFast.packedGroup 6 0x1eec206889d0f7200b401388110fbe25f4162822b045a0fd415f82e7042209ec098802f1f723ed4164876921b61982017c0010026007c013802912fa0fcc3ef822913b200bc4e08032805b007c00980290f762064004890b23a607b2013c02d0026007c01489d91b3a004400181630f76206400481eb058a0594018815d004d00b60078001005210347c94029802e238c01d4009802e238c00b800910be007c1338013000200a401d88bf13b200b47d88da11bde3e4c07e85f112fa1c341f980c88077005c009820101e900b601680170026080407a801f04ce004c00089d90fbe25f411483f3005e27046a7402f80061944037883b052a248a016c01f04ce004c00b82011bd605041ea89d9003a3672014c00f0026000400b820101ea1032004c01f04ce003c0098001002e080400180290012058c47181311bde129c2064029801e004c000801f002e0804001816311c604c425389d9081a3682007c0170051000600b88e3003e00047c8800f039a004c7d586b115d617dc4ec8ac722c6367c0988fa9021237b462381651f41007e00b8021008e004e00780130016007c74c4017800210bc00b8047005a376477880711ddd00b600b803b13b210bc0988061078600b46f58f9b1f3e367413388cf131e01cc7c9402d802e00b401d89d9085e0f0c017871f006500ee098801700c2056c253402f8262005c0168061085e01c46f7819b189d00b60988001085e37b47c8845b002e011c415809500c209c47d4876901fe117c16284e703fa0afc270837d0d85005e2178013801e00040168f40801f0a3c001c00300260b0c15f800f0c2a005a00fc1231e7d003e007802f00b2007c7a18065009100be00f80130586003c00183c3020e19540178045046611942e384ff00760204041804d175a01040714045805e007c32a8013057e003c02282dd00760214031808300823672042c02f003e0232022c01f001e013402284a70aad00be00f865500260b0c083800f00060f0c017823308ca171c27f8081009a01145d48bad10ae1f7456380e3001e0114026837b0336003400580290b56195c0bc844e808b3ee40228fb48103003c00f8f431e9e3d2c3568bad1e9100be00f802f1e860194007402f8002004c13a84f7003e003c023803b010a00bc014828d052609f423c8af10102022c2dd813c8117003c23c8013057e0b144088659044502060078141035900be0428047001e00bc1e1800d0102022c0a08135019e3e4a040c00f010204f41bd81368103003c01d8013057e0b144088081021902160078fb31f3204fc546840d0109007e0098a89003d018e023800300260b0c119800f0076030c0a089d8803f003c00f8047007601a41e1804d00c6091c2538fd713b236b438f800f12d622b43dd87b90052031c0c890990dfa1de2031c247008a003c034804d008e00ec1e184a71fa627644b58da9115a0f9438f8028809b3f447e6804580260afc16282c3066605ec6368894803f011400982c3000601340318165003d018e7a786ad0d623d2c1198f4c809b00b40074045801e28540164013848e004a019c0711a9d004e0198063001e00ec030804500260b9c001809112de27643de8229009a01e4047897d02ca0fcc4b588ad112e232c6d68dab0136369a047c3c301162822026c03300c6003c01d809113b20b9c4b7804500260f0c0268d9d0e3e2822026c0630066003c17380910f7a08a44b588ad112e232c01d89d90bee0184022800304e625f404783f3009a04e46fd8df90137055c3bf83d30e02236c33840918066018c007803b00c201140a080c3027605940388136811f003c0388dd280c701140078013005a0594007802d142a3d3c00f86b101ee3d32022c01300c60114046cf430093003c7a48f3f013a3632022c063001e00cc01d80130006018432a808300820124094404180c2003c00183c3008a0104061858d0275011600780450102369a020c061001e030c020408382223e4a031c00f006600ec00982e70136020c03080631f263ecc18b807112de37bc00685c080c7003c019803b0106018404d806301c6155c7cc4063801e00cc01d808300c2026c173806300e216ec042c10b1be9018e031837b005200340cd87888107003c0098f4300cb3cfc01685bb0195018e50f81c880930f0c071858d028101061da8dac80670e4c001402d9e7e01c46f1401f81e6003a00bc041059e0882007c00f002725fc001400f80023e9c0e68f410e66011c77882471f561ac4448909113b2367c00782e702ae223427f8e3b09ca00342a5882b117204ca007c24700023d040238ef1039a1ccc7d586b11f4e2bac86c889121221dfc16182bf06660b1409987490a96138c27381e103d619745334003800600044128fa71f4a3e440098029003e0a340e68f41093a1ccc0238017006600848f3829b1062434c45f8fab103e11dc1628261105629dc7d082c1001e19cc28586a10e6a0c6c582401f8256004e00180011f2220941e180131bda003400b87811e81005e0008fa51b3e100c023812f055a3bc445182e710320afc16280168027000c0008f911f4a209403c845b00263d040238ef1105608c44ff40138002000c7c8845b1f4a0c047d5801307de3eb4358883f02923bc406f8d9e8027000400183011f563e447d08a8d0d5646ac7d44003805a00ec02380830006)))) (q (q (ReplayFast.packedGroup 6 0xc2c60e88e90071000e00081e3007e001c0308031005e00d408b85ab00160b7c544836f05a622fc52b82fb009e000c7c98f970aa600dc00e815d0022105c129805f025a04042e9912b031201aa001c00115120b9c16f81e3007e001c00189d90f7a368411480a6806b3ee40018f9e806300040c1402f8002078c01f802f006a002c01b402f8002078c01f802e8017000408b81e3007e001c030800b1d4e16ac75b86b5006100de00081e3007e001c030803b1b5a353c6ce8053134a00dc6d0402b80563e4a01dc00103c600fc4ec8006806f00040f1803f000e00c427680371b52002c3478df6806f00040f1803f000e00c4005800109d213443dd881903c600fc00389d905be2a246a788bf05320b9c22d826715521ed46d58351163500d60038037006325ac82087bb0f7220643e68891006a045c01d8e0b006235b40088dd3054a116c55482c5011100ee1e08073043e1eec40c81e3109a2eba01ac11712d641043dd87b90f9a0f040b28d6d006221c47054031845e02d48d780e8805f0dd403a83c1000e0864094402d805a3d0a003c0071e7d009608b88c31d31001e00080071bc600bc7a2400780f2001c0188025000200ea003c001000e3d1401a86b5003e3d3c01e82c5147e02dc74c403d8002001c7a286b31e9a03547a58035003e116c0f1821700da45ac34983f307f201747a34035806a3d22003c1e3042e00f4020801f08b617dc57587bb102245743ea889d10320fcc33181e7062208e45a08007092a3d22020c45b01762bac3dd881122ba227440c866303ce0c4411c403580023d140878034807b000403c8031004a00ee01a8f448063000400f845b120e078c7a280e500761ad43598f4f1e9a00c47a1886b0db63d1a01dc0011e8a035422d883f102226943da86f7139900960008f4501de00947a38f4f0d6a20fa012c069004900c60008069007e3d140008069007e009608b81431d31007e0008025003e00fc7a0401f8002007c7d18025007e03ec0e64025808e024c7a0401f803e00040238ef11b3e3e8c10381cd0d6a276200fcfa100020f047d1811705da3aa2004c025007a00ec0048f4300620094006801f008a012406d80411eb901265088f4b014a2a8c7ab40459bce3d44020ca1102063d2a018c001004a003400f8009007600fc7a180411ed6379c76f86b31ea2114c018908e80830004004803f1e9a000400f86b3007e0024012800d007601046eb8001007e3b740908f428083007c01d80091e86009400680af0d661eec6f28aeb0fae2f4c79f8de3113a03e2012c001003e002401d8025007e366c7a18d911b1e0f140528f4f03e63d2a012c01f001200ec0128f431b22363c6cd80a501b1009600f8025022e06ac17f880d1ae9007e0008009003e003c6ca403d8002037c01f401f8002007c06f8f44803f000401f8f448013000401d804700123bd403089bf003d005e00080031f5d002601d803d0d66002402080431f42140c527896b1f62005c00883a114aa014425a40438d66000a020c0471b3e35ec6d08061078a36b2004c04704be36747c98f9100021acc103811700123e7c4578469026a00ac4e9815d01320b4c0088a8905be0a0c33c403d8076011c7ce8efd1f6e000c0308a0a807700ec0688daa807700ec0588001007e03446c6403b80e60f0401d898f1b3d00ee000803b00e60f0409280d10a061acc0238d7b15d617dc08b87d310b235b41ed800b08d2353c11a80e7010d00ee03983c1131e3672019c00103b100c67a185550aa616ac7a7800b167228fc7a582c5120e03741f3402f801600f2001c02b004e000c0058b39005e04846fd402f805a011c001800b004e154c0178aeb0f762b1c40c8ab51bb2092c6f9402f804e154c015836f066623843a5876705be181c52d867f004d00ae0168027000600a6023800b005e00a47778deb00c23e7c2a990928053011c014804709da040c6ec80611bf6154c575918900aa2b1c1f98ded086200ac16c402f808e002c01780311dee37cc7e38061100a154c7e540318016011c01880299df637dc0308453005100c62fb91630016011c10384ed019a192c3f0862d08a60fcc6f68d4f0142057457d8043016500be0238eef117e3e5a016c001005a045479f402d804e000c000800b005e00fc6f18453006a00b47a08b3905be23bc7a78f47015a0f1427386391e9900be228801903a2024c016c00101c900a602d80cd1fa9009e000801f80063e547d7800b1be2114c00f8f45007e0b6c07589871b4605247dd401f80023e547d78003008e3bd40308fc30002011c77a800b1be2114c670807d0736423c533915d0b5a1534254852b110621e408484f280070004001800f0012005c7ca8faf1e8a3ef40238ef515d601845638fc313ce10dc0ef84771be23e8c31e8e3e802f003c08b8008801f000408a40099d32011c2d540038002000c0048097001e0004009c0931e89003e0008097022e024c74c40098002078c01f80a30b55000e00080470b56000c0048013001e05d2009c0010239003e0008061022e37c40a68fc28013000429840038002011c2d5801b000617dc00481171f5e00ac4cb8f94801300042a740038002011c2d58aeb0f7617dc5638819022e3ebc77a80611f2a3f0c00a833b04d238fc0068da28003000c3338017003e004c100800100fa003c004802915d6) (q (ReplayFast.packedGroup 4 0x11647d782e30f15002600081e3007e001c7ca801b1c7e0f4400e802712d600a40048017050a05aa014c00103c600fc003801b1c7e009c03082990606276416281531b4611d427f8229162a2e9a013c00103c600fc00380610305007600081e3007e001c7ca800b1be2116c557401b80023e540f1800b007e001c0578061003a26fc5758a770036007c45f89d91b46073c7dd401b80023f040f1803f000e01844df8fc307ca005c7de83c10ca2006c000800b1be2078c01f8007117e18147dd860702123efa00ec00103c600fc0038f95001637c4030818d05320c0c076801f058a00747dd8027046600a2013c001058a00747dd800b1be2078c01f800700c2009c014cfbf044a0422013c0010c221c9c0c58717006616947d7401d8002078c01f800704620fe4184909b1f7a204c00d80768017000c000801d0016078c01f800700c200a4013401d8002002c0f1803f000e018400e8029952a089200ec001007610a2005c00103c600fc0038061137e000c3dd8819001605944ca8da2801700040f1803f000e01844df8027000700040f18117007e001c0308031005e16ac005807d000600a40158cd91bde3ed406684ed23120fcc00e8da1138208a43ef401d80021eec40c87cd03c600fc003822f14d22de45d7807b08020dcc14b834d00fe) (ReplayFast.packedGroup 3 0x7447a5801101aa378a008c009008e0014012800a80130004002800b0006025c01085cf053e082a002c0170c4a001400580030032002435786b50d663bec4ae8eff1dfa068c393836f05be26ca004c0190022005400080030016045c74380971af637640108007024225ac77980570012007a00bc0010016001c0018019002a004404b8ef71bb235ec0f78ef300d23bfc35a845b0291004e180800b109e0542005c00100063bd40238012800f000c7778047001e3cfa001c003000d002624680670b9d001e000801b1c7e008c0f1803f000e01840058df11f2a002400f818d137e005c41f8fba802f000444890590c26))) (q (ReplayFast.packedGroup 2 0x34004801f0016001c0018d7b07f6003c3d68efb0d5e4622007c009003e001c00680031af60fec0058a9505550036002800b000e000c0078021001a03c46ec8ef308a6010c0668efd152a3bea007c00b001e1abc009804701b1003e02380df000a002c08b8e9905de00b2004c00f0012011c002800b000e) (q (ReplayFast.packedGroup 1 0x2c00186af00263d2a001c001008e0034004801f000a001c001804b07f610cc6c640038002011c004801f0016001c8ea8f4b06021fcc7e940018002) (ReplayFast.packedGroup 0 0x200140e88001008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35088 : (runProg 6 (evenMask 217) (s35088,get4 s35088 0) p35088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h53 h54 h74 h75 h85 h89 h98 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35088 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7785,(R u65 Z19 65)⟩,⟨(R Z932 u81 81),Z5234,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z7006,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1180,Z5423,Z1180,Z1180⟩,⟨Z2006,(R (R Z6301 u21 21) u85 85),Z2006,Z2006⟩,⟨Z2827,Z7171,Z2827,Z2827⟩⟩,⟨⟨Z385,Z4452,Z385,Z385⟩,⟨(R u89 Z1401 89),Z5580,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2197,(R Z6536 u98 98),Z2197,Z2197⟩,⟨(R Z3021 u51 51),(R Z7522 u98 98),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z646,Z4927,Z646,Z646⟩,⟨(R u96 Z1600 96),Z5785,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z6798,Z2345,Z2345⟩,⟨Z3225,Z7616,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z7840,(R u65 Z118 65)⟩,⟨(R Z984 u81 81),Z5288,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,Z6024,Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z7089,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z3799,Z293,Z293⟩,⟨(R u32 Z1218 32),Z5478,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,(R (R Z6356 u21 21) u85 85),Z2028,Z2028⟩,⟨(R Z2887 u118 118),Z7416,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u74 Z500 74),Z4742,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6600,Z2236,Z2236⟩,⟨Z3075,Z7544,Z3075,Z3075⟩⟩,⟨⟨(R Z692 u10 10),Z5057,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1644 96),Z5812,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7652 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3618,Z172,Z172⟩,⟨Z1021,Z5353,Z1021,Z1021⟩,⟨Z1912,Z6076,Z1912,Z1912⟩,⟨Z2674,(R (R Z7112 u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z328,Z3845,Z328,Z328⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5506,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6436,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2956,(R Z7452 u98 98),Z2956,Z2956⟩⟩,⟨⟨(R u75 Z548 75),Z4790,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1505 89),Z5714,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),Z6672,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3117,(R (R Z7569 u21 21) u85 85),Z3117,Z3117⟩⟩,⟨⟨Z748,Z5106,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5836,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2430 112),Z6867,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,(R (R Z7671 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z189,Z3658,Z189,Z189⟩,⟨Z1095,Z5388,Z1095,Z1095⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6130 u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7142,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z350,Z3869,Z350,Z350⟩,⟨(R u74 Z1347 74),Z5551,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6467 u21 21) u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2994 u121 121),Z7493,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4868,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1556 96),Z5748,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,Z6739,Z2329,Z2329⟩,⟨(R Z3154 u121 121),Z7597,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5183,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z5866,Z1798,Z1798⟩,⟨(R u112 Z2476 112),Z6956,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3388,(R Z7741 u98 98),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7801,(R u65 Z27 65)⟩,⟨Z941,Z5263,Z941,Z941⟩,⟨Z1843,(R (R Z5982 u21 21) u85 85),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z7069,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3761,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5430,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2014,Z6314,Z2014,Z2014⟩,⟨Z2835,(R Z7401 u98 98),Z2835,Z2835⟩⟩,⟨⟨Z392,Z4556,Z392,Z392⟩,⟨(R u75 Z1406 75),Z5586,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2217,(R Z6548 u98 98),Z2217,Z2217⟩,⟨Z3032,(R Z7527 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨(R u96 Z1604 96),Z5792,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6804,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,Z7621,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3514,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z989,Z5306,Z989,Z989⟩,⟨(R (R Z1892 u33 33) u53 53),Z6046,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2646,(R (R Z7095 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z297,Z3813,Z297,Z297⟩,⟨(R u96 Z1232 96),Z5484,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6380,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u118 118),(R (R Z7425 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z504 74),Z4754,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1452 96),Z5671,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6620,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3099,Z7550,Z3099,Z3099⟩⟩,⟨⟨(R u74 Z702 74),Z5063,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1648 96),Z5816,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7657 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1922,Z6096,Z1922,Z1922⟩,⟨Z2678,(R (R Z7117 u21 21) u85 85),Z2678,Z2678⟩⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨Z1325,Z5522,Z1325,Z1325⟩,⟨(R u112 Z2074 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,Z7460,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z558 75),Z4805,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1521 32),Z5727,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6704,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3127 u53 53),(R (R Z7574 u21 21) u85 85),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z765,Z5140,Z765,Z765⟩,⟨(R (R Z1734 u2 2) u33 33),Z5849,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z6873,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,(R (R Z7676 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z193,Z3666,Z193,Z193⟩,⟨Z1133,Z5394,Z1133,Z1133⟩,⟨Z1977,Z6137,Z1977,Z1977⟩,⟨Z2795,Z7146,Z2795,Z2795⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1369,Z5560,Z1369,Z1369⟩,⟨Z2138,(R (R Z6477 u21 21) u85 85),Z2138,Z2138⟩,⟨Z2999,Z7498,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨(R u96 Z1561 96),Z5757,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z6745,Z2333,Z2333⟩,⟨(R u54 Z3163 54),Z7602,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5187,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1812,Z5871,Z1812,Z1812⟩,⟨(R u112 Z2480 112),Z6969,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3395,(R Z7751 u98 98),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3488,Z7813,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5267,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z5994,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z7074,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z3765,Z281,Z281⟩,⟨Z1199,Z5450,Z1199,Z1199⟩,⟨Z2019,Z6336,Z2019,Z2019⟩,⟨Z2839,Z7405,Z2839,Z2839⟩⟩,⟨⟨Z403,Z4644,Z403,Z403⟩,⟨(R u32 Z1424 32),Z5621,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,(R Z6568 u98 98),Z2226,Z2226⟩,⟨(R Z3046 u121 121),Z7532,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z664,Z4984,Z664,Z664⟩,⟨(R u96 Z1608 96),Z5801,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z6809,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3566,Z158,Z158⟩,⟨Z993,Z5312,Z993,Z993⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6054 u21 21) u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7100,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,⟨(R u96 Z1241 96),Z5491,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z6398,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2904 49),(R (R Z7430 u21 21) u85 85),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4763,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1463,Z5694,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z6640,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,Z7555,Z3104,Z3104⟩⟩,⟨⟨Z706,Z5071,Z706,Z706⟩,⟨(R u96 Z1652 96),Z5827,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z6849,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,(R (R Z7661 u21 21) u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z181,Z3641,Z181,Z181⟩,⟨Z1031,Z5373,Z1031,Z1031⟩,⟨(R u54 Z1930 54),Z6114,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2719 113),(R Z7133 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3859,Z341,Z341⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5534,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u9 Z2087 9),(R (R Z6458 u21 21) u85 85),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2971 u50 50),Z7476,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4817,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5733,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z6724,Z2311,Z2311⟩,⟨Z3139,(R Z7588 u98 98),Z3139,Z3139⟩⟩,⟨⟨Z777,Z5146,Z777,Z777⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u48 Z2457 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3373,(R (R Z7684 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3684,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5407,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1989,Z6142,Z1989,Z1989⟩,⟨(R (R Z2808 u51 51) u53 53),Z7151,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z360,Z3886,Z360,Z360⟩,⟨(R u89 Z1388 89),Z5564,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2153,(R (R Z6484 u21 21) u85 85),Z2153,Z2153⟩,⟨Z3005,(R (R Z7503 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z624 9),Z4904,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1576 32),Z5764,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6784,Z2337,Z2337⟩,⟨Z3181,Z7606,Z3181,Z3181⟩⟩,⟨⟨Z922,Z5198,Z922,Z922⟩,⟨Z1817,Z5930,Z1817,Z1817⟩,⟨(R u112 Z2484 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3434,(R Z7768 u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3496,Z7821,(R u74 (R u65 Z69 65) 74)⟩,⟨Z971,Z5281,Z971,Z971⟩,⟨(R Z1865 u98 98),Z6006,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2613 113),(R Z7085 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z3773,Z287,Z287⟩,⟨(R u32 Z1209 32),Z5464,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2024,Z6347,Z2024,Z2024⟩,⟨(R u54 Z2844 54),(R (R Z7411 u21 21) u85 85),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u74 Z496 74),Z4732,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1431 32),Z5645,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2231 75),Z6580,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3051 u121 121),Z7539,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z5036,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1631 32),Z5807,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2376 112),Z6814,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3613,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1014,Z5334,Z1014,Z1014⟩,⟨Z1905,Z6066,Z1905,Z1905⟩,⟨Z2670,(R (R (R Z7108 u21 21) u85 85) u98 98),Z2670,Z2670⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3830,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5502,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2947,(R Z7445 u98 98),Z2947,Z2947⟩⟩,⟨⟨(R u75 Z544 75),Z4775,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u89 Z1498 89),Z5707,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),Z6652,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,Z7564,Z3109,Z3109⟩⟩,⟨⟨Z738,Z5093,Z738,Z738⟩,⟨(R u96 Z1656 96),Z5832,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),Z6857,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,(R (R Z7666 u21 21) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,Z3649,Z185,Z185⟩,⟨Z1038,Z5379,Z1038,Z1038⟩,⟨(R u54 Z1941 54),(R (R Z6121 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 Z2749 54),Z7137,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z346,Z3863,Z346,Z346⟩,⟨(R u89 Z1340 89),Z5543,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2102 9),(R (R Z6463 u21 21) u85 85),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2988,Z7488,Z2988,Z2988⟩⟩,⟨⟨(R Z590 u11 11),Z4848,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1546 96),Z5744,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6734,Z2315,Z2315⟩,⟨Z3147,(R Z7593 u98 98),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3382,(R Z7734 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1148,Z5415,Z1148,Z1148⟩,⟨Z1996,Z6158,Z1996,Z1996⟩,⟨Z2818,Z7161,Z2818,Z2818⟩⟩,⟨⟨Z378,Z4308,Z378,Z378⟩,⟨(R u89 Z1397 89),Z5575,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2169 74),(R (R Z6489 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3012,(R (R Z7508 u21 21) u85 85),Z3012,Z3012⟩⟩,⟨⟨(R u9 Z631 9),Z4920,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1580 32),Z5776,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6792,Z2341,Z2341⟩,⟨(R Z3208 u118 118),Z7611,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z926,Z5221,Z926,Z926⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R u113 Z2506 113),(R (R Z6980 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3443,Z7779,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7794,(R u65 Z20 65)⟩,⟨(R Z933 u81 81),Z5248,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z7007,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3758,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1184,Z5425,Z1184,Z1184⟩,⟨Z2009,(R (R Z6302 u21 21) u85 85),Z2009,Z2009⟩,⟨Z2829,Z7172,Z2829,Z2829⟩⟩,⟨⟨Z386,Z4484,Z386,Z386⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5581,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2203,(R Z6540 u98 98),Z2203,Z2203⟩,⟨(R Z3023 u51 51),(R Z7523 u98 98),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z647,Z4930,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5786,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z6799,Z2346,Z2346⟩,⟨Z3226,Z7617,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3506,Z7841,(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z985 u81 81),Z5303,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1870 u98 98),Z6028,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2626,Z7092,Z2626,Z2626⟩⟩,⟨⟨Z294,Z3800,Z294,Z294⟩,⟨(R u32 Z1219 32),Z5479,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2029,(R Z6362 u98 98),Z2029,Z2029⟩,⟨(R Z2888 u118 118),Z7419,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u74 Z501 74),Z4743,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z6604,Z2242,Z2242⟩,⟨Z3077,Z7545,Z3077,Z3077⟩⟩,⟨⟨(R Z693 u10 10),Z5058,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1645 96),Z5813,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7653 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3619,Z173,Z173⟩,⟨Z1022,Z5359,Z1022,Z1022⟩,⟨Z1918,Z6080,Z1918,Z1918⟩,⟨Z2675,(R (R Z7114 u21 21) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z329,Z3847,Z329,Z329⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5508,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6440,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,Z7455,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z555 75),Z4796,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1508,Z5720,Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z6692,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3118,(R (R Z7570 u21 21) u85 85),Z3118,Z3118⟩⟩,⟨⟨(R Z749 u11 11),Z5107,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5837,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),Z6870,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,(R (R Z7672 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z190,Z3661,Z190,Z190⟩,⟨(R u54 Z1108 54),Z5389,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1972 u98 98),(R Z6132 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7143,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z351,Z3870,Z351,Z351⟩,⟨(R u74 Z1350 74),Z5554,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6468 u21 21) u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2995 u121 121),Z7494,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 Z600 75),Z4870,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1557 96),Z5749,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,⟨(R Z3156 u121 121),Z7598,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z883,Z5184,Z883,Z883⟩,⟨Z1799,Z5868,Z1799,Z1799⟩,⟨(R u112 Z2477 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3392,(R Z7746 u98 98),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7804,(R u65 Z30 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5264,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1844,(R (R Z5984 u21 21) u85 85),Z1844,Z1844⟩,⟨(R u113 Z2557 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z3762,Z275,Z275⟩,⟨(R Z1196 u85 85),Z5436,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2015,Z6320,Z2015,Z2015⟩,⟨Z2836,Z7402,Z2836,Z2836⟩⟩,⟨⟨Z395,Z4584,Z395,Z395⟩,⟨(R u32 Z1414 32),Z5597,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,(R Z6556 u98 98),Z2218,Z2218⟩,⟨Z3035,(R Z7529 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z658,Z4957,Z658,Z658⟩,⟨(R u96 Z1605 96),Z5793,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6805,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,Z7630,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3515,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z990,Z5307,Z990,Z990⟩,⟨(R (R Z1893 u5 5) u33 33),Z6048,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2647,(R Z7097 u98 98),Z2647,Z2647⟩⟩,⟨⟨Z298,Z3816,Z298,Z298⟩,⟨(R u96 Z1235 96),Z5486,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6388,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2895 49),(R (R Z7426 u21 21) u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z505 74),Z4757,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1456 96),Z5679,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6624,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3100,Z7551,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z703 74),Z5065,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1649 96),Z5819,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7658 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z178,Z3635,Z178,Z178⟩,⟨Z1027,Z5368,Z1027,Z1027⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨Z2679,(R Z7128 u98 98),Z2679,Z2679⟩⟩,⟨⟨Z334,Z3855,Z334,Z334⟩,⟨(R (R Z1330 u10 10) u25 25),Z5524,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2076 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2967 u50 50),Z7471,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4806,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5728,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,⟨(R Z3130 u53 53),(R (R Z7575 u21 21) u85 85),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R u75 Z767 75),Z5143,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5850,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6878,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,(R (R Z7677 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3668,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5399,Z1138,Z1138⟩,⟨Z1978,Z6139,Z1978,Z1978⟩,⟨Z2796,Z7148,Z2796,Z2796⟩⟩,⟨⟨Z356,Z3880,Z356,Z356⟩,⟨(R (R Z1381 u11 11) u25 25),Z5561,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2141,(R (R Z6478 u21 21) u85 85),Z2141,Z2141⟩,⟨Z3000,Z7499,Z3000,Z3000⟩⟩,⟨⟨(R u9 Z619 9),Z4879,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1572,Z5758,Z1572,Z1572⟩,⟨Z2334,Z6746,Z2334,Z2334⟩,⟨Z3165,Z7603,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5188,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1813,Z5872,Z1813,Z1813⟩,⟨(R u112 Z2481 112),(R (R (R Z6972 u21 21) u85 85) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3397,(R Z7752 u98 98),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3489,Z7814,(R u65 Z64 65)⟩,⟨Z967,Z5269,Z967,Z967⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z7079,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z3767,Z282,Z282⟩,⟨(R Z1200 u85 85),Z5453,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2021,Z6340,Z2021,Z2021⟩,⟨Z2840,Z7408,Z2840,Z2840⟩⟩,⟨⟨Z404,Z4648,Z404,Z404⟩,⟨(R u32 Z1425 32),Z5624,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2228 75),Z6572,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3047 u121 121),Z7533,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z5001,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1627 32),Z5803,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z6810,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3254,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z159,Z3569,Z159,Z159⟩,⟨Z999,Z5323,Z999,Z999⟩,⟨Z1899,(R (R Z6056 u21 21) u85 85),Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),Z7103,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z309,Z3824,Z309,Z309⟩,⟨(R u96 Z1242 96),Z5492,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6400,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2907 49),(R (R Z7431 u21 21) u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4769,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1466,Z5702,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6645,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,Z7556,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z714 74),Z5072,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1653 96),Z5828,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),Z6850,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R (R Z7663 u21 21) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z182,Z3642,Z182,Z182⟩,⟨Z1034,Z5374,Z1034,Z1034⟩,⟨Z1931,Z6117,Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R Z7134 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z342,Z3860,Z342,Z342⟩,⟨(R u89 Z1337 89),Z5537,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2090 9),(R (R Z6460 u21 21) u85 85),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2984,Z7477,Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4820,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5734,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6725,Z2312,Z2312⟩,⟨Z3140,(R Z7589 u98 98),Z3140,Z3140⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5147,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R u48 Z2462 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3375,(R (R Z7685 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3699,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5408,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1990,Z6143,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),Z7155,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z372,Z4056,Z372,Z372⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5565,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2159 u10 10),(R (R Z6485 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3006,(R (R Z7504 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u9 Z625 9),Z4910,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1577 32),Z5765,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z6786,Z2338,Z2338⟩,⟨(R Z3205 u118 118),Z7608,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z923,Z5205,Z923,Z923⟩,⟨Z1818,Z5942,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3436,Z7769,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3498,Z7830,(R u65 Z115 65)⟩,⟨Z972,Z5283,Z972,Z972⟩,⟨(R Z1866 u98 98),Z6008,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2614 113),Z7086,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z3774,Z288,Z288⟩,⟨(R u32 Z1210 32),Z5473,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,Z6352,Z2025,Z2025⟩,⟨Z2865,(R Z7413 u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u74 Z497 74),Z4733,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1432 32),Z5647,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2233 75),Z6588,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3052,Z7540,Z3052,Z3052⟩⟩,⟨⟨(R Z670 u73 73),Z5047,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1636 32),Z5808,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z6816,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3261,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3615,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1015,Z5336,Z1015,Z1015⟩,⟨Z1906,Z6068,Z1906,Z1906⟩,⟨Z2671,(R (R Z7109 u21 21) u85 85),Z2671,Z2671⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3831,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5503,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2061 112),(R Z6412 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2950,(R Z7446 u98 98),Z2950,Z2950⟩⟩,⟨⟨(R u75 Z545 75),Z4778,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u89 Z1499 89),Z5708,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2274 112),Z6660,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3111,Z7565,Z3111,Z3111⟩⟩,⟨⟨Z739,Z5101,Z739,Z739⟩,⟨(R u96 Z1657 96),Z5833,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6859,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,(R (R Z7667 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z186,Z3651,Z186,Z186⟩,⟨Z1039,Z5380,Z1039,Z1039⟩,⟨(R u54 Z1943 54),(R (R Z6122 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2750 54),Z7138,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z347,Z3864,Z347,Z347⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5547,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2104 u33 33),(R (R Z6464 u21 21) u85 85),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2990,(R (R Z7489 u21 21) u85 85),Z2990,Z2990⟩⟩,⟨⟨(R Z591 u10 10),Z4854,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1547 96),Z5745,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6735,Z2326,Z2326⟩,⟨Z3151,(R Z7594 u98 98),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5167,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5863,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6952,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3384,(R Z7737 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z261,Z3713,Z261,Z261⟩,⟨Z1165,Z5416,Z1165,Z1165⟩,⟨Z2001,Z6160,Z2001,Z2001⟩,⟨Z2821,Z7162,Z2821,Z2821⟩⟩,⟨⟨Z379,Z4352,Z379,Z379⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5576,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u74 Z2172 74),(R (R Z6490 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3015,(R (R Z7509 u21 21) u85 85),Z3015,Z3015⟩⟩,⟨⟨Z634,Z4923,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5779,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R (R Z6794 u21 21) u85 85),Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7612,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z929,Z5225,Z929,Z929⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3446,Z7780,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7797,(R u65 Z23 65)⟩,⟨(R Z934 u81 81),Z5257,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7025,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3759,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1193,Z5427,Z1193,Z1193⟩,⟨Z2010,(R (R Z6304 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2833,Z7398,Z2833,Z2833⟩⟩,⟨⟨Z389,Z4512,Z389,Z389⟩,⟨(R u75 Z1403 75),Z5582,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2211 u11 11),(R Z6544 u98 98),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3025 u51 51),(R Z7524 u98 98),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨(R u96 Z1602 96),Z5787,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z6800,Z2347,Z2347⟩,⟨Z3229,Z7619,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,Z7842,(R u65 Z126 65)⟩,⟨(R Z986 u81 81),Z5304,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨Z2628,Z7093,Z2628,Z2628⟩⟩,⟨⟨Z295,Z3810,Z295,Z295⟩,⟨(R u32 Z1221 32),Z5480,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,(R Z6364 u98 98),Z2030,Z2030⟩,⟨(R Z2890 u118 118),Z7422,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u74 Z502 74),Z4744,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1450 96),Z5668,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z6608,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3078,Z7546,Z3078,Z3078⟩⟩,⟨⟨Z695,Z5060,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5814,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7654 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3620,Z174,Z174⟩,⟨Z1023,Z5360,Z1023,Z1023⟩,⟨Z1919,Z6088,Z1919,Z1919⟩,⟨Z2676,(R (R Z7115 u21 21) u85 85),Z2676,Z2676⟩⟩,⟨⟨Z330,Z3848,Z330,Z330⟩,⟨Z1307,Z5513,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6444,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,Z7457,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z556 75),Z4799,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u89 Z1511 89),Z5721,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2285 112),Z6696,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,(R (R Z7571 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z761 75),Z5109,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6871,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,(R (R Z7674 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z191,Z3663,Z191,Z191⟩,⟨(R u54 Z1113 54),Z5391,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1974 u118 118),Z6134,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7144,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z352,Z3873,Z352,Z352⟩,⟨(R u74 Z1353 74),Z5555,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6469 u21 21) u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2996 u121 121),Z7495,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4874,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1558 96),Z5752,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2331,Z6741,Z2331,Z2331⟩,⟨(R Z3157 u121 121),Z7599,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z894,Z5185,Z894,Z894⟩,⟨Z1801,Z5869,Z1801,Z1801⟩,⟨(R u112 Z2478 112),(R Z6961 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3393,(R Z7747 u98 98),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3465,Z7805,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5265,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R Z5990 u98 98),Z1850,Z1850⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z7072 u98 98),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨(R Z1197 u85 85),Z5440,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2016,Z6324,Z2016,Z2016⟩,⟨Z2837,Z7403,Z2837,Z2837⟩⟩,⟨⟨Z398,Z4612,Z398,Z398⟩,⟨(R u32 Z1419 32),Z5603,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2219 75),(R Z6560 u98 98),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3044,(R Z7530 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z659,Z4962,Z659,Z659⟩,⟨(R u96 Z1606 96),Z5794,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3248,Z7631,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,Z5308,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6052,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2648,Z7098,Z2648,Z2648⟩⟩,⟨⟨Z299,Z3820,Z299,Z299⟩,⟨(R u96 Z1236 96),Z5487,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z6392,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2898 49),(R (R Z7427 u21 21) u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4760,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5681,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6628,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,Z7553,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z704 74),Z5068,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1650 96),Z5824,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7659 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3637,Z179,Z179⟩,⟨Z1029,Z5369,Z1029,Z1029⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨Z2680,(R Z7129 u98 98),Z2680,Z2680⟩⟩,⟨⟨Z335,Z3856,Z335,Z335⟩,⟨(R Z1333 u10 10),Z5526,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,(R (R (R Z6456 u21 21) u85 85) u98 98),Z2083,Z2083⟩,⟨(R Z2968 u50 50),Z7472,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4807,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1530 32),Z5730,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,Z6712,Z2303,Z2303⟩,⟨(R Z3131 u53 53),(R (R Z7576 u21 21) u85 85),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R u75 Z768 75),Z5144,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5852,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6879,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,(R (R Z7682 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3670,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u85 85),Z5404,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1980,Z6140,Z1980,Z1980⟩,⟨Z2797,Z7149,Z2797,Z2797⟩⟩,⟨⟨Z357,Z3881,Z357,Z357⟩,⟨(R (R Z1383 u11 11) u25 25),Z5562,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2144,(R (R Z6480 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3002,Z7500,Z3002,Z3002⟩⟩,⟨⟨Z621,Z4900,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5759,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,(R (R Z6781 u21 21) u85 85),Z2335,Z2335⟩,⟨(R u54 Z3166 54),Z7604,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5189,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1814,(R Z5914 u98 98),Z1814,Z1814⟩,⟨(R u112 Z2482 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3432,(R Z7753 u98 98),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3491,Z7819,(R u74 (R u65 Z66 65) 74)⟩,⟨Z968,Z5274,Z968,Z968⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z7080,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z3769,Z283,Z283⟩,⟨Z1201,Z5455,Z1201,Z1201⟩,⟨Z2022,Z6342,Z2022,Z2022⟩,⟨(R u54 Z2841 54),Z7409,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z405,Z4716,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5628,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6576,Z2229,Z2229⟩,⟨(R Z3048 u121 121),Z7536,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z5007,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1628 32),Z5804,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z6811,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3255,(R (R (R Z7645 u21 21) u85 85) u98 98),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z160,Z3572,Z160,Z160⟩,⟨Z1002,Z5330,Z1002,Z1002⟩,⟨Z1900,(R Z6062 u98 98),Z1900,Z1900⟩,⟨Z2666,Z7104,Z2666,Z2666⟩⟩,⟨⟨Z310,Z3826,Z310,Z310⟩,⟨(R u96 Z1244 96),Z5499,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2910 49),(R (R Z7432 u21 21) u85 85),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4773,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1476,Z5704,Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z6647,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3106,Z7562,Z3106,Z3106⟩⟩,⟨⟨(R u74 Z715 74),Z5074,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1654 96),Z5830,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),Z6852,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3322,(R (R Z7664 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z1036,Z5376,Z1036,Z1036⟩,⟨(R u54 Z1934 54),Z6119,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7135 u98 98),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨(R u89 Z1338 89),Z5538,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2093 9),(R (R Z6461 u21 21) u85 85),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2985,Z7478,Z2985,Z2985⟩⟩,⟨⟨Z565,Z4825,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5739,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6728,Z2313,Z2313⟩,⟨Z3141,(R Z7590 u98 98),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5161,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5860,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6936 u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3378,(R (R Z7686 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5413,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1991,Z6148,Z1991,Z1991⟩,⟨(R (R Z2810 u51 51) u53 53),Z7156,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z4092,Z374,Z374⟩,⟨(R u89 Z1390 89),Z5573,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2166 74),(R (R Z6486 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,(R (R Z7505 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z628,Z4915,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5767,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z6787,Z2339,Z2339⟩,⟨(R Z3206 u118 118),Z7609,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z924,Z5213,Z924,Z924⟩,⟨Z1819,Z5950,Z1819,Z1819⟩,⟨(R u112 Z2487 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3437,Z7770,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3500,Z7831,(R u75 (R u65 Z116 65) 75)⟩,⟨Z980,Z5284,Z980,Z980⟩,⟨(R Z1867 u98 98),Z6016,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2615 113),Z7087,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z3793,Z289,Z289⟩,⟨(R u32 Z1212 32),Z5476,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2026,(R (R Z6353 u21 21) u85 85),Z2026,Z2026⟩,⟨Z2872,Z7414,Z2872,Z2872⟩⟩,⟨⟨(R u74 Z498 74),Z4734,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1440 96),Z5648,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2234 75),Z6592,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3054,Z7542,Z3054,Z3054⟩⟩,⟨⟨Z671,Z5053,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5809,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3616,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1018,Z5337,Z1018,Z1018⟩,⟨Z1907,Z6072,Z1907,Z1907⟩,⟨Z2672,(R (R Z7110 u21 21) u85 85),Z2672,Z2672⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3832,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5504,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),Z6420,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2952,(R Z7447 u98 98),Z2952,Z2952⟩⟩,⟨⟨(R u75 Z546 75),Z4779,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1502,Z5712,Z1502,Z1502⟩,⟨(R u112 Z2275 112),Z6664,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3112,Z7566,Z3112,Z3112⟩⟩,⟨⟨Z740,Z5103,Z740,Z740⟩,⟨(R u96 Z1658 96),Z5834,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6860,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,(R (R Z7669 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z187,Z3652,Z187,Z187⟩,⟨Z1040,Z5381,Z1040,Z1040⟩,⟨Z1954,(R (R Z6123 u21 21) u85 85),Z1954,Z1954⟩,⟨(R u54 Z2754 54),Z7139,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z348,Z3866,Z348,Z348⟩,⟨(R u89 Z1342 89),Z5548,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2110,(R (R Z6465 u21 21) u85 85),Z2110,Z2110⟩,⟨Z2992,(R Z7491 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4860,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1548 96),Z5746,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R (R Z6736 u21 21) u85 85),Z2327,Z2327⟩,⟨(R Z3152 u121 121),(R Z7595 u98 98),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5178,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5864,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z6953,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3385,(R Z7738 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z262,Z3716,Z262,Z262⟩,⟨Z1167,Z5417,Z1167,Z1167⟩,⟨Z2002,Z6164,Z2002,Z2002⟩,⟨Z2822,Z7169,Z2822,Z2822⟩⟩,⟨⟨Z380,Z4392,Z380,Z380⟩,⟨(R u89 Z1399 89),Z5578,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2183 u98 98),(R (R Z6492 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3018,(R (R Z7510 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z637 9),Z4924,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1582 32),Z5780,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,(R Z6796 u98 98),Z2343,Z2343⟩,⟨Z3211,Z7614,Z3211,Z3211⟩⟩,⟨⟨(R Z930 u81 81),Z5227,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z5957,Z1828,Z1828⟩,⟨(R u113 Z2509 113),(R Z6994 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3447,Z7783,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7800,(R u65 Z24 65)⟩,⟨Z936,Z5260,Z936,Z936⟩,⟨Z1839,(R (R Z5981 u21 21) u85 85),Z1839,Z1839⟩,⟨(R u113 Z2550 113),Z7068,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3760,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1194,Z5429,Z1194,Z1194⟩,⟨Z2013,(R Z6312 u98 98),Z2013,Z2013⟩,⟨Z2834,(R (R Z7399 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨Z391,Z4536,Z391,Z391⟩,⟨(R u75 Z1405 75),Z5585,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2212 u11 11),(R Z6546 u98 98),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3031,(R Z7525 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z653,Z4934,Z653,Z653⟩,⟨(R u96 Z1603 96),Z5788,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6802,Z2348,Z2348⟩,⟨Z3234,Z7620,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,Z7852,(R u65 Z127 65)⟩,⟨(R Z988 u81 81),Z5305,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨Z2645,Z7094,Z2645,Z2645⟩⟩,⟨⟨Z296,Z3811,Z296,Z296⟩,⟨(R u96 Z1229 96),Z5481,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6372,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,(R (R (R Z7424 u21 21) u85 85) u98 98),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z503 74),Z4751,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1451 96),Z5669,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z6616,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3080,Z7549,Z3080,Z3080⟩⟩,⟨⟨(R Z697 u10 10),Z5062,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1647 96),Z5815,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7656 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3632,Z175,Z175⟩,⟨Z1024,Z5362,Z1024,Z1024⟩,⟨Z1920,Z6092,Z1920,Z1920⟩,⟨Z2677,(R (R Z7116 u21 21) u85 85),Z2677,Z2677⟩⟩,⟨⟨Z331,Z3852,Z331,Z331⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨(R u112 Z2073 112),Z6448,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,Z7458,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z557 75),Z4804,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1516 u85 85),Z5723,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),Z6700,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3126 u53 53),(R (R Z7572 u21 21) u85 85),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨(R u75 Z763 75),Z5137,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5848,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6872,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,(R (R Z7675 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z192,Z3665,Z192,Z192⟩,⟨(R u54 Z1114 54),Z5393,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6136,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2787,Z7145,Z2787,Z2787⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1360,Z5557,Z1360,Z1360⟩,⟨Z2136,(R (R Z6472 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z2997 u121 121),Z7497,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z611,Z4875,Z611,Z611⟩,⟨(R u96 Z1559 96),Z5756,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z6742,Z2332,Z2332⟩,⟨Z3158,Z7601,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5186,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1810,Z5870,Z1810,Z1810⟩,⟨(R u112 Z2479 112),Z6962,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3394,(R Z7748 u98 98),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3467,Z7806,(R u65 Z62 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5266,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1851,(R Z5992 u98 98),Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z7073,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨(R Z1198 u85 85),Z5441,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,Z6328,Z2017,Z2017⟩,⟨Z2838,Z7404,Z2838,Z2838⟩⟩,⟨⟨Z401,Z4640,Z401,Z401⟩,⟨(R u32 Z1420 32),Z5608,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2224 75),(R Z6564 u98 98),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3045,Z7531,Z3045,Z3045⟩⟩,⟨⟨Z660,Z4971,Z660,Z660⟩,⟨(R u96 Z1607 96),Z5798,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6808 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3251,Z7632,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z992,Z5309,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6053 u21 21) u85 85),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7099,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5490,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z6396,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2901 49),(R (R Z7428 u21 21) u85 85),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4762,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5692,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6632,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3103,Z7554,Z3103,Z3103⟩⟩,⟨⟨Z705,Z5070,Z705,Z705⟩,⟨(R u96 Z1651 96),Z5825,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),(R Z6841 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7660 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3639,Z180,Z180⟩,⟨Z1030,Z5370,Z1030,Z1030⟩,⟨Z1929,Z6112,Z1929,Z1929⟩,⟨(R u113 Z2718 113),(R Z7130 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z336,Z3858,Z336,Z336⟩,⟨(R u89 Z1335 89),Z5529,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2084,(R (R Z6457 u21 21) u85 85),Z2084,Z2084⟩,⟨(R Z2970 u50 50),Z7473,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4816,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5731,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,(R (R Z6719 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3133,(R (R Z7577 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z774,Z5145,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5857,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6882,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,(R (R Z7683 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5405,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1988,Z6141,Z1988,Z1988⟩,⟨Z2807,Z7150,Z2807,Z2807⟩⟩,⟨⟨Z359,Z3885,Z359,Z359⟩,⟨(R Z1385 u11 11),Z5563,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2150,(R (R Z6481 u21 21) u85 85),Z2150,Z2150⟩,⟨Z3003,(R (R (R Z7502 u21 21) u85 85) u98 98),Z3003,Z3003⟩⟩,⟨⟨Z622,Z4903,Z622,Z622⟩,⟨(R u32 Z1575 32),Z5760,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R Z6783 u98 98),Z2336,Z2336⟩,⟨(R u54 Z3167 54),Z7605,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z920,Z5192,Z920,Z920⟩,⟨Z1815,Z5922,Z1815,Z1815⟩,⟨(R u112 Z2483 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3433,(R Z7766 u98 98),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3495,Z7820,(R u65 Z67 65)⟩,⟨Z969,Z5277,Z969,Z969⟩,⟨Z1863,Z6004,Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R (R Z7083 u21 21) u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z3771,Z286,Z286⟩,⟨(R u32 Z1203 32),Z5459,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2023,Z6345,Z2023,Z2023⟩,⟨(R u54 Z2843 54),Z7410,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4720,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1430 32),Z5643,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2230 75),Z6578,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3049 u121 121),Z7537,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z5028,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1629 32),Z5805,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z6812,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3258,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3578,Z161,Z161⟩,⟨Z1005,Z5332,Z1005,Z1005⟩,⟨Z1901,(R Z6064 u98 98),Z1901,Z1901⟩,⟨Z2668,Z7106,Z2668,Z2668⟩⟩,⟨⟨Z320,Z3829,Z320,Z320⟩,⟨(R u96 Z1245 96),Z5501,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z7433 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z543 75),Z4774,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1482,Z5706,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z6648,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,Z7563,Z3108,Z3108⟩⟩,⟨⟨Z721,Z5085,Z721,Z721⟩,⟨(R u96 Z1655 96),Z5831,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),Z6856,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3326,(R (R Z7665 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3645,Z184,Z184⟩,⟨Z1037,Z5378,Z1037,Z1037⟩,⟨(R u54 Z1936 54),Z6120,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2748 54),(R Z7136 u98 98),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z345,Z3862,Z345,Z345⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5541,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2096 9),(R (R Z6462 u21 21) u85 85),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2987,Z7487,Z2987,Z2987⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4839,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1535 32),Z5743,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6729,Z2314,Z2314⟩,⟨Z3146,(R Z7591 u98 98),Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5163,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5861,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6946,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3380,(R (R Z7687 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3704,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1147 u118 118),Z5414,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1993,Z6156,Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z7159,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4296,Z377,Z377⟩,⟨(R u75 Z1394 75),Z5574,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2168,(R (R Z6488 u21 21) u85 85),Z2168,Z2168⟩,⟨Z3011,(R (R Z7506 u21 21) u85 85),Z3011,Z3011⟩⟩,⟨⟨(R u9 Z630 9),Z4916,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1579 32),Z5775,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z6790,Z2340,Z2340⟩,⟨Z3207,Z7610,Z3207,Z3207⟩⟩,⟨⟨Z925,Z5215,Z925,Z925⟩,⟨Z1820,Z5951,Z1820,Z1820⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z6979 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3439,Z7776,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3501,Z7832,(R u65 Z117 65)⟩,⟨(R Z983 u81 81),Z5287,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1868 u98 98),Z6020,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2616 113),Z7088,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5477,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,(R (R Z6354 u21 21) u85 85),Z2027,Z2027⟩,⟨Z2873,Z7415,Z2873,Z2873⟩⟩,⟨⟨(R u74 Z499 74),Z4738,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2235 75),Z6596,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3055,Z7543,Z3055,Z3055⟩⟩,⟨⟨Z679,Z5056,Z679,Z679⟩,⟨(R u96 Z1643 96),Z5811,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3617,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1019,Z5339,Z1019,Z1019⟩,⟨Z1911,Z6074,Z1911,Z1911⟩,⟨Z2673,(R (R Z7111 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3842,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5505,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6428,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2953,(R Z7450 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R u75 Z547 75),Z4784,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u89 Z1504 89),Z5713,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),Z6668,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z5104,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5835,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2429 112),Z6861,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,(R (R Z7670 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z188,Z3656,Z188,Z188⟩,⟨Z1041,Z5386,Z1041,Z1041⟩,⟨Z1959,(R (R Z6124 u21 21) u85 85),Z1959,Z1959⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7141,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5550,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2130 u121 121),(R (R Z6466 u21 21) u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2993 u121 121),Z7492,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4865,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1549 96),Z5747,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,(R Z6738 u98 98),Z2328,Z2328⟩,⟨(R Z3153 u121 121),(R Z7596 u98 98),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5179,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z5865,Z1797,Z1797⟩,⟨(R u112 Z2475 112),Z6955,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3386,(R Z7739 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z263,Z3719,Z263,Z263⟩,⟨(R Z1172 u21 21),Z5422,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2004,Z6168,Z2004,Z2004⟩,⟨Z2823,Z7170,Z2823,Z2823⟩⟩,⟨⟨Z382,Z4416,Z382,Z382⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5579,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2189,(R Z6534 u98 98),Z2189,Z2189⟩,⟨(R Z3020 u51 51),(R (R Z7511 u21 21) u85 85),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z642 u5 5),Z4926,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u96 Z1599 96),Z5784,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6797,Z2344,Z2344⟩,⟨Z3222,Z7615,Z3222,Z3222⟩⟩,⟨⟨(R Z931 u81 81),Z5230,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1831,Z5959,Z1831,Z1831⟩,⟨(R u113 Z2511 113),Z7003,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7784,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35088 ok35088)
