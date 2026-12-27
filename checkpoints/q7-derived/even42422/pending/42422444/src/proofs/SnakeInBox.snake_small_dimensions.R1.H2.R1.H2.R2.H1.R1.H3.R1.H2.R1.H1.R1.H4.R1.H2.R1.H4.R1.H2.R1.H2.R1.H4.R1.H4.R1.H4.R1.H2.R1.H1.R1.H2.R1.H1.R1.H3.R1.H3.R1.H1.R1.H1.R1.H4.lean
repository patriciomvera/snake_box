import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s17133 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 141301337981010) (lf 90119) (lf 90119)) (node (lf 8120639543) (lf 111058459639844) (lf 8120639543) (lf 8120639543)) (lf 909383) (lf 8043555121041219354652)) (node (node (lf 112710479093893) (lf 909801898902110216) (lf 112710479093893) (lf 112710479093893)) (node (lf 46734412161093) (lf 1126008766681628722) (lf 46734412161093) (lf 46734412161093)) (lf 68727329366109) (lf 7379508373079091216430)) (node (node (lf 5972893719) (lf 909805195020877838) (lf 5972893719) (lf 5972893719)) (lf 999913480378695822) (lf 3424553) (lf 9372081016405773746266)) (node (node (lf 1319057) (lf 7748542320551616135190) (lf 1319057) (lf 1319057)) (lf 5973401673) (lf 3219847) (lf 10805477412))) (node (node (node (lf 22541666164743) (lf 76974940848136) (lf 22541666164743) (lf 22541666164743)) (node (lf 137451705696443) (lf 950322) (lf 137451705696443) (lf 137451705696443)) (lf 8523751535) (lf 9297996768450533867548)) (node (node (lf 113811198828687) (lf 909804095509135372) (lf 113811198828687) (lf 113811198828687)) (node (lf 14362984647) (lf 1107996566926999620) (lf 14362984647) (lf 14362984647)) (lf 1056889) (lf 7822347327737772490804)) (node (node (lf 50031738740763) (lf 909805197436993550) (lf 50031738740763) (lf 50031738740763)) (lf 185823237144659) (lf 3178821) (lf 141296371925000)) (node (node (lf 1417261) (lf 108861986488346) (lf 1417261) (lf 1417261)) (lf 67626072694859) (lf 7822122127965194256400) (lf 14094180434))) (node (node (node (lf 900812294652502148) (lf 675614718681071624) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228341791) (lf 135253218738246) (lf 4228341791) (lf 4228341791)) (lf 2023543) (lf 8043618172535514284062)) (node (node (lf 10403111059) (lf 76973599473676) (lf 10403111059) (lf 10403111059)) (node (lf 1486237360290619402) (lf 9076743951245441122378) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3547567) (lf 9371846811632964010042)) (node (node (lf 1286173) (lf 693636813771980822) (lf 1286173) (lf 1286173)) (lf 7852433477) (lf 3162451) (lf 88520216379406)) (node (node (lf 7583703057) (lf 945840591391571994) (lf 7583703057) (lf 7583703057)) (lf 1126020317460381850) (lf 7526983234382605828120) (lf 115459526115378))) (node (node (node (lf 1155085) (lf 9127706632) (lf 1155085) (lf 1155085)) (node (lf 96718788214909369626001440) (lf 16509747310) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16712130777) (lf 6862999537914772619308)) (node (node (lf 30238247673863) (lf 891790796242845710) (lf 30238247673863) (lf 30238247673863)) (lf 13758972044) (lf 3227927) (lf 8855365009061525962828)) (node (node (lf 87421577519247) (lf 10067279894) (lf 87421577519247) (lf 87421577519247)) (lf 119311441649815) (lf 3285391) (lf 141297311449110)) (node (node (lf 12617973941) (lf 111055640870948) (lf 12617973941) (lf 12617973941)) (lf 14967038111) (lf 6346391615862070296604) (lf 945864784204152902)))) (node (node (node (node (lf 1204363) (lf 17247879276) (lf 1204363) (lf 1204363)) (node (lf 8120639513) (lf 115456103563300) (lf 8120639513) (lf 8120639513)) (lf 2039977) (lf 7822230220953321111580)) (node (node (lf 7527046286980976582794) (lf 74774576218120) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 178126521466949) (lf 1126010965704917042) (lf 178126521466949) (lf 178126521466949)) (lf 140754468946108) (lf 9371783754641110941742)) (node (node (lf 972865490711134344) (lf 1107963581577969678) (lf 972865490711134344) (lf 972865490711134344)) (lf 5436416017) (lf 3162419) (lf 9372081032898448162936)) (node (node (lf 160532187676709) (lf 945838392905187350) (lf 160532187676709) (lf 160532187676709)) (lf 5973286937) (lf 3391869) (lf 409633))) (node (node (node (lf 40134926082057) (lf 639585916293333000) (lf 40134926082057) (lf 40134926082057)) (node (lf 137451705688218) (lf 13556596804) (lf 137451705688218) (lf 137451705688218)) (lf 62129856700463) (lf 8855419025868775440412)) (node (node (lf 927837191354310794) (lf 9395798028) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12101460473106039095304) (lf 7785529412) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 2105593) (lf 8855392017465150701620)) (node (node (lf 87421711769747) (lf 945833994858676238) (lf 87421711769747) (lf 87421711769747)) (lf 118211795902611) (lf 3293509) (lf 17248124940)) (node (node (lf 11812577420) (lf 10335666202) (lf 11812577420) (lf 11812577420)) (lf 122610245066955) (lf 7822230214356251344912) (lf 901153))) (node (node (node (lf 1812045835) (lf 693629116787933192) (lf 1812045835) (lf 1812045835)) (node (lf 8523341855) (lf 13556891722) (lf 8523341855) (lf 8523341855)) (lf 8121147479) (lf 9371783745845017919518)) (node (node (lf 3557007385) (lf 675618013994729486) (lf 3557007385) (lf 3557007385)) (node (lf 113263389532298) (lf 115456506429522) (lf 113263389532298) (lf 113263389532298)) (lf 3211535) (lf 8855364999165921312826)) (node (node (lf 85837127663781805736280076) (lf 909809593067274262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1745106) (lf 3293523) (lf 88520216444942)) (node (node (lf 11879686289) (lf 409636) (lf 11879686289) (lf 11879686289)) (lf 8389369885) (lf 6862999526919656341528) (lf 10805477426))) (node (node (node (lf 24740957921293) (lf 74771354501128) (lf 24740957921293) (lf 24740957921293)) (node (lf 2105535) (lf 137455463252086) (lf 2105535) (lf 2105535)) (lf 69827377979451) (lf 7822257251347178405932)) (node (node (lf 10256632915856673923078) (lf 1107963581577854990) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 43435743043599) (lf 3424537) (lf 9298239989218691383372)) (node (node (lf 8191075032088930599054) (lf 891795194289471510) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 135804116164807) (lf 3178869) (lf 17248239642)) (node (node (lf 12617973941) (lf 7785037860) (lf 12617973941) (lf 12617973941)) (lf 106390194915959185433296928) (lf 7379409283991684235292) (lf 141300532674630)))) (node (node (node (node (lf 1006706695) (lf 141304022384748) (lf 1006706695) (lf 1006706695)) (node (lf 12416524441) (lf 7785529380) (lf 12416524441) (lf 12416524441)) (lf 16711753897) (lf 8043600157037493141532)) (node (node (lf 17043571204107) (lf 78074720927756) (lf 17043571204107) (lf 17043571204107)) (node (lf 4899528711) (lf 1126015363751493682) (lf 4899528711) (lf 4899528711)) (lf 115457138711701987074490430) (lf 7896044232040197341236)) (node (node (lf 17044376608779) (lf 78073110757390) (lf 17044376608779) (lf 17044376608779)) (lf 16174948559) (lf 3326259) (lf 10805641224)) (node (node (lf 1491118) (lf 84666959036442) (lf 1491118) (lf 1491118)) (lf 16711885015) (lf 3383707) (lf 1318980))) (node (node (node (lf 92919001325701) (lf 639585921125171208) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009373) (lf 950340) (lf 4094009373) (lf 4094009373)) (lf 62129856946257) (lf 9372080982320913285148)) (node (node (lf 82209907429036952849072136) (lf 9396142092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 119310502125705) (lf 909835983762571334) (lf 119310502125705) (lf 119310502125705)) (lf 3227907) (lf 9298239976024551850036)) (node (node (lf 102814874558603) (lf 78073111101454) (lf 102814874558603) (lf 102814874558603)) (lf 981902380739747986) (lf 3457353) (lf 10805690382)) (node (node (lf 1433647) (lf 945840589646479386) (lf 1433647) (lf 1433647)) (lf 122610245001371) (lf 5829873772398985314328) (lf 1319028))) (node (node (node (lf 5033385995) (lf 909801896485879816) (lf 5033385995) (lf 5033385995)) (node (lf 17114325179) (lf 14093762642) (lf 17114325179) (lf 17114325179)) (lf 136905775308983) (lf 9371927861033094037534)) (node (node (lf 151736094523416) (lf 675618016679084046) (lf 151736094523416) (lf 151736094523416)) (node (lf 59928551710789) (lf 135247850012782) (lf 59928551710789) (lf 59928551710789)) (lf 3490065) (lf 8855392020763685584954)) (node (node (lf 103364831715468) (lf 82471157006358) (lf 103364831715468) (lf 103364831715468)) (lf 65426781003847) (lf 3375457) (lf 10066599958)) (node (node (lf 168228903354419) (lf 14093533220) (lf 168228903354419) (lf 168228903354419)) (lf 6376087583) (lf 9150395792063801491480) (lf 111061479538756))) (node (node (node (lf 9887797121271134789642) (lf 1107960283043086344) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 2105533) (lf 7248314418) (lf 2105533) (lf 2105533)) (lf 1702429936633724986) (lf 9297996777246626889772)) (node (node (lf 87421443301523) (lf 111060204470286) (lf 87421443301523) (lf 87421443301523)) (lf 114912858267791) (lf 3391773) (lf 8855392031758801862734)) (node (node (lf 1318945) (lf 82470754467862) (lf 1318945) (lf 1318945)) (lf 135804653068439) (lf 3252619) (lf 1318948)) (node (node (lf 12416639127) (lf 7382532132) (lf 12416639127) (lf 12416639127)) (lf 1826977) (lf 9150296715071022415900) (lf 141300801044554)))) (node (node (node (node (lf 4764852231) (lf 135250735710324) (lf 4764852231) (lf 4764852231)) (node (lf 67623924949019) (lf 13556596786) (lf 67623924949019) (lf 67623924949019)) (lf 62129722466349) (lf 7896044218846057807900)) (node (node (lf 81605370723245044522893318) (lf 84671790792716) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12027664488512367419398) (lf 1107994367903711300) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1153061708849987774) (lf 9298059832039456702516)) (node (node (lf 50029725442059) (lf 7748524301755060109326) (lf 50029725442059) (lf 50029725442059)) (lf 14027399313) (lf 3440961) (lf 891801246032773128)) (node (node (lf 1450153) (lf 84670180261914) (lf 1450153) (lf 1450153)) (lf 14564270233) (lf 7526956208386795044880) (lf 17248600134))) (node (node (node (lf 110512261243017) (lf 675614714251886600) (lf 110512261243017) (lf 110512261243017)) (node (lf 16980091061) (lf 115462009143366) (lf 16980091061) (lf 16980091061)) (lf 68727597867061) (lf 7822230222052832739358)) (node (node (lf 6493974569610265067656) (lf 945832893065084940) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 972891882211819656) (lf 108859436679238) (lf 972891882211819656) (lf 972891882211819656)) (lf 3326211) (lf 9298077847537477845046)) (node (node (lf 8043618172539944263826) (lf 693636809342795798) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1744981) (lf 3244363) (lf 891801246435426318)) (node (node (lf 3288703017) (lf 945840589646626842) (lf 3288703017) (lf 3288703017)) (lf 138003407790235) (lf 7526974227183351070744) (lf 17249026170))) (node (node (node (lf 10403045515) (lf 108860778528776) (lf 10403045515) (lf 10403045515)) (node (lf 12819226783) (lf 901228) (lf 12819226783) (lf 12819226783)) (lf 139654554370230) (lf 8043618178033072422952)) (node (node (lf 1237015) (lf 693632412504244238) (lf 1237015) (lf 1237015)) (lf 59928551661581) (lf 3293461) (lf 9371927876426256826426)) (node (node (lf 34636696870927) (lf 111060741341206) (lf 34636696870927) (lf 34636696870927)) (lf 103367511432038939215052822) (lf 3539297) (lf 88520752922646)) (node (node (lf 64324987412517) (lf 16509747236) (lf 64324987412517) (lf 64324987412517)) (lf 17114587355) (lf 8855274908481676066840) (lf 10805477444))) (node (node (node (lf 86321394720901) (lf 1107960283043233800) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450145) (lf 909835981346619442) (lf 1450145) (lf 1450145)) (lf 138555311210682) (lf 9150503889449974857772)) (node (node (lf 963870386419851410) (lf 135249460641806) (lf 963870386419851410) (lf 963870386419851410)) (lf 122609439662223) (lf 3227941) (lf 9298239993616737894484)) (node (node (lf 270353) (lf 82470620397590) (lf 270353) (lf 270353)) (lf 9076798002144061571222) (lf 3473785) (lf 111061479538724)) (node (node (lf 16577388695) (lf 108859033698340) (lf 16577388695) (lf 16577388695)) (lf 2105553) (lf 7379454319987958022172) (lf 1157562556744679498))))) (node (node (node (node (node (lf 17314168838) (lf 1108000967859552338) (lf 17314168838) (lf 17314168838)) (node (lf 8120639541) (lf 1107996566926999588) (lf 8120639541) (lf 8120639541)) (lf 974919) (lf 6862972507520915324956)) (node (node (lf 6346382602072256233604) (lf 945830695921139720) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1459212463857270853) (lf 111057922768946) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 68727329366077) (lf 7822230230848925761582)) (node (node (lf 84628054252200188107210760) (lf 78072573739022) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 5436448841) (lf 3457321) (lf 9298276037806919712880)) (node (node (lf 1315079681447624741) (lf 909809595483504662) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 8120901719) (lf 3244411) (lf 17247928356))) (node (node (node (lf 40133852209159) (lf 630578717978099720) (lf 40133852209159) (lf 40133852209159)) (node (lf 1126004373065261210) (lf 16509747250) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 7584210991) (lf 9371783744745506291740)) (node (node (lf 783713206245908618) (lf 945832893064970252) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1646665) (lf 1126010965704917060) (lf 1646665) (lf 1646665)) (lf 1056881) (lf 9298086853637220974644)) (node (node (lf 10404368998033204142090) (lf 909805197839646734) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 185823505580115) (lf 3195205) (lf 1125988426656464904)) (node (node (lf 59926403915789) (lf 111061009776666) (lf 59926403915789) (lf 59926403915789)) (lf 50033349713947) (lf 8043483056850111528976) (lf 17248698450))) (node (node (node (lf 900812294652559497) (lf 9076473698983914684424) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8523341883) (lf 137452242026566) (lf 8523341883) (lf 8523341883)) (lf 8523817079) (lf 8855274911780210950174)) (node (node (lf 14161207443) (lf 675618011847245838) (lf 14161207443) (lf 14161207443)) (node (lf 120410416455883) (lf 9224317903835385970762) (lf 120410416455883) (lf 120410416455883)) (lf 3178761) (lf 8043699252721969889338)) (node (node (lf 1946378253) (lf 10066624534) (lf 1946378253) (lf 1946378253)) (lf 14497259730) (lf 3195219) (lf 78073983500302)) (node (node (lf 11879702697) (lf 945840591928442906) (lf 11879702697) (lf 11879702697)) (lf 6241869901) (lf 7822131139562495524888) (lf 141301337702450))) (node (node (node (lf 24740957888523) (lf 9127755784) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564861) (lf 16778215534) (lf 1564861) (lf 1564861)) (lf 1153058410315055288) (lf 7822230229749414133804)) (node (node (lf 47832447000599) (lf 78072573624334) (lf 47832447000599) (lf 47832447000599)) (lf 13960323212) (lf 3277079) (lf 9298086866831360507980)) (node (node (lf 105014032031887) (lf 135249997512726) (lf 105014032031887) (lf 105014032031887)) (lf 135804250415255) (lf 3482023) (lf 1157560354231730198)) (node (node (lf 12617973941) (lf 115454224252964) (lf 12617973941) (lf 12617973941)) (lf 17114587343) (lf 6641539521041959993372) (lf 141300532609094)))) (node (node (node (node (lf 9799024772) (lf 17247928428) (lf 9799024772) (lf 9799024772)) (node (lf 12416639145) (lf 115456506216484) (lf 12416639145) (lf 12416639145)) (lf 1646761) (lf 9297969746852769595420)) (node (node (lf 7527046286980775231620) (lf 1107960283043577864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1630279) (lf 115455969345586) (lf 1630279) (lf 1630279)) (lf 17181941948) (lf 9298077843139431333934)) (node (node (lf 972878685320454294) (lf 891790796243107854) (lf 972878685320454294) (lf 972878685320454294)) (lf 7583965201) (lf 3195187) (lf 725157614459142152)) (node (node (lf 12282355881) (lf 82471157596182) (lf 12282355881) (lf 12282355881)) (lf 8120901657) (lf 3416479) (lf 1318962))) (node (node (node (lf 9740061028098951421958) (lf 78074452492296) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4094124077) (lf 14093533252) (lf 4094124077) (lf 4094124077)) (lf 8523735119) (lf 9150566931048665137180)) (node (node (lf 1187857) (lf 108861046964236) (lf 1187857) (lf 1187857)) (node (lf 12101460473106039078920) (lf 135247849963588) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2105585) (lf 9150539922645040398388)) (node (node (lf 87421711769739) (lf 78072708431886) (lf 87421711769739) (lf 87421711769739)) (lf 120410819158163) (lf 3342661) (lf 725162012908371982)) (node (node (lf 103365905588364) (lf 10335715354) (lf 103365905588364) (lf 103365905588364)) (lf 138003676356819) (lf 8043618164838932889616) (lf 1319022))) (node (node (node (lf 5033271307) (lf 9127100424) (lf 5033271307) (lf 5033271307)) (node (lf 12819325111) (lf 13556940874) (lf 12819325111) (lf 12819325111)) (lf 8121147447) (lf 8043699237328807100446)) (node (node (lf 5704491033) (lf 7305586271203111387150) (lf 5704491033) (lf 5704491033)) (node (lf 119860459298954) (lf 115456506445906) (lf 119860459298954) (lf 119860459298954)) (lf 3244303) (lf 9298086856935755857978)) (node (node (lf 103914386186381) (lf 945838390623109142) (lf 103914386186381) (lf 103914386186381)) (lf 1769685) (lf 3342675) (lf 141296774578190)) (node (node (lf 16174686381) (lf 557092) (lf 16174686381) (lf 16174686381)) (lf 1826911) (lf 7379508360984463310872) (lf 17247928370))) (node (node (node (lf 42333143965709) (lf 891787497708077064) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548473) (lf 108856349327410) (lf 1548473) (lf 1548473)) (lf 68727731871803) (lf 8043618180232095678508)) (node (node (lf 10256777031044749778950) (lf 9529868302) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 61028197556239) (lf 3195163) (lf 9372026965513663807564)) (node (node (lf 8191210140627843104918) (lf 909809593067388950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 118211661586583) (lf 3277173) (lf 88521021358106)) (node (node (lf 1499191) (lf 108856349327396) (lf 1499191) (lf 1499191)) (lf 1827033) (lf 7526983236581629083676) (lf 1107994370789785670)))) (node (node (node (node (lf 1543577607) (lf 17247928430) (lf 1543577607) (lf 1543577607)) (node (lf 16711622809) (lf 137447141654564) (lf 16711622809) (lf 16711622809)) (lf 136355549610152) (lf 7379535384781250838556)) (node (node (lf 25840603766799) (lf 639588116256112652) (lf 25840603766799) (lf 25840603766799)) (node (lf 47834057990151) (lf 7785513010) (lf 47834057990151) (lf 47834057990151)) (lf 140204578889919) (lf 8855274923874838855732)) (node (node (lf 32437673631771) (lf 1107963581578117134) (lf 32437673631771) (lf 32437673631771)) (lf 14027448465) (lf 3522871) (lf 9127862280)) (node (node (lf 1384489) (lf 945840589646364698) (lf 1384489) (lf 1384489)) (lf 14564384921) (lf 3539327) (lf 2105412))) (node (node (node (lf 92919001391241) (lf 639585921662042120) (lf 92919001391241) (lf 92919001391241)) (node (lf 8389107741) (lf 16509747268) (lf 8389107741) (lf 8389107741)) (lf 13577380161132323012656) (lf 7527046288075924013086)) (node (node (lf 82209907429036952849055752) (lf 9396191244) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 13490512009) (lf 9076707920249398837318) (lf 13490512009) (lf 13490512009)) (lf 3260675) (lf 9372026952319524274228)) (node (node (lf 120407194820755) (lf 1107963581578510350) (lf 120407194820755) (lf 120407194820755)) (lf 117661972979858) (lf 3490121) (lf 88520215904270)) (node (node (lf 11879702671) (lf 84669643505690) (lf 11879702671) (lf 11879702671)) (lf 138003407855819) (lf 6641530511643681980440) (lf 2105460))) (node (node (node (lf 9597722763) (lf 74774172958728) (lf 9597722763) (lf 9597722763)) (node (lf 12819292335) (lf 14093811794) (lf 12819292335) (lf 12819292335)) (lf 139654621749462) (lf 9298239963929923944478)) (node (node (lf 151738242007064) (lf 675618017215954958) (lf 151738242007064) (lf 151738242007064)) (node (lf 42336231399437) (lf 137447141703790) (lf 42336231399437) (lf 42336231399437)) (lf 3522833) (lf 8855419042361449857082)) (node (node (lf 1302559) (lf 10066739222) (lf 1302559) (lf 1302559)) (lf 47834326425623) (lf 3440993) (lf 10805755926)) (node (node (lf 168229171789875) (lf 884772) (lf 168229171789875) (lf 168229171789875)) (lf 8523603999) (lf 9297969744653746339864) (lf 10805411908))) (node (node (node (lf 86321394720907) (lf 909801896486141960) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515697) (lf 7382532146) (lf 1515697) (lf 1515697)) (lf 139654890217690) (lf 9371783753541599313964)) (node (node (lf 819742003801809042) (lf 115458251046926) (lf 819742003801809042) (lf 819742003801809042)) (lf 122609439695047) (lf 3359007) (lf 9150666037728258162766)) (node (node (lf 270367) (lf 82471157121046) (lf 270367) (lf 270367)) (lf 135804116066455) (lf 3408249) (lf 2105380)) (node (node (lf 16577405111) (lf 7785185316) (lf 16577405111) (lf 16577405111)) (lf 1777873) (lf 9297870667660967264284) (lf 111061479882826)))) (node (node (node (node (lf 4764917767) (lf 141303753916532) (lf 4764917767) (lf 4764917767)) (node (lf 138001394393243) (lf 14093533234) (lf 138001394393243) (lf 138001394393243)) (lf 68726792233005) (lf 8043618171436002656284)) (node (node (lf 96217938927759) (lf 693631311784656908) (lf 96217938927759) (lf 96217938927759)) (node (lf 118211393167559) (lf 945866977925742660) (lf 118211393167559) (lf 118211393167559)) (lf 2105473) (lf 7822338320538517733428)) (node (node (lf 50031738724379) (lf 891790798793261070) (lf 50031738724379) (lf 50031738724379)) (lf 1728595) (lf 3506497) (lf 1157540562082611208)) (node (node (lf 12416524425) (lf 1107970178647621658) (lf 12416524425) (lf 12416524425)) (lf 16711884953) (lf 5829873768000938803216) (lf 13557309514))) (node (node (node (lf 756688309946753156) (lf 675614715459846152) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12684992669) (lf 13288439878) (lf 12684992669) (lf 12684992669)) (lf 66528305913909) (lf 7896017198347805163550)) (node (node (lf 7674638256168252850316) (lf 76973062111244) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1663051) (lf 1126008766682005574) (lf 1663051) (lf 1663051)) (lf 3350935) (lf 7600959380553625829434)) (node (node (lf 8043618172539944263818) (lf 693636810550755350) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 64327135158341) (lf 3293515) (lf 909815644944941070)) (node (node (lf 3288702993) (lf 84670180524058) (lf 3288702993) (lf 3288702993)) (lf 1126021967331868874) (lf 8043483061248158040088) (lf 10805084210))) (node (node (node (lf 13624270987) (lf 111059801817096) (lf 13624270987) (lf 13624270987)) (node (lf 17114325167) (lf 950380) (lf 17114325167) (lf 17114325167)) (lf 2039929) (lf 9372080988917983051816)) (node (node (lf 17044108140551) (lf 9529753614) (lf 17044108140551) (lf 17044108140551)) (lf 100344827939109294114947084) (lf 3326229) (lf 9298239979323086733370)) (node (node (lf 52228882915343) (lf 115458787917846) (lf 52228882915343) (lf 52228882915343)) (lf 119311441748167) (lf 3244397) (lf 82472029683734)) (node (node (lf 7852171315) (lf 16778215460) (lf 7852171315) (lf 7852171315)) (lf 14967070879) (lf 7822320290746845429784) (lf 17247928388))) (node (node (node (lf 95118293082253) (lf 1125974681821151240) (lf 95118293082253) (lf 95118293082253)) (node (lf 2105521) (lf 945864778902454322) (lf 2105521) (lf 2105521)) (lf 139654822838458) (lf 9371864818334892130348)) (node (node (lf 1253401) (lf 137448483930126) (lf 1253401) (lf 1253401)) (lf 999913480378728646) (lf 3260709) (lf 9372081013107238862932)) (node (node (lf 1319071) (lf 82470754615318) (lf 1319071) (lf 1319071)) (lf 9076770979996205891734) (lf 3506553) (lf 141301337702436)) (node (node (lf 1107989974287310998) (lf 108859436351524) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1712289) (lf 8043537106642709839900) (lf 141301337915474))))) (node (node (node (node (node (lf 1138821) (lf 1157560358258262098) (lf 1138821) (lf 1138821)) (node (lf 3825541145) (lf 1126010965704917028) (lf 3825541145) (lf 3825541145)) (lf 1974473) (lf 7379481341585722294300)) (node (node (lf 7526974222789667537028) (lf 74774173548552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 178125984563269) (lf 111058056986674) (lf 178125984563269) (lf 178125984563269)) (lf 114852675792889672121417788) (lf 7600896323561772761134)) (node (node (lf 119307280507017) (lf 78072707956750) (lf 119307280507017) (lf 119307280507017)) (lf 7583965261) (lf 3506473) (lf 9372063014101892137072)) (node (node (lf 160531650773029) (lf 9076707893861119770646) (lf 160531650773029) (lf 160531650773029)) (lf 5973401625) (lf 3309947) (lf 137449758998564))) (node (node (node (lf 22541666230281) (lf 630578721870413832) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004373065261210) (lf 16778215474) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 69826572574799) (lf 8043681221830785957916)) (node (node (lf 927828394321764490) (lf 76973196214284) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 44535120453701) (lf 115456103563332) (lf 44535120453701) (lf 44535120453701)) (lf 2105599) (lf 7896161325630509187124)) (node (node (lf 10404369013426366930954) (lf 9076707889463073259534) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 185823505596499) (lf 3227973) (lf 725157614727577612)) (node (node (lf 11068532865974057410572) (lf 115459056353306) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 67626072694811) (lf 6346391609265000529936) (lf 1319020))) (node (node (node (lf 1138699) (lf 84671522357256) (lf 1138699) (lf 1138699)) (node (lf 4228309023) (lf 115462277578826) (lf 4228309023) (lf 4228309023)) (lf 69827109511255) (lf 9150422816960100646942)) (node (node (lf 14161240211) (lf 82472901722126) (lf 14161240211) (lf 14161240211)) (node (lf 120410416439435) (lf 1126010965705195594) (lf 120410416439435) (lf 120410416439435)) (lf 3211529) (lf 8855355991966666555450)) (node (node (lf 4093878299) (lf 82466727821334) (lf 4093878299) (lf 4093878299)) (lf 14497259730) (lf 3227987) (lf 141296774512654)) (node (node (lf 11879702673) (lf 1107970178648227866) (lf 11879702673) (lf 11879702673)) (lf 8389369947) (lf 8043492068447412797464) (lf 17247862834))) (node (node (node (lf 42333143932939) (lf 135249057988616) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564849) (lf 16509747316) (lf 1564849) (lf 1564849)) (lf 2056315) (lf 7527109346167288709164)) (node (node (lf 30238650327047) (lf 78072707842062) (lf 30238650327047) (lf 30238650327047)) (lf 1695823) (lf 3293463) (lf 8855401037858544992332)) (node (node (lf 122606218076303) (lf 137449020801046) (lf 122606218076303) (lf 122606218076303)) (lf 122609976631495) (lf 3506545) (lf 88521021095962)) (node (node (lf 1507509) (lf 7248166948) (lf 1507509) (lf 1507509)) (lf 14966972575) (lf 6715326497336932417564) (lf 108862456578118)))) (node (node (node (node (lf 9463472261) (lf 141303753916524) (lf 9463472261) (lf 9463472261)) (node (lf 12416639129) (lf 7382859812) (lf 12416639129) (lf 12416639129)) (lf 16712081609) (lf 6863008536317934354460)) (node (node (lf 7527046286980976582788) (lf 1125974681821495304) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 5302198343) (lf 115456103563314) (lf 5302198343) (lf 5302198343)) (lf 69827243729007) (lf 9298239972726016966702)) (node (node (lf 972878685320454280) (lf 945833992576860174) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027448525) (lf 3277107) (lf 88519813136392)) (node (node (lf 1425576) (lf 10335059994) (lf 1425576) (lf 1425576)) (lf 14564384981) (lf 3441021) (lf 2105394))) (node (node (node (lf 9740205143287027277830) (lf 639585917232857096) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4094124061) (lf 884804) (lf 4094124061) (lf 4094124061)) (lf 8523735087) (lf 9298140883638609985564)) (node (node (lf 9346855575561) (lf 111060070252556) (lf 9346855575561) (lf 9346855575561)) (node (lf 14027399367) (lf 137447141654596) (lf 14027399367) (lf 14027399367)) (lf 3162371) (lf 9298113875234985246772)) (node (node (lf 102814874558611) (lf 78073111085070) (lf 102814874558611) (lf 102814874558611)) (lf 120410953375891) (lf 3162439) (lf 88520215789582)) (node (node (lf 12617883788) (lf 135250265948186) (lf 12617883788) (lf 12617883788)) (lf 122610245066907) (lf 7822320286348798918672) (lf 2105454))) (node (node (node (lf 1812062219) (lf 74770146426888) (lf 1812062219) (lf 1812062219)) (node (lf 12819325103) (lf 135253487173706) (lf 12819325103) (lf 12819325103)) (lf 140204444672215) (lf 9298077834343338311710)) (node (node (lf 5704687641) (lf 7453160223793056235534) (lf 5704687641) (lf 5704687641)) (node (lf 119860593516682) (lf 1108000964973805650) (lf 119860593516682) (lf 119860593516682)) (lf 3375377) (lf 9371873833230728282170)) (node (node (lf 103364831715482) (lf 82470620135446) (lf 103364831715482) (lf 103364831715482)) (lf 1761367) (lf 3359063) (lf 1107974028549603342)) (node (node (lf 11879653521) (lf 13288128548) (lf 11879653521) (lf 11879653521)) (lf 6376087639) (lf 7822230218754297856024) (lf 141304022384690))) (node (node (node (lf 42334217707533) (lf 945830694041829384) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548465) (lf 111055641018418) (lf 1548465) (lf 1548465)) (lf 69827243499579) (lf 8855274919476792344620)) (node (node (lf 10256777044238889312262) (lf 9530015758) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 114912858300615) (lf 3244315) (lf 9298276018015710412876)) (node (node (lf 8191210140627843104910) (lf 945838390623223830) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 135804116164759) (lf 3309941) (lf 891801247240732698)) (node (node (lf 65424633258007) (lf 111055641018404) (lf 65424633258007) (lf 65424633258007)) (lf 1827025) (lf 8043492070646436053020) (lf 1157562556476244038)))) (node (node (node (node (lf 4764803079) (lf 135250735710318) (lf 4764803079) (lf 4764803079)) (node (lf 1531963) (lf 557106) (lf 1531963) (lf 1531963)) (lf 68727060930637) (lf 7527109337371195686940)) (node (node (lf 43432789811215) (lf 7453124193896525578252) (lf 43432789811215) (lf 43432789811215)) (node (lf 5302181895) (lf 7785529394) (lf 5302181895) (lf 5302181895)) (lf 9445881521099733975230) (lf 9297996781644673400884)) (node (node (lf 50029859676187) (lf 1125977980356034574) (lf 50029859676187) (lf 50029859676187)) (lf 14027432137) (lf 3350935) (lf 17248092168)) (node (node (lf 1333096279248805896) (lf 84669643391002) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 14564368585) (lf 6641512492847125954576) (lf 13288128545))) (node (node (node (lf 110511187435657) (lf 675614713312362504) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685107357) (lf 16778215492) (lf 12685107357) (lf 12685107357)) (lf 140753663295664) (lf 6862999530218191224862)) (node (node (lf 79724190736521) (lf 135249326424076) (lf 79724190736521) (lf 79724190736521)) (node (lf 14027399305) (lf 9224281872839343685702) (lf 14027399305) (lf 14027399305)) (lf 3293443) (lf 9372080995515052818484)) (node (node (lf 6862900449933387776138) (lf 693636808403271702) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 119860996235410) (lf 3539273) (lf 88520216051726)) (node (node (lf 12819226767) (lf 84669777723418) (lf 12819226767) (lf 12819226767)) (lf 120410684874907) (lf 6862891440528599253016) (lf 17248993398))) (node (node (node (lf 10403029131) (lf 9127215112) (lf 10403029131) (lf 10403029131)) (node (lf 12819292319) (lf 135254024044626) (lf 12819292319) (lf 12819292319)) (lf 139654621749430) (lf 9372080983420424912926)) (node (node (lf 151738242203672) (lf 9076473702282449567758) (lf 151738242203672) (lf 151738242203672)) (node (lf 59928551710733) (lf 1126035154961088622) (lf 59928551710733) (lf 59928551710733)) (lf 3178773) (lf 9150566947541339553850)) (node (node (lf 17044242358287) (lf 10066886678) (lf 17044242358287) (lf 17044242358287)) (lf 65426781003799) (lf 3490145) (lf 88520752775190)) (node (node (lf 168229171806259) (lf 901156) (lf 168229171806259) (lf 168229171806259)) (lf 14967070935) (lf 7527091320773662916632) (lf 17247862852))) (node (node (node (lf 95118293049483) (lf 74774173220872) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515681) (lf 7785185330) (lf 1515681) (lf 1515681)) (lf 139654890217658) (lf 7600977387255553949740)) (node (node (lf 963857191877664914) (lf 9530359822) (lf 963857191877664914) (lf 963857191877664914)) (lf 113813078204559) (lf 3522847) (lf 9298239990318203011150)) (node (node (lf 270365) (lf 909809593067536406) (lf 270365) (lf 270365)) (lf 9076798002144061571270) (lf 3424633) (lf 10805084196)) (node (node (lf 12819292311) (lf 135247849619492) (lf 12819292311) (lf 12819292311)) (lf 2105561) (lf 9371657643955939688476) (lf 141300801110090)))) (node (node (node (node (lf 1122313) (lf 141304022384756) (lf 1122313) (lf 1122313)) (node (lf 138001528610971) (lf 884786) (lf 138001528610971) (lf 138001528610971)) (lf 1639378441600868396) (lf 8855274910680699322396)) (node (node (lf 113810124972175) (lf 9395535884) (lf 113810124972175) (lf 113810124972175)) (node (lf 13826064583) (lf 111058056986692) (lf 13826064583) (lf 13826064583)) (lf 1056895) (lf 8855355988668131672116)) (node (node (lf 32437673615371) (lf 891790799330131982) (lf 32437673615371) (lf 32437673615371)) (lf 50033618231379) (lf 3522881) (lf 141296371859464)) (node (node (lf 1515689) (lf 10335174682) (lf 1515689) (lf 1515689)) (lf 9150562459341049888920) (lf 6862891436130552741904) (lf 17248632906))) (node (node (node (lf 900803498022609028) (lf 7748308125674411048968) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16980091037) (lf 13288456262) (lf 16980091037) (lf 16980091037)) (lf 1675405039931916340) (lf 8043591150937750011934)) (node (node (lf 7674638256168252850312) (lf 76973196476428) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1486230763086635018) (lf 945866979804856394) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3449251) (lf 8043681238323460374586)) (node (node (lf 8043618171440365453450) (lf 7453178242589612261398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5704933445) (lf 3342667) (lf 945844441963970574)) (node (node (lf 3288670225) (lf 1107970178647883802) (lf 3288670225) (lf 3288670225)) (lf 1126021967331868826) (lf 6641539518842936737816) (lf 108862456250418))) (node (node (node (lf 13624369291) (lf 115457848393736) (lf 13624369291) (lf 13624369291)) (node (lf 17114325151) (lf 16509747308) (lf 17114325151) (lf 17114325151)) (lf 13872528070710259286072) (lf 8855220876281263800364)) (node (node (lf 30238650343447) (lf 78068681310222) (lf 30238650343447) (lf 30238650343447)) (lf 114912724082829) (lf 3162391) (lf 9372080998813587701818)) (node (node (lf 52231030431771) (lf 10067214358) (lf 52231030431771) (lf 52231030431771)) (lf 135804250415315) (lf 3309933) (lf 88520753250326)) (node (node (lf 7852171301) (lf 4563812388) (lf 7852171301) (lf 7852171301)) (lf 14967038159) (lf 9298077831044803428376) (lf 141303753916484))) (node (node (node (lf 112710479126669) (lf 891787500258377736) (lf 112710479126669) (lf 112710479126669)) (node (lf 2105505) (lf 108858899480626) (lf 2105505) (lf 2105505)) (lf 2072701) (lf 9298140892434703007788)) (node (node (lf 1677910025) (lf 78069889384462) (lf 1677910025) (lf 1677910025)) (lf 8191291231262545068174) (lf 3309861) (lf 9298239994716249522262)) (node (node (lf 1319069) (lf 82471157268502) (lf 1319069) (lf 1319069)) (lf 9076798001593970114710) (lf 3539321) (lf 17247862820)) (node (node (lf 3825655849) (lf 1126008766681628708) (lf 3825655849) (lf 3825655849)) (lf 1153043564894748832) (lf 6862963500321660567580) (lf 115459526344786))))) (node (node (node (node (node (lf 1204357) (lf 1157562557281550418) (lf 1204357) (lf 1204357)) (node (lf 8120639529) (lf 115455969345572) (lf 8120639529) (lf 8120639529)) (lf 2040009) (lf 7379508363183486566428)) (node (node (lf 7527046280383705464964) (lf 74774576201736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 178126521434181) (lf 1107996566926999602) (lf 178126521434181) (lf 178126521434181)) (lf 17181942010) (lf 8855274920576303972398)) (node (node (lf 828750302635278472) (lf 78073110609934) (lf 828750302635278472) (lf 828750302635278472)) (lf 7583965257) (lf 3391789) (lf 9372081028500401651824)) (node (node (lf 160532187643941) (lf 945838392368316438) (lf 160532187643941) (lf 160532187643941)) (lf 8120901705) (lf 3342715) (lf 141304022384676))) (node (node (node (lf 40133852274697) (lf 5682236760618164142088) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451571470490) (lf 13288128580) (lf 137451571470490) (lf 137451571470490)) (lf 69826572574767) (lf 8043699236229295472668)) (node (node (lf 927837190414786698) (lf 9395650572) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 40136939708425) (lf 7785513028) (lf 40136939708425) (lf 40136939708425)) (lf 2105597) (lf 8043735278220454035508)) (node (node (lf 10404369013426501148682) (lf 945833994456023054) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 120410953392339) (lf 3260741) (lf 10805673996)) (node (node (lf 12617908397) (lf 10335649818) (lf 12617908397) (lf 12617908397)) (lf 67626072629275) (lf 7526983229984559317008) (lf 2105452))) (node (node (node (lf 1006739467) (lf 7453178234893030866952) (lf 1006739467) (lf 1006739467)) (node (lf 4228243487) (lf 13556875338) (lf 4228243487) (lf 4228243487)) (lf 69827109511223) (lf 9297996769550045495326)) (node (node (lf 115459056910483) (lf 675618012786769934) (lf 115459056910483) (lf 115459056910483)) (node (lf 981897982156300426) (lf 1126010965705261130) (lf 981897982156300426) (lf 981897982156300426)) (lf 3244301) (lf 9298077849736501100602)) (node (node (lf 6241361947) (lf 82467935780886) (lf 6241361947) (lf 6241361947)) (lf 14497259730) (lf 3277139) (lf 88520216395790)) (node (node (lf 16174686383) (lf 1125984577426145306) (lf 16174686383) (lf 16174686383)) (lf 6241755165) (lf 7527046284777389129752) (lf 10805428274))) (node (node (node (lf 42334217674763) (lf 137448081276936) (lf 42334217674763) (lf 42334217674763)) (node (lf 1564833) (lf 16778215540) (lf 1564833) (lf 1564833)) (lf 69827377979483) (lf 7600896322462261133356)) (node (node (lf 47832447049751) (lf 78073110495246) (lf 47832447049751) (lf 47832447049751)) (lf 61028197556295) (lf 3408153) (lf 9150666036628746534988)) (node (node (lf 7010483411371519295630) (lf 82467935895574) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 135804653068499) (lf 3539313) (lf 10805788698)) (node (node (lf 1540277) (lf 7382384676) (lf 1540277) (lf 1540277)) (lf 17114587295) (lf 6862900449926877265948) (lf 108862456627270)))) (node (node (node (node (lf 9396355205) (lf 137449758998636) (lf 9396355205) (lf 9396355205)) (node (lf 16711622839) (lf 7785512996) (lf 16711622839) (lf 16711622839)) (lf 16712081577) (lf 7379517370382741323804)) (node (node (lf 1171471) (lf 5682236762817187397644) (lf 1171471) (lf 1171471)) (node (lf 5839069255) (lf 115456506216498) (lf 5839069255) (lf 5839069255)) (lf 115457138711704186634616894) (lf 7822257255745224917044)) (node (node (lf 1269787) (lf 78072573886478) (lf 1269787) (lf 1269787)) (lf 14027448521) (lf 3309875) (lf 9127075848)) (node (node (lf 1491112) (lf 84665751076890) (lf 1491112) (lf 1491112)) (lf 14564384969) (lf 3359103) (lf 557089))) (node (node (node (lf 110510650499205) (lf 639585918440816648) (lf 110510650499205) (lf 110510650499205)) (node (lf 8389107771) (lf 901188) (lf 8389107771) (lf 8389107771)) (lf 69826438094895) (lf 9371927859933582409756)) (node (node (lf 82209907429036952849072140) (lf 115458116829196) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 14564270279) (lf 135247850012740) (lf 14564270279) (lf 14564270279)) (lf 3195139) (lf 9371900851529957670964)) (node (node (lf 120407060603027) (lf 1107963581578444814) (lf 120407060603027) (lf 120407060603027)) (lf 119861130461395) (lf 3342663) (lf 9529729038)) (node (node (lf 103365905588364) (lf 84666959151130) (lf 103365905588364) (lf 103365905588364)) (lf 138003676356811) (lf 9372080975723843518480) (lf 950305))) (node (node (node (lf 5033287691) (lf 74771354386440) (lf 5033287691) (lf 5033287691)) (node (lf 12819325087) (lf 14093746258) (lf 12819325087) (lf 12819325087)) (lf 140204444672183) (lf 9298140884738121613342)) (node (node (lf 5704687645) (lf 7748308128972945932302) (lf 5704687645) (lf 5704687645)) (node (lf 1679437) (lf 7785529452) (lf 1679437) (lf 1679437)) (lf 3440913) (lf 8043735281518988918842)) (node (node (lf 846764701413228684) (lf 82470754353174) (lf 846764701413228684) (lf 846764701413228684)) (lf 48934106587207) (lf 3318163) (lf 88520752660502)) (node (node (lf 1378133375436881971) (lf 13556596772) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 8523604059) (lf 7896017195049270280216) (lf 108862456250436))) (node (node (node (lf 42334217805837) (lf 74774173073416) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548449) (lf 115454224400434) (lf 1548449) (lf 1548449)) (lf 1702428837122097210) (lf 9150422824656682041388)) (node (node (lf 10256777044239291965446) (lf 108861181181966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 114912858300559) (lf 3277083) (lf 9372081008709192351820)) (node (node (lf 8191210140627843072142) (lf 82470620250134) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 135804653068487) (lf 3342709) (lf 1157562553523453978)) (node (node (lf 11437512784544570728470) (lf 115454224400420) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 2105567) (lf 8855148809891132719132) (lf 1157540566511796298)))) (node (node (node (node (lf 1543626759) (lf 141304022384750) (lf 1543626759) (lf 1543626759)) (node (lf 67624193450035) (lf 13288128562) (lf 67624193450035) (lf 67624193450035)) (lf 68727060930605) (lf 7822257242551085383708)) (node (node (lf 81605370723245044590043142) (lf 82472767504396) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 5839052807) (lf 135247849963570) (lf 5839052807) (lf 5839052807)) (lf 1153061709118423230) (lf 7822320306140008218676)) (node (node (lf 32437539397643) (lf 7453376396575170412558) (lf 32437539397643) (lf 32437539397643)) (lf 14027432081) (lf 3408193) (lf 88519813398536)) (node (node (lf 11879653513) (lf 84669777608730) (lf 11879653513) (lf 11879653513)) (lf 14564368537) (lf 7379382255796850196496) (lf 13288874054))) (node (node (node (lf 110512261177481) (lf 82472499068936) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091067) (lf 111063962566726) (lf 16980091067) (lf 16980091067)) (lf 68727597867093) (lf 7379508364282998194206)) (node (node (lf 114908697059465) (lf 891789696731332620) (lf 114908697059465) (lf 114908697059465)) (node (lf 14564270217) (lf 1126008766681940038) (lf 14564270217) (lf 14564270217)) (lf 3318163) (lf 8043618185729653817398)) (node (node (lf 8043492070650799079562) (lf 84672461881366) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 119861130453138) (lf 3162443) (lf 141296774184974)) (node (node (lf 104465417232526) (lf 84670180376602) (lf 104465417232526) (lf 104465417232526)) (lf 138003407855771) (lf 7379400274593406222360) (lf 16778535034))) (node (node (node (lf 13624254603) (lf 9127362568) (lf 13624254603) (lf 13624254603)) (node (lf 17114325175) (lf 137453047332946) (lf 17114325175) (lf 17114325175)) (lf 136356019486902) (lf 7379508369780556333096)) (node (node (lf 151738242203676) (lf 84671925010446) (lf 151738242203676) (lf 151738242203676)) (lf 59928820162629) (lf 3277077) (lf 9298140900131284402234)) (node (node (lf 34636696870935) (lf 108861718052886) (lf 34636696870935) (lf 34636696870935)) (lf 65426780905495) (lf 3514795) (lf 82467935756310)) (node (node (lf 3557187621) (lf 950308) (lf 3557187621) (lf 3557187621)) (lf 14967070927) (lf 8043618169236979400728) (lf 17247879236))) (node (node (node (lf 112710479093899) (lf 74774575874056) (lf 112710479093899) (lf 112710479093899)) (node (lf 2105529) (lf 135247849619506) (lf 2105529) (lf 2105529)) (lf 1144052860663316666) (lf 8855355984270085161004)) (node (node (lf 963870386419859607) (lf 9530408974) (lf 963870386419859607) (lf 963870386419859607)) (lf 122609439694991) (lf 3178789) (lf 9372081009808703979598)) (node (node (lf 270361) (lf 945838390623371286) (lf 270361) (lf 270361)) (lf 8191327264458147414166) (lf 3449251) (lf 108862456250404)) (node (node (lf 16577454263) (lf 108858899480612) (lf 16577454263) (lf 16577454263)) (lf 1777825) (lf 6862945485923151052828) (lf 1157560357721391178)))) (node (node (node (node (lf 13745036271623) (lf 1157562559697469558) (lf 13745036271623) (lf 13745036271623)) (node (lf 104466222637210) (lf 901170) (lf 104466222637210) (lf 104466222637210)) (lf 1639378441399271468) (lf 9150422815860589019164)) (node (node (lf 113811198713999) (lf 76969169682444) (lf 113811198713999) (lf 113811198713999)) (node (lf 14362935495) (lf 111058459639876) (lf 14362935495) (lf 14362935495)) (lf 1056893) (lf 9371864822732938641460)) (node (node (lf 50029859659787) (lf 9076689875064563744782) (lf 50029859659787) (lf 50029859659787)) (lf 1522266157846528083) (lf 3547567) (lf 88519813791752)) (node (node (lf 1384585) (lf 10335322138) (lf 1384585) (lf 1384585)) (lf 1794139) (lf 7379400270195359711248) (lf 14093533217))) (node (node (node (lf 900812294115631236) (lf 675614718278418440) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4228341815) (lf 13288505414) (lf 4228341815) (lf 4228341815)) (lf 1675407238955171892) (lf 7527091324072197799966)) (node (node (lf 7674638256168252833928) (lf 945832894944395276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1486237360156401674) (lf 945866980207509578) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 3514795) (lf 8855337977568157040698)) (node (node (lf 8043618172539877081226) (lf 693636813235109910) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 7852433491) (lf 3457357) (lf 78072573599758)) (node (node (lf 7583703081) (lf 7748542322750639390746) (lf 7583703081) (lf 7583703081)) (lf 1126021967331803290) (lf 6862900447727854010392) (lf 141300800766002))) (node (node (node (lf 909811796654784651) (lf 9127690248) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 516145) (lf 950382) (lf 516145) (lf 516145)) (lf 13872528070710125068344) (lf 9297942734051098345516)) (node (node (lf 47830836387863) (lf 78069889269774) (lf 47830836387863) (lf 47830836387863)) (lf 13960323274) (lf 3211543) (lf 9372081006510169096264)) (node (node (lf 86441664369572614550798350) (lf 10067230742) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 135804250415303) (lf 3342701) (lf 88520753315862)) (node (node (lf 12617973941) (lf 108856349179940) (lf 12617973941) (lf 12617973941)) (lf 17114587351) (lf 9372080980121890029592) (lf 137449758998596))) (node (node (node (lf 95118293049477) (lf 7748542312855034740744) (lf 95118293049477) (lf 95118293049477)) (node (lf 9445588753034933305504) (lf 108859436351538) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727732084845) (lf 9372080991117006307372)) (node (node (lf 3825410071) (lf 891790796242960398) (lf 3825410071) (lf 3825410071)) (lf 999913480378728590) (lf 3326245) (lf 9372081014206750490710)) (node (node (lf 1319065) (lf 7453376400973216923670) (lf 1319065) (lf 1319065)) (lf 1777753) (lf 3187075) (lf 17247879204)) (node (node (lf 3825655833) (lf 945866977925742628) (lf 3825655833) (lf 3825655833)) (lf 974959) (lf 7822194192156302082076) (lf 115459526393938))))))
set_option maxRecDepth 524288 in
private def p17133 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x98428c85770a01134613083e90aaa1472266c2610a3e1472265c161014912ce02980b5010d126e0608161162911ae25388170efe20243eb881308fe0d040ee86ac886711c42c2853a885f12cc0014429894e129423a4305894e1294182418383b2060a040c04d01010e1e1da82cc860f129c25283b308e50c161dc8472855712ac25386b308ce1bd213ec4150cf5081e0288203874e0b020dfcb29163502b605684ab094a1b2421386cc82a311b42358034829b119c338412d8cd611a433e40ad885e10a435940958cf612ac25386e1084a19d420b86e28103055400b80990006197c265407f847a122203ec31507f901ee251843280ef05f40a840758466121201ac07d00ee00d4029808f094e1294359827d04e201d400e80b5001616bc03d817903820c2c0588631099a05340968513025e164408786dd0caa1c04279824107a2057a03ac27704e2129425383f506961bec254870900fe10ec03a407f894a129c13e827707ea04342ef834b0df601dc1388721019603f431887610e0a053203bc00d00ed01f625384a5163618c403dc4a7094a0fd413b827106961bec067807583c61ad201ac0350f1a1d2a01ac03500ea0acc03bc4a7094a09f41fa827704e207a4086834b0d6a177c06686fa80eb01d435984a7094a1b7c18384a90e120e1c01a828b055214cc2ab857b093609dc13881e90f1a080c35a4075894e129436f827d07f209ec00e80bd0b5e02b425284a704fa09dc1fa810d0bbe12a438486b3004e01f45928720806b129c252827d07ea09dc01a8075021a01ec2ef4075806a1294253807500ee18c203ec38b061607040bc802701660aac269851f0a6901de25284a704fa09dc1fa810d0db2177a03ac4a7094a01dc03f865500ea01f4005407f894e129413e83ef04d205bc0b6870500fb020403f8b330cfd01de25384a500fa1b7c1fc827b04fa00d405e85af000e129c252827d07ea0fbc13b8271021a05342ef8705018a04bc013834706ee1c0438d86fb063a1bfa03ac4a5094e0fe413d827d006a02f42d786b307de015c03a807705fa19fc37786f70832025203ec03507ea0fe415c407b894e129413e827704e205440f4863101921ad201acaed037e0c1425284a7006a16bc0bc801d00f6155c26880b300c2129c25283f904f609c417181af0dde01b433f407b894a129c57681bf003a12a43848505033e196c1038194806b2bb425384a504fa0fe413d80bb006a177c03e8b270df62ccc33f807b019618c2599c4a5094e1bbc359841910162c943ea4b2787ea0d2a03ec4a7094a0fd403e8b26860b129c25286b304fa0fe41fa827b06160c142d786ef017600d403e85df164f18c436cc0cb0db106fe35984a7094a06fc0e0865b006e16ba592c4a7094a0fd41a086d895db12a4255819f08251e3625384a509521c241fa827704e207a41a586b508761bea36cc34b0df519462ab84d0815f070418580ae8c5f0154593462386d603d22fac6510c5e188c09085f48ca3194432481150db113d63b487b904321e32260c4c109e9194608d81130ca11d160fd818e812b02543a24783864e0d12383c0591649140e2b185028e0b030457644e98aee13a2359c4ab094a129c38384a90e0a09dc13881df0f061aca289c27d04e204a40a644cf89d215dc26741ef8afa07bc260851296530fd413e8277001a043258cc05b0015080e101845e8efb0c84375caf103a11a7e3ee82d10fed19ee25284ab0dd6129c377869f082e2ca433d469f8f8a1df42528b190d3d2cc61448b2f963e061a596c4c109a51a7e0eb869e965700340d74b2984f609c40d34b27818a002a298c5790ac614c2592c0c100152c8e02b800a96430174005458b8ae616262c5858885070a0c29584bb03112c7e27e85298a9e14a258cc27104ee078a3c1c43916321e0a58ec4f10ae52c6e13e827102a12c660eb87ca962f013c15e4b1580b204fa589c221027d2c4619285478006151c2b084b2961f058409b44c38afe130a586c36b05412c2e0ee8188961312941f183fc8aa70fbc180413182fa0532096c131025a002a25ec3e9097a154a583c3e9091e163c2a8457582fa04bc0a6413b82fa04ea25ec4bd0aea1172576c055001504ee1eb83fc827304ec00481388a2f145c13045558982156226fcaed09bd141e2c58506897f12fc2aa83e88b1f16442c74b058b02137a276c323024e15142b884ec8f0b1e143c3827e820f05fc083416782f6059a127c17b049e059a581c2bf160314842a245858a9e1612345c5710995124624e849089e3162c27845838ae2160a2a6c5910a99152619184b78a9210fc25b856c89c71584271465d894e19743454aff87f2002c571c00d05c514e657182c0896312c400144b5800612dc25a44eb82aa049c04c84eb0993160426445218ae214e227fc5210afe142225dc4bb09fd2bf656f854095b3000c56c818889ab15fc26a4afb887210dc57cc1d315e20c8a57bc54f0a912bd62b0854695e70c940ea8af18a92153c2874aef90360cec3ee4aed8b02142a575c14301ad2ba628484f78afe13da573c1d903a514362b0850c95cb0afc571c0030a72197e2b884b08cbb12ac253865f0cb92b862a7853a95bf15fc2904add895212941b4845295b7014c05a80a68cbf12ac253841908361a3232ec65f082a197256cc4f70afe12b256bc0530015) (q (ReplayFast.packedGroup 6 0xd3419285450a02054420f414d860a1294254830708a60d343d382cf029a0e7c19285450a020544210841c82a312a4252845503d6114c1a6847f08d22bcc3e5414d88ca129c13d827104d20b2c02e8057044a06ac096815102990c1e18287a7015a11941838429168e123425584a707ea206c23f87dd06860cec21086f888531acc20a8034860f0ffc402881b08fe107c2ae85290fba0cec1444305894a129c18284730f710c1605684a7094a0fbc1388269060a0ef410f8474860b0c1c182881e860f0e7c05684a9094a114c22a834d03d610a440387cd064a152c28881d10f0e076440e415395e61f12056c7a707ea190c3d680ad08420c1c056866104d209c411284a504f600d420b81a70ce5033627b8188815b03340a980ad060e09c41348649044a154c16184f50ca5198618384f48ca712ac253827b04e21b6c362841b034e19b22a9c30704d209c40a98649044a1acc25584a709ea04c436d86d30c3a119c08a876e819b154c3b480cd0c930c1c138826900ba0ed40628b12819b03341fa83ef04d205ac321c3b5018a0d2c19a4553819a0c1c25283ef04e209a4087816b044a154c27a86488aa70c1c1348271021e089406683ef02d61eb425584a70aa61084329864308d210043f64553860e2b745a244eb87fe2032235c04d002e13aa1c3c05d076a0b2a056c30704e209a41c382230159106602686cc815b0e1c18384f50f5a02b406683ef04d20e1c0b584ab094a0fe41fa827b08321e640db879300b6029416482e3016a0ae438a82a70cc21afa20cc7ad15ba1a22066c30704f609c413480c308320e1c58682250aa613d406681b70f5a02b60568684819b129c25283f907ea09dc138805b0592002c57f82e316520ae40ef834b08d60334330871d082e00d421286ca8cc31aec21286c08aa70c1c20c838704e209ec0d38269044a12ac25484a7094a09dc27a81e10cce19cc336866f0ce2198421288128833030c1fc8b2706d61064005805b0aa51066593836b01860fd41a5827104d20c1c11084ab0952129c13d8277066a0ed416184f503c2069c20c86690cc219b433786650ce210ec20a880a8833129c3948b2908d6033420c85d988021f8a066c4ab0da2176406686928833106420b86c68e3b1f8c3ea82a70e392c9e0618b2706651dce01d840b0079156602885588e531e9c3b981a30e512d4603b8134969f07740c34b45968a1eb25a6cadf050d10a6138826908520c1410f4b4b86960cca375c1d90dd52d2617a81b68eff013425a431f95ee14a419d82870efe0c7a344c3ff0f691a1e1d08324884710b421186b28d0b1a1425584a50d0e1a225a3c805091a201a5a2c7b9091a1ed240fc3ff103d1a1e212868696871eb4200879896830d4c29948138872204a59fc1c708692cf60db81c3031d197e12c816c807300e432f47378e6a1cdc1fe40bf876e031419a40a9817e02a22b4c1b10ad12cee07d80409673148415e4b3785460a7a0b1c163036a02a259ac2d105120afc19c839f0669131e0f5818e80e301c426384b09667030c4b84b25876e031419b4b1b802e14ea091c42f09de048a58ac33b087d2c061ba80f48397072c21a4aed89060f1426848178a420afa2efc5df0ad520261a685328faf0d04390478d86421dfe151834d053d1d860f685848e370dac586829f061e1c6a3a5c52905111c8616882888e370a7c19b82af075514ee25886cd0a4214ea27fc4ff03a51c260ea808d8a1a10ba044c08d000a0222382c33506660d6c1d5447b84a606da11bc47b08e608dc24547018316104a11cc2390915083e10784628dff0ab414e46fb83da075237bc39f066a0ce4377c5df05111b8e2948ae10dbf0a1429dc53b05790eae1d583fc8dbb11e4245826309311b6656f82848d9b177c14246c9833a07c40c74311862210d235ac2d10a6519fe0cc818c8cfb00444644675867e0c8232fc19d0219155e1d185568cb7102c0c7465583da18c60ec81d08bbf2b7c00145af83d616460c9818e8b0b03f400980ed09c610ba2c0c4b50a1e074210ec4b90a7a0af2105c20b03f5086e10d821c8aff076c0e8421d843a09fa2bbc4f30a1115c628881d08ad70b4419e82888ad307ac0c84563858215861a6855b85ca0a822acc3a3053a0a7c172834d0aaf0b045808514817f02940d980be8aab004c25a455195ee13f22a7c1d70a3914fe19f81db0ef914ee151853585ca0a72299c33d0a35147e0ec851d83a22ba40c4451b86422bf4144451983a2137e26f80ec8a2b0e8c192438780ba0e1a03ac49f00e9117e250845e88bb128422e414982ea0522247c49d091d02ce0bc80b2820705dc0814485893e121225cc5150971144628a851089b7145426d44e58a9e139226cc54f09b1144e2b1853e8a0b15842b544ef8ac213ba26bc56109ad14062b8855a898f15c426344c58b021312279c57f0ad10fa62ac83e8895b15441f442618a360982001c4ad000512e625c8002895f12bc001415f82e6057a058c179016101fe253807e815f05e405740bf830202fa05cc181017102f60c080bc8177060405d414f82fa053a0b7c17b02dd05ae0bd816a886b12ac21a410d82fe0432084c17f0211042e0bf810a8917129c2454499894a1262231c4a908c505a60bd816882db05ec0b64497894a125a24ac4a5092912262538488890f129c24344d3832a) (ReplayFast.packedGroup 6 0xb3c0c0817b014a16b41cf81e10fb20cf425341e184de122c2d6831b07ee0d0c1f8827502fa0fec0bf839f0ac21cdc3e98775009a1dac1dc87df0c6e078423f81d90845060e3ec81830ee918de3e485610f75188e23f85488c1f011c3984607830205ec17a80a48c0b11fc1a081dd087d17e60c0817b02fa001c30345ad8bf21cc42d6826f04f201143d083b50ece012439381a7030205ec0be86050111181e0428605858602922fcc5ad009a1d9c1da87a08bb70a9c00f45ad8b5a05ec0be826f04ce01143d084a5818a09dc25245cb83ae074a2dbc17b02fe030c31145ad8f3601443b3459f8e4e165e025879a83bf1e5c153871082bf1f8420087fc81970fdc1f883fb0e6e0cf439e401f87ee06040be817f003e167c2cb80cb069616b2048c3d30492057a00fc01f02fe05f42db83f70122033c1a585da812709bc1338220812309d4137817f03be172a00fc727001a001c002866501261c5c00f80fd0eb202442fc81d70f7517e60bf817b01e607ac2c087ba8123001c0bf817b01261c9c006871701fa1d640798025000a19941fb83f104ea060413783fb0f76077c0eb86370cae02440c580a30e6d024e00280070e4e003404980250e21024e332827502f605f4137817f0cba17a42fc8093031603cc30780dd03be05f430381d70ea9024e0be817b0bd2199413a818104de028c30280930e66077c0eb86068ccb06040bd817d02fe1c3407e80250e9e03cc33385e90bf2062c05186650c09199e0bf817b0e1a03f43a780f3004a060406486610cae18dc0c580a30d021996049872c8cc309d413781de8a5b2d34296465d819603241db465387ee1e0a327c19b07ce010a2e9c3130ba5133e26c8529096a0354011c023050d06b6159829c835306a413681ac86fb0704185807a816308241c58103099e02c21bdc37d07d60dea326c3a50645192e1ca838d053d19261908afd050d095602981b5014609540c8464380b60bd4164462783ea0642305c353064117761a0828701aa176626d852a87cf08340c7425d84ba0f9c0b645d3838a027c05d45618676129a03ec29d05420f5403e455f88fe10fa2aec4db01ad154e1f184968aa30a9c14244f5842203ca275c3b3066d132e0cf818c80fb0e3c03e43e187c205ba259c341050d12ae26d854a894f129c14444a9859e0a22253cafd06451296110813488e70f840b44451871a0f761ee8228888f0ecc165415380a602d40068153010a111611d813088771144107443981860db419944378a0e06921cdc39b02150ff61b982a08393022c04281c9017907ce00b84c9160a02642b080ee833b06740f9818e806b00d438d43ab806a1c1213fc0350755086e01a821a80fb00d403e413b806a04ea114c03507f9089e01a827e83cf089c131822883cb079c13581e4885312ec0c244278a1a2b9a212c1ab0c9d108e35685d30196182a20ec1150c410fe610c869487eb06242a8832287df14440e943b7965e0a1a183c3d304922c1a182c33b0a350aae0f5834d0a7d09ee313864b02261b0a13bc0c5076e04da04ac0950d5109c6006862e844b14a414341bf80b2132a0d5c6d7022618b2056c36b066d025620b8662806b00d420580ad012a1e720a9c00d096502563d6827104f6069c3d383f9015a0b7c3c982d1012a0a743d982d104e209ec0d383f9015a0b7c15583f9015a0fbc17f82df0cf609c413d81a7006a12a425384a50e52014c0a98427044a105c32e80a1013e062c3268089010e115435c81bf000e111c07985dd01ba1d8a04ac3f907de0bec0d5809482a70fe405682df04ee09c40f48152855719ec25584210ced089625484a70dda105c33c4153895612a425386e90dce10e434e414d87460c8a01ac7ad055600d421082ab044a2d0c25584a9094e129437a8153029a114a0a9c4a709560aac11286f51686054c25584a7060a1ba425384a909561c0c01a80ad0d3e104c222829b0df90c1605683f905bd0aae1128b4302a61eb405684ab09520fe416f82ab08260c14359830707ea1b9c370829b0dca11143da43f5815a0ffc34f4307895612a425283f508a62b7414d83430de61b8437882d1086e1f6a182c3f9015a0b7c20a84210cf50aae5a18153015a0c1415587f908fe1fd2182c7ad015a0ffc3fb42ab894a129c23a821508e60e7c05684a908a6115456e834d03d61fbc57987be84fb1484134c051058108961fc80ad05be054c3d6827d04d2089213ec42b006909a6212827c844b10ac35941ab8f3a0b9c3cc41538f5a17643d684eb015a1fc425584a9094a114c22a8add069a07ac3fd815310220e84192854115be104c3ea880b05460cec14341538ff6129c252847308ea0e7c10a815282a314340e8414d8536104a056c7ad029a02b43d1414d860a05343d384a9094a054420b847f08361acc3ed848d10362024229415187ea02b41a18305095612a425384a5006a12342008423084210ac34686f90dea2bbc229845502a21fa414d870082a3129c25484ab0e0609dc138843b03c21ac20a6c305015a1e9c0a6803508fe200421484a509520c1c229834d0a661f6a0a6c307060a1e9c056814d02a2108420e847f10010546056855f0a2212a4252845503d61f0c0e8880103b21dea0a6c307060a1e9c25584a704f609a40a6815108ce1004211842108560aac3468b490f31054625284a908a6))) (q (q (ReplayFast.packedGroup 6 0x2b9a13dc461082509860ec88f684bf143c1cf852909520b2a124c3bd0049091e0ec824584320e9457c4243868224a2120c3b3046d08be16482cd059e0e7c25341ff873e07fa116c2c9042701f416641ff859e0b2a0f4c0d71616072e0a081a1011507062a38322837b08b421b412d82ee04b20ddc0090bf105661c58158815b030c0564075879201d20d7c05b0c0d06ae1c8843a82e3084c1cd4039873200e20aec1d7030d056e0fc819082b3082422e415786e60a7a09ccaeb09aa000a064c1d9096e0c82059c17b02fe001c07a40b180ae0b2a057c0170a7101ee1b48336803f0ae400f402582f605f409c8767016205f40578025024206040bd811b0b3610cc2f7830b0382128c0bf85b100f609bc24585f3078a08bc05985f5048603241c4838b0bd2101c2f840c982f605fc0be85b107ee05c425684d10b1e07fc104848f0bca17c4220820e816302bc0be817b07e209bc13383cf016217d2059c3f104de099c058c497091611e2012c0af02f605f401285e7084219840648634804b09bc245818102fa02bc08a859d0866187418581c102f602cc2fa849d01620f44210807b02e2107423b83c5101e105c20a85fd0c2a009421282090716134425f84830af6117a012c18102fa16742338723004e009430984110bed02ce0be80af022a0fec13c80b3086a1872059c0b1015e04541f88267093211040ab8425016602bc210818102fa04542ce830b07a205c40964157830205f408a859d0616070425183d1084205ec0b8826f02fe09040f4860d01ee186406e81ff0eba0e14245875f15da1072059c17d04de0f142458620816306040be80af022a1674210817b04be09240ac8157048e09142fa86030c1a10cc120861d084a0c2c0588025031617da057c1bb07f609e405784350da502be0bf81bb0bae02cc36a81af02fa186c0c085ab02f619040b8826f061207041048233035605740ad82610ca202ba0d5c23307920c2c0e0838b041213441f48159165a02ba059c1af037605fc2eb817d0c3606042d5817b0c8201ec1fb827502e209bc059820503fe196435b840f04821b4c2fa830b0916118c20881ab08821af41e48389060d06be0dd817b0c8205f4137849f061102ce0dd83d306fa06f40bf85d702fa186c0c085ab02f6190403d817104de09e413085170ca2072c2c486bd04f61964012848b035610341e480750da60c2c20b80b30cd601840d7427b83760f4c1be81bd04f50f4e0bd864102fa092412285f504821ada1bec17d0376186c0bd864104de08cc184c48b035509ee0bf85d702fa186c0c085ab02e209840e584110d79072e32881ca837b06042d581bd0382196420786d283d30fc4133844d093106ee0bd81bb02260df413a826f019207a431e424187e2099c22784988397009c1848143016506ee0be826f0376122c31641bb82f605f42f682410302168c1be83fb045e09ec31582090716072c0dd847d08ee0e2c104849f07e205c413384cd0afa11742208498839705f40bd807b07e2099c40781cb092a17d40bd817d0bda0f4c24f81810b4605c4219862903820c2c26684d10afa120422f443387f609e421a41cb893e05f40c085a302e20fec220845d0afa13340ddc1bb038218040e5862884f711f41be843308ee01ec407817d0302168c0bd84430c52105420b827b0c02119c3918027004a189420885fa88cf06041fd817f08ce1044571803a88cf0604137827902fe2cac01e444382fa06042d1817f081e10342fd8043004a1c8a219c3f104ce12640bd817d0bda0df40bf844f089a184407b80dd0ea501ee1f8826708ca125c03d442582f605f432281150c3d10760bd817d083910860bd817d02fe16d408a85be815f050c057437d82f605f40bf85c5022616ea096c4a104120e2c25e407b84de1194244818102f605f41fd85f5084a10cc2d5842100f606ec0e0812d03961b4a03dc17d0c3609bc23284890dae0f24119817b0c820f4c124817f0bae06042d5849d02e201ec266859309220df436984430daa103435e8309071213421bec171099a159c0c0837d0b5501ee0bd864107a605fc2eb81810b5612740b882050412196436a840f0da60c2c208807b0d7a15941c484be884305ec0be85f504de1194244842508660fec13c843508421b4a212c17b02fa11b42348424886705ec0be8467083b1074323420380a208641d38203091a10ca334c3b3065e199e32582288ccb0a7415082a3069a192232ec33f067a27ca13ec27d0a890dde1ea83768caf013425c455780a2155a2cfc04f0b3d18de14f830f05410e4e1c98397065d14b629682988c1f0b2c18682cc8b5b10bc26b850d01ae046c0e9459f80220bac29c4561800e00145874451867a108e143852715ea0d0a1fac30d066e114419a4343867a0c8a0f0c3690541060e0068ad68197032c2cf818102fa09bc1fd827905be069c04440cb819610043d540cb81960d0c02286070f2d032e0f082c30b5a06040be8045073e02240d080cb0c0e1f3c3bb833d07ea1ef2065c18102fa16b418d81e1058602240d0839f0306032c39683f50e65060e3c581e1058601140be8181010a001c04481a10b5a09e4133839f036e060a1fac1d707e9060e026817b02fa01140c8818d0326060c10a81350ecd060e0f581d50a1e142457b84f706460cf40c143438c1e1c9a0f0c0450592) (ReplayFast.packedGroup 6 0x83e042823b010d071e2e680df0c7105be2398638827704242e6412d853605bc188408b811604b419383e3038e14ac25d851103960c241fc8193031a063c20781890276083c31b82de841f072c107830a827706840c681cb07c6104415083890c6e04ec04481c5838a02f209dc13b075910460e5818f041e0634185c25306d607ec1398311053a0ab4185440f83ba075c483431185360c4420943f9830e05740ee890686130c2416e834b06160a84161832e86170dac1b282290e9a1d2439586550e650c2602b82c905e60fe20e5c35b055e0a7a0e3c3e305120a1c16782a3053e0a741b5836506b60fe41858309081e07b40e3892d0e42248a0e3c2a303ba054422f8467039610fc06a8005038e03ec01484151061103e49787211249072e0ee815108be119c0e5843f01aa002c0e38029001a20c21fcc2ed04521d341ff874687c70da414f82a10c6e101c157845708a607dc1f1855305fe0ecc1d6c34b065d0c9e19388e907fe2392193c8e706d2105c14f8411055e0d2a120c1a1010d022e2078241011610ec49142a583ae0fa2045c241011604b20e3c1d10a3a143c20d874a8117103c0ee808b089e071c1f48917080624920e3c8ff08062422045c1c701161194152818f032206642048455092606da152c44103ba07ac22f843f087a119c0e8851d01aa035c28781590a5215cc1448589083601d20a8c18702a213ea0e5c009000e119c06b81cb0a39022e0ee809103d6022c16782890ae214aa0e3c8ff08022412048c18f0322102422b845506ce096c24b408b83ba07ac22f843d0116024402a8468812307e40fb819d03ba002c006810701220a920b7c1c70825024622d844107f2043c1d6816f092e114c19385cd0c721abc0ac8091098215f2045c1dd0012001c233808a88bf15b42b785290a22117a234c3f9054b0cd419b838d0695022e15280d70282022a233c4d709b2149c287845f85120744185444d881211521fcc3bf07d60f545a542a58342153c4754241854a0904096438786260c02120c40f04820e1c48d840112550e1e0ee844d070e079c24388eb11f6235c23f83f8889b0b3c14485270a0a1132227c91b080624ba226c60511f50c7e2928295167104b6096831f11e5110e0ec83e886fb14ac1bbc4bb0a220dda18fc31f06fa248c46d843b920e075c49683e98e420b4429583e916610df618f88db069207741be843b0a56149c25d851115ea14140c3843d0326063c0f5832103a211244638417121110ee0ee8289050e0c2c18482a306c2105c364829f08c60d3435580c9125e112c29f437d83ba0df429585270976144457a8505030e0624190843f032606841a6818f053e07ac20281d1012a240a1bec1dd05120a1c151829f069a0c842a084d506fa03540068433833e2cea18fc8db063e24c41ff8933082e067420e89071066234c1a4810701fa075c2e6442183b20dda18fc8db00ae10cc0ee831f0a56149c56f84bb0a222bd40c38193031e07ac19081d10842231a18fc05705120a1c16782a301620b241cf82ed063e13f42b68187087a064c22d818d167e104a219c057086614ac29384db15ea0c8c190839f069a0b34307829f07120bcc15782290e1610de07e81dd01a910ce14482cf01620e7c191841d0a820df626a81dd01aa0df407e8830884b063c204845687d3144416d412d825a24642008926879715dc21f43c787460afa1bfc4fd0a1e0dde16d818685fb149c57a860a819b0b3c058839f064615242a0841b019903260ec8321019208c62a084f715be062420d828882e314a457b83e8825b236c1a48171054a07740968231122e246c47f82d107a22cc428482db8326131c0e8423183ba100c1fa84bb0a222d3c0c9818f03d607e41bf412d83ba04b448b891b11960b442b583d10a6614ac28484db01aa23fc07181d0825b07741fa84bb1616068409682db06ed04b61fa84db01ae050406a84030a660c8416783c70a82022456f84f3050e10f41468303025a1a841e5831305f905c646d817104622474483840307ea075c49984bb03f216440c3423180ae0774118842115be0f44143828f12351086284854106460e7c16582cf05122cc429381930a0a063c21e81eb03f211241bfc1d1121108c60ee853306420b3c2a080b109aa13dc56f84f306fa0e7c06b80d5169e2c2c1438b15087a1d0c39f8903005208140dc823115f614fc11f84d282e30d240b882a5923a1004498417183ba0a941a6837706fe0b6c46588ff07a214240e881eb01c6115c0b885cc86ff246c1a988d086ef0ddc4658355123d0dde201835311a90b6e1a683f506a6144420688c6854b077415d853306421a94167854106f602c426a8adf09e60df4220837701ae0354143843d123623441bf83c701fe0a9422e82db0a2615e220ec389056606b40cf82ed031a063c59f81ab0825105e0ab81f90cb510560cf80408823230c14f8389055e20a408480fd0b9a076c46e440f91c2100447241ff83fe0a22206c1db0d4a074414781eb0d2e101c22b43f58a9614ac1f4c321051e0a1a120c05704820ecc166860f07a70f8c1804361855e0d8414f43d195be0df414443cf8736152c28a439b80a212e21ccc34112650e461d9844707ea0b321c4c2b3053d0e1659b828686fb077427b84f31616106c58a430b92020b444814309919a0b444684307811a)) (q (ReplayFast.packedGroup 6 0x2ac510899d068201340a986ef085e13f416784d703d227220b7c087143602ae14583e302de039c16783dd018602ac20789431096076c1c9440f83b20d041bec37d051102ae4eb80070012258443181d701550f8e1ee83e3018a103c06280190012263402681530682076c28786ef03a60b3c10c844713b5103e0ec800706fe136429481530682133414380d5108a1036151843287c70f744eb80c507c50fe625a816887c70b6c4d543dd810e294c0ed83dd02d227421eec341000e136429480d5099a0a1c07d885d07b70a8c20a40ab80360a9c07e85510a4614ac26284db097600b40688189015605040d0808287530d041444397859e07a21c3c6ef085e13f416784d703d10cae1dc82cc85b705a40a9c0190efd021e0438153080610040e48aab14e607e40b48aa9031e2bdc19f840907c60c820a9c08702a610044bd416983ae0dfa0a9c087142a021c0a98af70c160cfc5184153810e02c628784fd1396075c51882db169d02660aa8098810f054c058800905920f5c1458169011e021a193c54b0685021e1c3808682a70b3c145816900320c6c0a9833d0a6607941a482890dde0d341a883530a560134288828f061710044a780c1133210344cd429b833e047a0a9c29b059e0064200833d07ea144425c804d061603040a989b4861725c40a9c1d705b6054a14dc2cf168102662648b0501310a3e185898e813302642b480ee82d3093c0b7816901ce120416182f705ca0b3c2008403051e0a6c52c82850a4e1414295851114be07645738b15042a11f423f847914c50a6e3e38a9510de2a5c193833b05fa0054230852d12e20d3414d428f88020a9c1478889110a03244374329867611da185c0c11289093e20089d48357253c060899682df05bc0b480e703561004517420d868228420ddc34113d106ae20184010162093c194820d0806100400482c905de02c41eb81bb010e027c19583970356030c0ad8acc83570c2c0eb8341035606321cbcb3315190cae201840101b20e5c18581d907250c2e5658ad1065a0cac0ce818d045210241854397952a0e560ee839381fa12a2106c009059202c4441888910de222c06280c3088e0cb40f2819d03b2212441f808703ce2234083809d04320832194c401054e0a3c441888910de0cb419581e503b20d04352424f8012282450889e7141a111c19581e51426121c0ed834109f105be073816f049e072214dc1f908ad093e0b7840109222aa20e4c40113e105be058839f02de1004058839f03920a9c22841c989222222064c33b019105be2008a1110a60cec1538422823b150c5798b05023a03ba0b4c061011623b2097c007001202c41648087062602f40e4826d0ae9047e0fc818e810f001c004811f010d03c60cf84c681cf001c00480e701e202d408f84d102fe04bc16682f7064e0adc0cf803e82a70cf40eb8b308267076c06a412f80120b0c09980a4823f001c00480b1025e0212078c06102a6039c06280c100c2047c045846d11fa2444464833f0c162bdc1ee40e780c203c407381538116242a078c009016a054c07880c709a205fc0b482cd05ee0e4c193416985860f6a073c4f5023e030c073411f80c2022c48640e788da103c0f28061018e022c47e88c90036236439a8911121e039c19c811f02d20cbc14d8403122505a6487873512220ea41d982c3064e245424382b708fe1a6414686a2823f00240588447073e245410c83f903a614442c340e791b223240038501023e0ca41a5823b072a0e5c0b4804101ce064c0a8411f82de1a9c12785ad023e18e2280c90f12220ecc1958915090e13e623f86ac89eb018418d80c701e2022c18d80c701e223b2279c4b90b5a152c19140f1801202d40a984d102fe03c408280a505ee0c9a268c0070ee512de55f84b710fd133615384b28983252442884bd13d912fe00d8353079d0bf6153833b05f912f6153833d05fb0bf414344b79302077407e8a9b09530a9c2ee44a7867607061d180510381128e1d18051067e0702250c33f03ba182c25580d4893f10041a9894e892b07741a080d50927176414443db80120f6a244c40115490f6e05a848907b60292244c0090911124619f80b1073e0c8c2a084d509ee07a6003800903ba07a2247cb1d02b112362008a08891302d456d80a5090709640b54481867a11de004822e88e7006c2a3860a88df205c292446d80c2022c46f43b78262020a0d5c193076d04b60d6819f031a063c0d5812c88d314a457b84678f1a0a1a22fc36b053d115602b832704520bb4164444f85a214ea222c2f3064d10ee00382b30081022e0f2808a883f05f40c080828837006c25a441185a22d021fcc47f08dd0fae0c4841f0a0213e21f1c34d08ad090e57883208117090c04542698ab609a21eec40f09fa143c16d83f8875b02340e943998a7a0a3415e424384860eb41f1839904e70ffc47a426584ca09cc0cc874484b7063c0c88199081206dc12d8454875b23bc1aec40111e90c9e16e822884170644105818c8623067c0c74087810a1114043430b8816067c083839c85370cb41ae830a84870cf4121424b84960a6a0b7c68f065e1a9c090816e8617015c184c2cd0c1e0f720f8c1f109ea063a14dc24d0321038e0e880e301a908ee1f5834a841b1a4431a80df0b91039e073863b01ba173a085c20d0215039e07380e30b79) (ReplayFast.packedGroup 6 0x21a041c3db081e0b44182801b0162018c003800903ba0d0439086ef0a56012c26d84bb0726035c58581e902820684041831705bd0c161a9830487b70f6c207801b010e01440588411151e03144db440f880202c40318a848393072406280c3126907264c980c1129503c64a380c1132102c605880f10391103606280c112ed02c6078840d081e02c40788954881b1034078806308a20cfc0b48af706460e8c5144451816203c44aa80c1133d0a36146896088872554207c0c314550d5e4dc80c31275073e2d781ce8163103c078835700a2106c0584357881a0d5c0788a2b018a267a1abc0f106ae2bdc058440f81e2018c2008a9c881b03c41edc40115510f261e480c5018624f21e4c9bf01822602068c17502ee0342149c2930a290e6e2008a0c8523293c061895c835306a406280c3127d052652780c5134d03c60a4829101e20f24507834107b60e6c50380c312990e6e02881db00360e6c20d80030ade143c26a843f087a07440e980d701aa07b410c81590b1601d21edca07018a26521e4c149052203c452d8a4f018a030c4d3895d00a2106c0ff431f81ae045c0e9429182920cf4078829113a60c7c4ae80c1134e05341cccaf702d10c7e0ed860b06172bdc1bf42e1881e128a148c0f114b508ce1a08442841b27440eb83e90682294a0d2c05107462c0c0a6c33b029903c6078814905a201441068233034a0d0418f8720834b0694146c0c314a508ce19e840e83770b640b7c49315d505260a48063000e273c0ec834102d2136429480d5099a0a1c07d83db10b503c6078816f03762632106c6cd09720e620ddc06305c2031406081bb05a208341a4823311460a441a0804b0ddd08ce0f2833f03b61a6a106c0c51416018c06280c103760b44299835312a106ee45089ff12920b645a0414980c6292a078c16f01e210044cb40f182de018403180c5018206ec1a081db01e21c84295852709b6141406a80d7087e10f420183c90466123c0a440f193fe13044a4835301e214fa0ddc0c1018a05bc0318a0b14020b4424f853282df05bc4d5816f00c607644d1834107d105be0dd81d906fe076406080c509b214a40b787d700c6001c25b8341050e103406a41bb80c6292c16880c1018a294c5a08960834b006c4b04087897201c6295853d05a20af4146828480c70694038808700c6012444e406380c60314038898c834b069403881c8834b083403180c300e2021c44f8945003627940dd81a4841b018c0618071041a006c200894e841b018c228800309aa0314038820d132a283c1a0830a841b114425c852b00e20b64144840104191146038808708022292148c01b12b5018e038806309190a0e06189728353261c06089c08157262406089c280e301c40d480c312a606a406180ab00e21144230895503b20d044ae81a305b20a44141446188a206a406180c5015601c423081d91276012456c81a312b91186236893688a306a4061807112c106a603181a914350f764b680c1136106a60558063010e0f740ec8a2b149e06a41a481e503460d0433143dd80c6294a055c071010e02ac06188968157018c0438401117d01c6031801b00e202ac1ee8a6f018a26bc024800314e229d427b8194815702ac062807100360f7422881ff083601244cf445183ae2a9c0d18ad9009226ea1eec07107b902ae038840100c62a92038c01b00e202ac228848108da13f423080c5032a26ca230c063090213f4230448189b214a425a806583ba0192236c341027111860ca8a8a88a302ac03881ff03b21364294841b00cb0d0406b8065051102ae0558087114d0e4e44d80c5117102ae03881d9010e001c0ff84d90a520d041c980d5050e103441040718156006c2288063151e03144db8a930092050c16c81a300e11146055801b08a2075c4d5804915b2068c52d445180c610ce0628a528157021c459406380c60c6c055840114e5018e18d806283570cec30540638156018a09cc04903ba04e20d2c2d90ddd04664d980c112dd019e4a980c11339018e200806702320cf41fa84db09760694506840f097201240b881dd1616018c06b41a580ce046419e83f50976100416c851b052e1bbc0248171035606560d18b0a82e3258406089b68233100c2008087114a0cf446083f502e2077426d84bb0ada035c06a843f087a06240c383c90466056410481b90ae615e427885070a0605240d2819507a20054153800302321142033c40106a6006c219853305b2283419e81710c1613f42a584b900ce2c2c567443380360d4c2008087000e229419e84770c160b942a0852d05460a9c46084a107a203ec20a882488471354284440f852e0a44324430b83b62baa055c401015627c40558401010e283445282d9069219740b8850f03ca100c28d834d06a60a5c377804906150f8e1cf82ca87bb021c20088bc872b2ba40e94357867e182a0ffc1d906fd05be19d817082a714ac088c1ff068502ae1a481e503ae021c05580e9867a05c40b440ab946206a44548a2d067e068c3314091867a0fd2043c0ab142a054c0558087051628c451580c50186267c4aa80e70036076c42b80fd0162136427284b501a20354088833901d603a41a6835703d60cbc51983b30121054e04380ab145603144cf82db139502ae0a9816f018602ac14589531442039c4e4839510a9054e00c816f018a)))) (q (q (q (ReplayFast.packedGroup 6 0x272408b808b05a200fc062898d00a2275c1a0853b051214ac26d816e81c70d040ed84ff0e41026600486ef050e0b3c15182cb065a0a7a045c1490116045c01f810111c600fc0628009002e03fc1a0898d139e1dc44e4804d045a076c25a84af085e0b94287809909ae038a07fc03f141d022e0a48117018a00fc0ca834101fe263408088dd03b606ec045410188ce273a07fc195018a00fc0318017020203fc4e44101809a263207fc1db06821bbc21784b905ae135c28685050a5603540e8843d050e03fc08080fd03da117429882a8832b00fc4eb416f8a22128a0a4c03f0273018c4e64117807e06544e8406583ba0d040b74041896a0e1a01fc1f30292045c08780650736036409c805103ba0d04020801302de23ac42a803f114d05be169816e807f00fc188413983e6052408b8065073607a402080131432119c20e882c80830d0409c804083d3131423388ea80830d040ee8007096a12e400186ef09fa14ac26a82cf169e0a1c06a81e903260a8c07d80fd0082208a0f9c017022e013425a84fd095e05540a4839b03e62d3a0a4c06508e9045e0328117018a267208bc19500ca286a047c12d10d9019608b8065011e0524026804900a211442338a4682930e6c03281490026023c096885e80fb01f4228414983b202d208bc19500ca0522073c4bb0a221082047c063147501f61a08aea80cb0e6c03e80e703b2023c0628065041a0124028845108ce0dfc1a084d9090e035c27d8117084d083607381d9041a0b44371837e841b039c03e820d03b20dfc1a084d9096a127c243420d88ce10740b485551055019603e80e703b20dfc26c8529041a01943eb82b106820952032c46700ca1202106c555041a1344158c12d108d0836233841d104d023e0ca839b03b20dfc29484d900fa039c4798467041a001c1a080d5050e03ec07e82a3082a21fa03ec0e708c2005c0ec819500fa013405a407d811e0764004812f018a02d40238767134622640e5807c825f023c0ec837f0a5212d402388af025e291212ac0fd01a904be20e812f059e0ea2073c2b103b2018c12a837f09b214a41a087210376035451b88ab01fa039c42c425580c626840ca806304a9127e27d850d093d0ac60ec819500c6005c05a804d134209560628a38816b12d41bf403f800e02d412a84c9031600fc01d82b10215132605a800915b6028c17c816a898b014450c439b87362882219c05114950e6e52d8433098a13241cd8a4b00a20b44371816889a30b44371407d883a111403e812e896f0da425b44c9809a005c00184f7095e05540ae81f38326063c0c681eb03e513160318a3e839f073c0ae444f80a2113a178c2f905e208a2260c36f05f20a8225bc2a10c6e0bcc3344433886626aa230c2d108c110ce0ca84328117022c44e44a987ba05a2237c46f0511128e0ed849e84d30e8c13444a18746014425c82698a9614f428a834d04d109f617289a7074609f41a1449f81aa03840e84195893e06541ee8a1d02d2274a24fc063032a28ea249c4b9081d123e19e840e891b0ee41654199809222520cac19505a215ac29584bb0332018c50b89c914422d3c24a819301f603f421d8854890f07745a780d5032603ec07e843b10b506560cc819514311206045888e88fb013c2ef4477802620a2228c08b11210e6e23388f6832b0cf40cc8451065211d4233840f0976065425d84db002e11b450f83ff13921e2c4538a23073607a223ac063142d11460cc8a20832b23740ca845088db0b6402386ee88d30cf4088856d0c09119e00481aa81630b4405843af888a0ebc22a412d825a0e22228c08b1125106600b841883330664168833d08a2075c0ed89d6824f13bc09341f3836207ca058c0b10ab214dc15186d888c3013c58d44518a660a2429584db0a22038a222c2cd088a0b2a1e3c15509d906661e3833b00c6076c0cc8a3707ba1994287856d03a2074c58a81eb03da085423e847f03fe28143bc8a0304b611d410982f11611066618d834903ca076c19d847708a20f7417682f50a1e15b40e88b1503d606440c78b3d167e066413181a70129114603189cd03b60cec208c11106fd06ae0d781aa881f152c2958466878f0f1c52543dd867a11a21e3c9d7067a04440b4439b84261112088c0090a522bdc0884397802e195a1c9c0090ee206ac46d42e18432290a14ac2570aa501f6161807c84270abc1af829e8357190c17a8212816301441e3406793c6030c4a2406380c6019c1cd406380ce06ac03180b112de030c545406380ce06ac0588a71016225bc06089b3152602c40318a83067a0b820d5c067035602c453841ab8356103c00d806701622a4c1a08a8b018a26cc0288139085e000c37788bb09ae13dc1cb41ab80ce103c0588a9314e20cec18281ab059e0b4c2a084d509ee07a445341a5867e0c8a033c0670162018c4f08295051e251406181a513c50a5603180670162278400d829513c603144c7805113d22774168829786821bba14ac06300ce02c44f083530d6a27720d2c9e913ba020e16881a480cf02c4031808300ce29b41c9808712ce030c53784a3052e0a542ab43938162020c0338a74810f259c06089ae80cf021c20782d100ce0694058839312a50f6e1ee80c5018624e2033c0b100cd0e4e0618a1a85070a0c547408781622882041c0b1142a103c041801b00a2) (ReplayFast.packedGroup 6 0x8e041816b0106008c06c80b10236004c43280cd11d2039c499411b94ca129c52640cd835a0acc0cf818d0622027c129864f03f502c60118083035623e2041c0830506090c4e640839482008e01180cd0106004c2504083825a02c4041885e816302c444340cd8046046c06689f7010627ea08dc01302360702066c02310b2067c0c781eb147e1bac0a64023804603340a4815282d70e5c2474153804628dc066c0cd0356096c0f58153067a04820a9c1ab091e14441cb826103a10486207839711b50336066811b867628fa066ca3f139a036408d81d9147623bc026801708da1bbc06688aa8237076402d81f702a6046c0d48a3a8237085402d810f073e048408d82cd08f20bdc245816b047208f42f141a983b20c8c118854882a7076457c825f15cd01d62a58152804706a453181a900462ad45638a05158a03241a68074804706f4533807506760d340114075853e101c03a41bd957627f419d8295037906a6087831b03520f040f3820d0676292a106c219074a0c6c1a486ce835306a40d5833d048a0aa410641a9867a09140d48066855308641d2804d078d0a561a68a430542103c17a839711f506f655d80c9156d008e19085450b0606f401189db074a11c44e6842b085a11ac46d81ab80b606aa0dec3210a96146c1cb82cf037a23ec3218a42837b06f451f864311ed0a461a88648851f0c2c1a1428d8802292208ec01b06a60474192428387fe2ae2069c17502ee034a0fbc1f7036a064213ec40114c509762008a1e84a329041ff8a3c839b073405e424987fe258a123c04f0969090e1aa833b04861952077c35503da10bc58884e30a1a03bc09086fa845f0ffc52c408d811a1bea116c9d907fe2752073c33b01ce103a111c33d045d03b600980fd01d904ee1a085cc803b036400e80fd027508360eb81db11cd08262558320840b108c0e841f38676103a0f4c4b9162214f42b141c98a9a0d620dec33b048d06a60eb833d04890656133826f044609220b8c3a10b3d05be0ed824482b3030401c4147832605720a2c095143d04e60ee8622825f2a141ff8a86824f07e4063411984321bec00b804d01190266295853d0131045e4d683ff135104461ff8a5482070bd415040fb809a005c0aa80fb085d0406026801702aa049c21740fb89c603ba071c3ed062a0ef416340ab867a11b204cc2d100a21b7a04ac3ff1445022e1ff89d880fb076c2af407588ae114c14a82a08083094424c403f8022195a01cc03902b6023c1fe83e50cbd008e10c89da8043018c010803f004603044d0403f804200fc031807512d21ef40618a7b067a29fc1a481e514fa277c02081dd07a229e40dd8541065211a408888b706860c8454084fd0ada1244066839f069a2c2c21f843d05ba125411b81a108b603ec5848095080a0e7203ac02100c6008c51d80c30042018c03a81d701160cf451f807d082228da045c02100c628e203ac0210271019e0ed89fa80830e8c02882d108dd008e010803f00c6255a010c021004600fc08c8023007e00841ed833d0636019c0f2834902e207741e88541091e0f7419084bb0ada0d345858b15053e068420280948043008c010804d03d10086045810f0046010419e80210162124c50c846700ea0264008841d10e20ffc437409992120ffc482402180820cf404580c3021e019c011803f1526077404c81e50692123c1ee849309b612ec2b680d701aa2bac5858b15087a051c0a28205004206e41c5810309ce16240de84850d1e11940f3408f87fa00e4050815a8083022c061806700462a3c545834103ba0d840f28349037622e4020808f0d9204b4267810d09fa17340108b4e80eb0dcc01c81f900e902660338b4f0976123a020c3410081022e011803f12de043c063831b004600fc1418341013225ac23388c7009a022c008841d107102660338023007e043c063831b050607741a082d1089e125459880fb0042064c21d883880cf008c4f28023013203044c7802300ce02c419e89e108ce23740268493002210744264067804600fc0334099804600fc1478023007e019c0588949091e119c01f88c3009a12e40088100804702642548023007e06a401180ab0182030c4d240ab815602640eb834107d202640558023007e0f242338937018a233c097841d002220f2055c023007e02ac06280c312810266071809903b60f742b6848f0a2215fc0e9823f067a10f426d80d5041200fc22581ef02b1038e01f8023133203044a84099804600fc0e4407584ba1162011c075007e008c03a810f0132038c0618ac9067a09f433240e3813200fc4c5409980ea02c401f828c804701f4011829080fb076c1a0805105a2038c390846f0a56046c2ae407580fa045c52d802387ba15b4247851109b60cf401f81db162a10f404c824509e6035406b81d304120e2c08d8075068616342a084e915be008c081411780fa00fc148407d822e01f4254848f0726195c008841d109501f608b8467007e05bc0eb819502d213641ff828d025a0d04073807d0ade013430284cf10ba030c3a98963096e25920cac95f018629420b7c03f02af250c06189d0822f00fc08b81498952273a08bc95901862912080c12d106900e60fc83730072055a07fc21503a900e60c7803901ed02661ee848f0a1e136c18f408b80062b7c04c403f807e04e401f89d3007e)) (q (ReplayFast.packedGroup 6 0x2c5a00ac2e7040d00060dd801f0046006c02e8223021e00540bd817d026e04d4065821500020094091841b022500960bd817d0046006c02e8135042a04dc065839f044603843c840018002008c161801b00ba088c1028790803f008c00d805d000205ec0be81bb026e0b0c14e82a3004606bc000817b02fa006c02e8137058606b401d80cb01661e4200dc01f0036008c000826f04ce087c14e82c30049007e0118001003606bc00f8791059e0a8c159803b0d9900f6040856901f5006e00f802300021e440d382cf002a0fec171806100ae045420f803d003603dc37783410e3d00f638c80490eed007e3b3804d0e621e440118045007a04540d3841f035e007a024c79100020b3c00a80fd01ee12543f3403d80921c9a01dc1550029008e1fd82df00031e44044801504de099c00080cd007a008c023803b043e00941cf80e48077022400080cd0ecd008e0448001019a1d9c000802300b61cc2011c0890002111c011873d035e057a011c001002a008c0498015004600ec1a987bc80770004165839f007a012400a879700362c42000c03d0b2e0004169879a80030004044801500d2069c032803b01b6037c06e876702f605f402c82770f4203fc3c5403b807601aa032c17d02fe01942dc40698112000439887670f361e9400a8017097214ac39085df043a1b3419c82e505d20a8c05f829d0fc101960c0817f0b8e01a42cc403b830205ec0be803b0bd601a42d3403b830205ec0be806f00da166a000c1a7007a0124000803b05a60a5c3d8403b87ee0d2c024818102fa1fcc1188143068208e42d040018f36060401d817b00ca028c05282e500020b4c01e4001802a004c000818102f605fc07a8711057a14dc56f82850546010c0c5863f01b61752032c01500261c4400280828077005400b873b00ca1d0400a801700261c2c0bf8181000a00ec0c9872d00361ce439d81950079019600a801700261c2c04287250e5a01943a44195834610a404c41558026005c385403d830205f401e872682030e9c080406b830205ec0be86330bc201ac2d241238fc2088c3b640e58286005c0aa812281c30fdc1a2801502f605fc1a1833d0a96144425c81d501c203942e141138a1e074c0ed87fe81eb00540bd817f01c203942e04093835e1cca044c3f702fa09bc13382210f160d2c07a80890f221edc3b387b10432050c1a0861681131e4407a83f7069602243c5401f83be007a044c09304de09d40f1801504ce088401280cb030205f43938057011204540d081130aaa1c42089c4fd0f62076c1a08b0b02261a3a07ac26f037606541338221004a0fc40bd817d01e906ee010879081eb04d40f780f503761c9c01280cb073e00543c8879b0e620b4c00b8ae484470314111423d803212d208ac00d022907be0bd817d00ba07bc09b422382f605f4111423980da17fa00ac0150ea5088e1da805d026d007e03083f707f6007a106c33d0c91081611187c0810b06040be800d010907be1da83b9032903de1fb83fb051603da08ac1a7083d005600a878a81ef0ae42ed40b3859e1b3200ac01501ee16dc061817b02fe03cc0fc80b30fd503d602c81ee81670ffc3f2401581ee02cc00a8083830205fc3b9401581ee16dc06183f704ea05ec1fd827902fe0ae400a843901e607ac041818b086a118c2094083831a064c0418770802b03dc00a80c302f605fc32980f4807b069c044401584de099c012821f02fe05ec07b80c302fa04dc0128005030216dc0798115007a07ac02c8045042a0054384411587ee06041fd817f0ee60ae2089c27504de09e4133878504321d9200ac01500321c2a059c0b306da1004201881481ff2c4425a839f0a1e03fc01240f781ee044c0bd817f03f2018c07940f782260a2c1fb83f102f605fc1ba80f703d6081406081150806206208ac2390afe09bc133850f15ee045410642398806200a106c32506460d4419f8818840b0fdc1f8817b02fe2c020e1c34d0ef9044e08981c3018208140bd817f041a03cc07a81eb069a07442878af706420cf43ec420d818205ec0bf80f3055603d2089c767040a044c0e1c1db03ae1e0208ac39f0385044e137827503c60fdc1a38113067a0cfc3ec411382f605f43048639022a044c57c42058fc2083440183ff0ff906560ca817b02fa09bc13382050442017409a419587e2065210ec2d5043908c63f982970fa108360bd817f02b20dcc07a420587e209bc1338221077600920f7c17b02fa09bc13384a481270fc41df809283cf2c2c1a08b1f0511024e0498024834f09bc13c81a68387087c01241c183de11720dec18f038606420ddc05500ae0efa0d4c79502df10043d440d18f1203440ed87ae81a307ac3c4820501a105ae19f816e82a7199c180415186f60de41c7829c829b0e34184414980960b4c15f41218676192208ec38d045101d619d8074823701744c640b180aa02c2071c30f01c503be2068356819b017424640c980ba0caa058c45507621112041c1d702a1008e0118083097e0a32041c02306a6020c05882fd10be032442540b1897a218a041c023062207ac041833b060a11cc167804507c60472041c35301f6275c47b802103060cf452d88b303ae06ea011c02306aa020c09680b10356033400980ef079e10cc07389ce819b07b41aa853f10c502c61aa81ed01f623dc19d80e70241) (ReplayFast.packedGroup 6 0x71604f8a2e837718dc0dd41c39086004446a41c18cfa20ea0ddc0e1066d06ce0d9882d002e20e20d9c0110026231a0d7c265062211ec26541ad804228a20afc15f067a2a3a0a4c4b90a7a0b4c37b8148834b069451841a791de23cc01a88c483472ac405489828343215c065885e8333014402681988083007402040d1803a0342091c01d0245066e1b0806c832f0adc13d407b86ce08ec197404189d60ecc03d83650081021e027808682ff004c0f44117933e05f44c6811702fe26820cac1b30cfd062e008804f03d106060ec808682ff267407389aa822f269408b899f02e604c20bdc4fd0a1e073a0bcc011060d05d60278011019505ce010814282df013c06540ef854e03ba0b6c2a7050d059e1a0811282bb0dac061833082b30f6422c414f83ae0eb206fc3d501bd04e61108b50826326a420089a0825708640e940b985de02e2032c065065d029e02d80a702f60a72020c23700821b72094c36f02dd031e29e80c6824f0cfc0ed854881e318dc078829e821f005c009882a81e30abc02440ef86760a42076c43d047e08040e040d982720a041fa400d801a2c8a065c4b109721484063c52b166903060d188b0806700cc07940bb85e6012205cc2f7009102d606580488167041c10883e6813b0e8c1d28a88810f004405a407784d208641f74073809e01be00883f8805b075c1ca815c803b00740108a2e803b0084031802d00ee007404380ef03ae01cc18d81e506ee0d242a5856f00de03043ab875b12f225f419f81a5064210f421f83cd069a0e0c1e283ff053e0d64202854d0d5210c4256406f8042031c0ac83ff13790076016807700de008403189af14ea079453580c503ba057c096834907fe21a453b8213003901de01080f100de2772016c02d00ee0274087831b024e008404fc3ff146502760108442805b01dc010844300ee063c205802d0812064c0108a310042018c5a7833f09fa2bdc190834d07fe115c14f8a98805b008403189eb128e05640164077804201bc50a40738042018c513406f8042018c513806f00e60084059840b0566131c04f834d06d201dc318850b160a027204fc02100de01cc05982b3080e0abc06c810903ca02e404f8877155e01dc0eb80fd0892174204fc02100de02cc20584c700e60acc28f81a101720a8406280d9000e00240c7818d04a6027c0fd826b076e22a401081a3145902e6150802100de01cc05982b3080e102c26382af055a115c22982570aa601941978339146207640898856816701bc010829f06d202cc0f68a32816701bc0398021053e0d341b4812d00ee18c42858b0500420276076885680ef21dc557801301fa07b40eb851880e700844f981db018a264403189eb025a213c009807305420a7c172840b031e06340f581b10b02020402888df08ce27b2039c0fd00260d341b489f503da137c2bf406f804201dc4f981db004201dc037806313d607b44fa8213025a213c03989f3067e07941a4801c80ef01cc03781eb004228c40108063144e07640c7819308160a7c1a6818709fa2bdc33a4073804228aa037c021145601bc010806300e628c4318850f09b2076419f825510ad01ce0eb8a27015a070c1c4406f804201bc42789f30166076c089406f8042018c09689ea805b0ffc4fa402b82e605e40ba85bd0b2a16cc015802d025601cc0a7826304da05b41f680ba805b05d42d9807704da098c01581790b2a05cc2de806f005a059c0a580b880ef05d42d9807702ea16cc0bc859502e616f403c809d0252002a04ec175026216ca015c1790b2a05cc2de809d035200ac15040f983f203e2011c3ed004500d60618034811303140444037863200dc0e6417d880226a20bdc38f063201220b7c35f0091057e19f834114dd019e0338a7f03ba277a033c1d700cd05560278a1882a70724256404187be010209fc3cb03a504e625c852f0a7a054c1fa40a7814a120c05340b184b20f82056c0b1015a294a075c4db0add034602d806a812f0cfc09c4091861e0c64052406f82de1e5404880a90f3d00ae015870f005b0344188402b82de1e54048879f06d61d44009835b069a05dc0bc817301d6138426e868b098600b401582a3032604fc0aa809700de1cba04bc17902e6025c0d8818c82ab05bc14e8794827f05bc29a8794812302443c740d3897207ca04fc313013d024609f879501a6136c048413f827e0cf406984d70a4e0e1209fc34d067a0824069c33d01a5043607983630219015602a813e82a70a6418e82c0829b001c0a1c369026b0cdc19982a10c6e0f5c325804880db015c036412380ae01aa08ec22f14b904560108a2c82270744211825481ff04dc11a8076813f027c0e240f78c4e07d412c80f281eb0b640d183ea81130ed40448336804b0db401240e581ca26141b58ab281cb0da41b6897e81130ed402e8089066903861eb82fe815f0bac02780ae81bf0e3c02440dd8ac21c1a06dc9cd1476068c45540cb86de0a82059c65d13de0d0450540b186820cfc51540ad867a28c2054cb0d015a0dac1b083d70c6e0122049c197033600ea000c00102390226000814c810b00040a94083800202c2037c00105e101b600083ae80d700041c84035800200d2034c00107550196000827e80c3000410d4049800208a201dc001044d00960fc8424804701640b280a8803f0da4592401b85d2))) (q (q (ReplayFast.packedGroup 6 0x291452b8a1b006a143c570801514a1019e0158007022e093c13e828d00ce143c01a825c80cf01445708af7096a0a4c103403388022982015c043000e00ac019824f00ce0d4c146827d08021a1c1cc8a1e80cf10044af403383ee01640b0809503f2047c00780f9012600cc1b880a505f60c341dd820f0131001e0338a39000e019c52189a1142e05ac51f40678086001c2008a1f14c626a40b58a5e80871004528402b880200aa018c08d13f1003e0188094800f003c51e824f0086003c528800703060254033808181d228ba021c00f008628f2033c97110de12f45394043801e00ae2018a60801f10040078007030602540468a390056010c1cf806701022a0453e809714fd02061bb8327144d00ae0468a39033a041c0fb84410aa60d240f28067005621ac4b48a6b02be03f4042402b80560ddc2a5852b144e0cf4190832305120a1c3578381079a0f0c181849d085a054c34180a1038d010e02d82cc801f100404040079632001c021800e800f001c0078b1881030ffc5204043833e0c4402184cb036a016c59f8081014204e413580b9032e07ea040c2e30591010e1f982b5016e042c02140078996067c00380b90ba60adc040400780b606fc00382c88133058402c80ff0935008e150802302a102560b081f901f207c4086408d849e023401fc001139900160268219074a004401f84b5085e152c28784ef000a1932046c24f139a04b44e4824f139a212c4e589d1067a023424780fd09b604cc4eb409180060122029c05902c2014c04880de811b250c1ff841713b1022e12789cc810b079403383490b990206082804280a71c1c007816100a6126c06e823500f2088412680a2806307e40ad811f010206f401880f702c206da040c1f9023e00c4079407d867e01f2035c82f002e0702034c04f030101961d0818a80bf12a401b4055806e12a40e24037800200dc4e8805503ae02b41f440558002293a025c037022e00044e881d706ee0264527404180b200040df82a1014a05940a84037800228aa002c125019e04aa000c001000a0dac15082f901e10016002836900021304078401f809622a2003c31705c500160028a1f000a257c0028a2f025a298452f886103da27540eb8166800b025400283ff1466276452e8a4d04662992002c1ab0001000e17686fe8003000c50f80010006053404a4003800623d400189d500060014054895e800b000c00f8001006e001c002806b029a2b540328089138900de001801f006e046404489a8806f00040038005003e01ac00180370112271a01bc1ed00aa03ea00fc003003e2922001c003008100260ec847f01e9000e0008003029a022a001c001000605340548248800700040018009006e0ffc0a68065011226b201bc14d01610026000814d003e00da001c14d000e001400f806b006d00060008a1f003a050c04a40018002275400080090636055c000814301150006004800300020074005895f06d618dc58682f3058a02140ae40018012000c000801d02862c8400580b1013e0ffc4d6821912c6117c58682a3058a29940ae81d9067208940bd4009801223d40048041803a050c1ff88f88013000c000804100be00740a1800b008a046c10c800913b1017e00e805e80cb005c0268219029d017e00b800b008a0fe2020c01d0286052201ac2190b95002600b808c8007007c4e7805f001206bc061801f12b2007c01a812f018a045c0cc804105420b9400b8081000606c427b81470319017e00f8143007b292401bc3ff1499002602f80c3003e2564317805f022e007c020829f05420b940d78009139e23c41518065002e00f404084b5083206c427e82cf031a064c01b82410309010600f834d06d20102032c04d11e1017e3178117003e017c0c8828b06d6019202fc143003e010402ac34d0269010601a80fb143207b4526403d953a0ffc5504001808200f400f8143006a002c09a80a90002007c145805f00aa019607283ff1305015605f83390002007c00b8a29115a11b452340018246000401ec01f03590006091801f028618bc000803592420ffc4924001822e04d41b2834d003e0a2c01a803d05ca0a741568000806b03941ff81a280030004034401f80aa007c03280c7142a008401a80ca818f013c4754035825a00d40d94065943a007e00f812d006a0a2c4ae8065022e25540288035025a25740b980210196070c1ff803512bd019618d80c5034e25540ba8836803f04b400f8065022e274c4e5805105a20084063853b072e11da032c0c513a6043c46d816f1395007e0e5801f06d218dc1a58064803f0384096801f022e0714028812d05a2043c29d401f817e007c19c8115009e0a944764115821e2c941a680c5019606843b08a3281c3047408a8142805705dc015405580aa038408b4101848e05a2070c10106d60a7c15182a1082e18dc17282bb01c2057419c8149040e14dc56f8287142a28cc1018a2e82030aec08081af86d2078431b80e100f60bfa080c1c902920e9c0d78a1f12be086408041af815e092202ac0c50286072406282bb00aa0dac0c8c1bb054101560628143035e01520a4ca6301630ffc5344055818a04d41a6804f028607140e68249002e073c0c880b1167a0ffc12588650b3e05241cf80551169073e1a681eb07fe161443241cd809e287c430895f0ec229820e4c27311f1) (ReplayFast.packedGroup 6 0x28ea004c0010029001e001800703ee004c0688009001a005c0f5818f0022125c226401783ae00045138859022600561a08a3e80130004455800301a2290c51d8a27001228fa009c95f080200044ab401180f60d9c0ac400f803a060a006c01d0019002e0178002800f007c0014005800e000e001824f002a005c008800f00060014026828b001609c4098400b808e002a008c011001e000c50d801b142a055400c84b90a7a00840098a82804312e40388a188037286c50a8021001a287400c80ab114d004e17480d90035004600180330085003e001825d002a008c00180190022003c14680028023091c0ff400f8022022401180270006003c021828b0676004c0d488670e260fd40ec84bb0a2206240c38ae70c6206e4115821703fa134a007c0030912009c0118a35001e28b2009c2a703b2004c19d82fd01de04842958527069e14442828ae701da18c2013c011000603241dc805d0c1e0a2c1e982368047012c00140118022005e12e80028023004400ac35d0005004e19d816c8023000c16d817d00050016001823d02d1000e0118003142e000c47780110006001400b8a368023000c0028035146d001600a8003000a00440098a43004e09c44d0402780ae28fc4d08a27076a03140ec8027042a04f451d81410682181407580d6804f0d040134013800600140098015000600140088a43147e2684513802100ae000c00a81d9144e28e40f283490676009c10a8a3b08fe049c356839f00fe04f2013c1d915ce04fc287847f09b214a401684b301aa00a443e4011800600140088013801a00845134011802a000c170804d10b205e451f40058006001418881eb147e036c28f400580060014455400f83b20ddc2b7807c800b000c42c8047030228fa001c00511d60014000800f000604b442a8a1900ca286a001c003000a287c1ff8a23042602ec05a400f800a00545124005800a000401d4005802a0014008800f0026009c01b806900ca2b4a013c00109522af2009c12d00be2202007c011000a0054009800f004e05c401b4027802a00140088013000204b425483ff1582105c10989810212075c07e8abf03ca0d2409d4013825a003c009803700aa0e840738417015e2102009c001095221fa007c0010952003a008c005025a000400a8013002221d45568065153900460028001002604b400a8027002205c40008013025a0ffc5508417042625d408481d701fa2a7c0f28349067e1732008c01102022a8a013c87310f6015402783a10882009c0f44005800204b40028a51000204b442e8031115e01bc02683ff134a00e452a40318002011c0c08a52800b00542548857006222a451a8005133e071401cc213010500c642b8047030228c2013c06b082e21e200ac015142e00544758027025a215450c8a150002286c50e801108f9009e5108a1511d6000450d812d000621540088027133a032417980311446084c0244027809a034a00ac01d0046009c00a88ef146e00d400bc04f07f2005c4ab829b04a100d60eb808710b100560008015025a12a401c88ed00e628a2013c02711de289c0eb8a3f06820ddc2958289059e03344d0804d0302216400680351155009e0008027007723cc25488ec804f00040eb812d000600e40f28349015a01bc023803b00da066c10982af0166099434b85cd017a009c2d4403b800222bc25488a88073000442b84a910b900d616c8a3a805f0974031802f0306093c2008a2f14b222c406082d903ce297a017c24f0802218451781d706ee14ac2668a5e80570004128401f800e000401780010055001e01c81ab000e0052009ca9b006e29ba003c0070026007c50e4013945a001e01c803d011e001c0108023025a215c10981090042255450a81d70069001e0038039007a008c096801305a2023c00f895310aa03f424a8a20803f008c2548038802706ac2548a18800f010401e8039000e008c50a819d03ee065401d812d10ae023c4aa801303ae0fe41bb804500a2007c2a581170296018409e839f0349010601c81ab145100f601c822d007a01540a2403d807206ac01e4039807228e402180398072285c12e8039808200e451b89cd147628fc0ec8a2706760fa2025c40114bd0106019824e807300e451c80430073022c0208a1700b6289c01c8a3e80830974019808a807307641bb8074806710040404007803a001a017c033148100ae1ff84031479005650d80371489003e56180371521002e20088b0800f001c005800f14a2286c0258a45022200e426082f5014e040a007c0070016286c01b80151489002e01180070056002c0178039025a045c007809d098a286442a817f12a5003e08b84a903ae28a403b8a348017001c02c800b005e003c015812d0046010450c8a2510aa254c1d08a15067a0d0c2a084d5086e2882020c007025a0164005802f001e02cc01184a903ae255442b803581fa07941a480ad0b9900be003802b004600bc0a2403187fe287a017c055007900ae003805b05ea040c14e802b01c604a400382f5053a0a8c081834d041a0712015c007002b005426082f5053a040c1c78090804702344ea401582060bd414e838f00b62c640208163005e0054011820b06f201e404d83b1026d005617a829d00a6040a003c015147200540038031148628dc50b83a1144e075c1474015800e00ac08b806713a2)) (q (ReplayFast.packedGroup 1 0xac0008025142e002c01f8001144e001c0018001146e22ac16981d700120df2001c001000e28dc0018013001e289c42c81d70012095426b85270e42) (ReplayFast.packedGroup 0 0x50016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17133 : (runProg 6 (evenMask 217) (s17133,get4 s17133 0) p17133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h114 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s17133 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6644 u122 122),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1420 32),(R (R Z7543 u82 82) u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u51 (R u49 Z2587 49) 51),Z5097⟩,⟨⟨Z291,(R Z6859 u119 119),Z291,Z291⟩,⟨Z1723,(R Z7704 u89 89),Z1723,Z1723⟩,Z3175,Z5511⟩,⟨⟨(R u10 Z569 10),(R Z7120 u89 89),(R u10 Z569 10),(R u10 Z569 10)⟩,(R Z2028 u119 119),Z3510,Z5868⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7370,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2247 48),Z3868,(R (R Z6390 u82 82) u122 122)⟩⟩,⟨⟨⟨Z149,(R (R Z6719 u21 21) u85 85),Z149,Z149⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R (R Z7640 u21 21) u85 85) u89 89) u122 122),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u51 Z2792 51),Z5146⟩,⟨⟨Z346,(R Z6951 u82 82),Z346,Z346⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7746 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u48 (R u32 Z3283 32) 48),Z5625⟩,⟨⟨Z634,(R Z7148 u119 119),Z634,Z634⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3632,(R Z6020 u122 122)⟩,⟨⟨Z1095,(R (R Z7425 u21 21) u85 85),Z1095,Z1095⟩,Z2312,Z4761,(R (R Z6466 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6776 u122 122),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z7658 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2999,Z5263⟩,⟨⟨(R u65 Z443 65),(R (R Z7031 u119 119) u122 122),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7801,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3339,Z5716⟩,⟨⟨Z671,(R Z7304 u122 122),Z671,Z671⟩,(R u10 Z2156 10),Z3697,(R Z6150 u118 118)⟩,⟨⟨(R u32 Z1221 32),(R Z7469 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2346 u110 110),Z4928,(R Z6506 u89 89)⟩⟩,⟨⟨⟨Z247,(R (R (R Z6825 u21 21) u85 85) u119 119),Z247,Z247⟩,⟨(R u32 Z1642 32),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 Z3086 116),Z5432⟩,⟨⟨Z520,(R Z7086 u82 82),Z520,Z520⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3425,Z5792⟩,⟨⟨Z761,(R (R (R Z7340 u21 21) u85 85) u122 122),Z761,Z761⟩,Z2224,Z3823,(R Z6284 u122 122)⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R Z7514 u82 82) u89 89),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,(R u112 Z2434 112),Z5058,Z6574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6676 u118 118) u119 119),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1432 32),(R (R Z7548 u82 82) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R u114 Z2669 114) 116),Z5120⟩,⟨⟨Z297,(R (R Z6878 u119 119) u122 122),Z297,Z297⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7711 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z3208 u110 110) u118 118),Z5541⟩,⟨⟨(R Z613 u74 74),(R Z7126 u89 89),(R Z613 u74 74),(R Z613 u74 74)⟩,(R u48 Z2048 48),Z3553,Z5872⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7380 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2260 48),Z3874,(R (R (R Z6449 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z161,(R Z6734 u82 82),Z161,Z161⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2797,Z5183⟩,⟨⟨(R Z352 u67 67),(R (R (R Z6972 u21 21) u85 85) u98 98),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1843 u52 52),(R (R (R Z7763 u98 98) u119 119) u122 122),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u112 (R u96 Z3309 96) 112),Z5634⟩,⟨⟨Z645,(R Z7155 u122 122),Z645,Z645⟩,Z2113,Z3639,(R (R Z6056 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z7430 u21 21) u85 85) u119 119),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2332,Z4831,(R (R (R Z6477 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6789 u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1582 32),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u51 Z3007 51),Z5267⟩,⟨⟨(R u10 Z471 10),(R Z7058 u98 98),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7824 u118 118) u122 122),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3384,Z5728⟩,⟨⟨Z695,(R Z7312 u82 82),Z695,Z695⟩,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z3704,(R Z6158 u122 122)⟩,⟨⟨(R u96 Z1241 96),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2364 48),Z4980,(R (R Z6522 u89 89) u122 122)⟩⟩,⟨⟨⟨Z261,(R (R Z6829 u89 89) u98 98),Z261,Z261⟩,⟨(R u96 Z1647 96),(R (R Z7687 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3109,Z5457⟩,⟨⟨(R Z533 u9 9),(R Z7093 u82 82),(R Z533 u9 9),(R Z533 u9 9)⟩,Z1990,Z3434,Z5812⟩,⟨⟨Z772,(R Z7344 u89 89),Z772,Z772⟩,Z2229,Z3842,(R (R Z6304 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z7519 u82 82) u89 89) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,(R u48 Z2471 48),Z5063,(R Z6592 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6688 u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1456 96),(R (R (R Z7561 u82 82) u119 119) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u116 Z2674 116),Z5133⟩,⟨⟨Z302,(R (R Z6889 u21 21) u85 85),Z302,Z302⟩,⟨(R u51 Z1775 51),(R Z7717 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z3236,Z5602⟩,⟨⟨Z620,(R (R Z7134 u98 98) u122 122),Z620,Z620⟩,(R u112 Z2064 112),Z3561,(R (R Z5982 u21 21) u85 85)⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R Z7401 u82 82) u98 98),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2274 112),Z3881,(R (R (R Z6454 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨Z181,(R Z6743 u118 118),Z181,Z181⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7649 u21 21) u85 85) u98 98) u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2843,Z5192⟩,⟨⟨Z378,(R (R (R Z6978 u21 21) u85 85) u119 119),Z378,Z378⟩,⟨Z1853,(R Z7772 u119 119),Z1853,Z1853⟩,Z3321,Z5648⟩,⟨⟨Z652,(R (R Z7167 u119 119) u122 122),Z652,Z652⟩,(R Z2131 u97 97),Z3656,(R (R Z6122 u21 21) u85 85)⟩,⟨⟨Z1148,(R Z7437 u89 89),Z1148,Z1148⟩,Z2336,Z4904,(R (R (R Z6482 u21 21) u85 85) u122 122)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6798 u82 82),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1602 96),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3035,Z5306⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R Z7063 u118 118),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1930,(R (R Z7849 u119 119) u122 122),Z1930,Z1930⟩,Z3397,Z5734⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z7317 u82 82) u122 122),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z2203,Z3758,(R (R Z6245 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7505 u21 21) u82 82) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2405 48),Z4988,(R Z6538 u98 98)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z6837 u89 89),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1651 96),(R (R (R Z7692 u89 89) u98 98) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z3131 u53 53) u57 57),Z5462⟩,⟨⟨Z539,(R (R Z7110 u21 21) u85 85),Z539,Z539⟩,Z2010,Z3452,Z5819⟩,⟨⟨Z777,(R (R Z7349 u89 89) u119 119),Z777,Z777⟩,Z2234,Z3854,(R (R (R Z6354 u21 21) u82 82) u85 85)⟩,⟨⟨(R u83 Z1394 83),(R (R (R Z7527 u82 82) u98 98) u119 119),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R u112 Z2476 112),Z5070,(R Z6612 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6702 u122 122),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1485,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1485,Z1485⟩,Z2750,Z5142⟩,⟨⟨Z326,(R (R Z6934 u21 21) u85 85),Z326,Z326⟩,⟨(R Z1787 u33 33),(R Z7739 u98 98),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R Z3262 u119 119),Z5615⟩,⟨⟨Z627,Z7138,Z627,Z627⟩,(R u112 Z2074 112),Z3616,Z5994⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),(R (R Z7408 u82 82) u122 122),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,(R u112 Z2286 112),Z4742,(R (R Z6460 u21 21) u85 85)⟩⟩,⟨⟨⟨Z187,(R Z6768 u89 89),Z187,Z187⟩,⟨(R u96 Z1558 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2959,Z5240⟩,⟨⟨Z400,(R Z6985 u89 89),Z400,Z400⟩,⟨(R Z1866 u98 98),(R (R Z7791 u119 119) u122 122),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3327,Z5678⟩,⟨⟨Z667,(R Z7296 u89 89),Z667,Z667⟩,Z2136,Z3665,Z6134⟩,⟨⟨(R u32 Z1212 32),(R Z7446 u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2341,Z4912,(R (R Z6492 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6820 u21 21) u85 85),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z7678 u21 21) u85 85) u118 118) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3051 u115 115) u121 121),Z5368⟩,⟨⟨Z512,(R Z7072 u98 98),Z512,Z512⟩,Z1943,Z3418,Z5746⟩,⟨⟨Z738,(R (R Z7335 u21 21) u85 85),Z738,Z738⟩,Z2214,Z3764,(R Z6254 u98 98)⟩,⟨⟨Z1316,(R (R (R Z7510 u21 21) u82 82) u85 85),Z1316,Z1316⟩,(R u112 Z2430 112),Z5008,(R (R Z6558 u98 98) u122 122)⟩⟩,⟨⟨⟨Z284,(R Z6846 u98 98),Z284,Z284⟩,⟨(R u96 Z1655 96),(R Z7697 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3156 u117 117) u121 121),Z5478⟩,⟨⟨(R Z564 u67 67),(R (R Z7116 u21 21) u85 85),(R Z564 u67 67),(R Z564 u67 67)⟩,Z2021,Z3491,Z5848⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7357 u98 98) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2238,Z3862,(R Z6370 u82 82)⟩,⟨⟨(R u83 Z1406 83),(R (R Z7535 u82 82) u119 119),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u112 Z2484 112),Z5078,Z6628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z6646,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1426 32),(R Z7544 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u51 (R u49 Z2589 49) 51),Z5104⟩,⟨⟨Z294,(R Z6865 u119 119),Z294,Z294⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7707 u89 89) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3176,Z5514⟩,⟨⟨Z590,(R (R Z7123 u89 89) u118 118),Z590,Z590⟩,(R u48 Z2041 48),Z3512,Z5869⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7373 u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u48 Z2248 48),Z3869,(R (R Z6392 u82 82) u122 122)⟩⟩,⟨⟨⟨Z150,(R Z6720 u89 89),Z150,Z150⟩,⟨(R Z1515 u89 89),(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u51 Z2794 51),Z5147⟩,⟨⟨(R Z347 u67 67),(R Z6952 u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1818,(R Z7747 u98 98),Z1818,Z1818⟩,(R u48 (R u32 Z3284 32) 48),Z5630⟩,⟨⟨(R Z640 u9 9),(R Z7149 u122 122),(R Z640 u9 9),(R Z640 u9 9)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3633,Z6026⟩,⟨⟨Z1114,(R (R Z7426 u21 21) u85 85),Z1114,Z1114⟩,Z2313,Z4763,(R (R Z6468 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6777,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z7659 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u51 Z3004 51),Z5264⟩,⟨⟨(R u65 Z447 65),(R Z7054 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1899,Z7802,Z1899,Z1899⟩,Z3351,Z5720⟩,⟨⟨(R u10 Z676 10),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3699,(R Z6151 u118 118)⟩,⟨⟨(R u96 Z1232 96),(R Z7471 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2350 48),Z4930,(R Z6508 u89 89)⟩⟩,⟨⟨⟨Z255,(R (R (R Z6826 u21 21) u85 85) u122 122),Z255,Z255⟩,⟨(R u96 Z1643 96),(R (R (R Z7684 u21 21) u85 85) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z3101 u122 122),Z5436⟩,⟨⟨Z522,(R (R Z7090 u82 82) u118 118),Z522,Z522⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3427,Z5794⟩,⟨⟨Z764,(R (R Z7341 u21 21) u85 85),Z764,Z764⟩,Z2225,Z3830,Z6288⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R Z7515 u82 82) u89 89),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,(R u112 Z2435 112),Z5060,(R Z6584 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R Z6680 u118 118) u122 122),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1444 96),(R (R Z7549 u82 82) u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u116 (R u114 Z2670 114) 116),Z5125⟩,⟨⟨Z298,(R Z6879 u119 119),Z298,Z298⟩,⟨Z1765,(R (R Z7713 u89 89) u118 118),Z1765,Z1765⟩,(R (R (R Z3210 u110 110) u118 118) u122 122),Z5557⟩,⟨⟨(R Z614 u74 74),(R Z7128 u98 98),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u48 Z2050 48),Z3555,Z5958⟩,⟨⟨(R u83 Z967 83),(R (R Z7389 u118 118) u122 122),(R u83 Z967 83),(R u83 Z967 83)⟩,(R u48 Z2261 48),Z3875,(R (R (R Z6450 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z6736 u21 21) u85 85),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u32 Z1521 32),(R (R (R Z7645 u21 21) u85 85) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u51 Z2804 51),Z5184⟩,⟨⟨Z353,(R (R Z6973 u21 21) u85 85),Z353,Z353⟩,⟨(R Z1844 u52 52),(R (R Z7764 u98 98) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u112 (R u96 Z3310 96) 112),Z5635⟩,⟨⟨Z646,(R (R Z7163 u118 118) u119 119),Z646,Z646⟩,Z2116,Z3641,Z6106⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z7431 u21 21) u85 85) u122 122),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2333,Z4854,(R (R (R Z6478 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1599 96),(R (R (R Z7664 u21 21) u85 85) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u51 Z3008 51),Z5280⟩,⟨⟨(R u10 Z472 10),Z7059,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7827 u119 119) u122 122),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3385,Z5730⟩,⟨⟨Z705,(R Z7313 u82 82),Z705,Z705⟩,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z3706,(R Z6160 u122 122)⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2401,Z4981,(R (R Z6524 u89 89) u122 122)⟩⟩,⟨⟨⟨Z262,(R Z6830 u89 89),Z262,Z262⟩,⟨(R u96 Z1648 96),(R (R Z7688 u89 89) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3115,Z5459⟩,⟨⟨(R Z534 u9 9),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z534 u9 9),(R Z534 u9 9)⟩,Z1993,Z3443,Z5813⟩,⟨⟨Z773,(R Z7345 u89 89),Z773,Z773⟩,Z2230,Z3847,(R Z6310 u98 98)⟩,⟨⟨Z1360,(R (R Z7522 u82 82) u98 98),Z1360,Z1360⟩,(R u112 Z2473 112),Z5064,Z6594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z6692 u119 119) u122 122),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1458 96),(R (R Z7563 u82 82) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u116 (R Z2679 u115 115) 116),Z5138⟩,⟨⟨Z308,(R Z6890 u89 89),Z308,Z308⟩,⟨Z1783,(R (R (R Z7724 u89 89) u118 118) u122 122),Z1783,Z1783⟩,Z3250,Z5604⟩,⟨⟨Z621,(R Z7135 u98 98),Z621,Z621⟩,(R u112 Z2065 112),Z3579,(R (R Z5983 u21 21) u85 85)⟩,⟨⟨Z989,(R Z7404 u82 82),Z989,Z989⟩,(R u112 Z2275 112),Z3886,(R (R (R Z6456 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨Z184,(R Z6745 u122 122),Z184,Z184⟩,⟨(R u32 Z1535 32),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2865 u52 52),Z5213⟩,⟨⟨Z379,(R (R (R Z6979 u21 21) u85 85) u122 122),Z379,Z379⟩,⟨(R u116 Z1854 116),Z7774,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3323,Z5649⟩,⟨⟨Z657,(R Z7170 u122 122),Z657,Z657⟩,(R (R Z2133 u97 97) u121 121),Z3658,(R Z6126 u89 89)⟩,⟨⟨(R u83 Z1180 83),(R (R Z7439 u89 89) u118 118),(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2338,Z4908,(R (R (R Z6484 u21 21) u85 85) u122 122)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6802 u82 82) u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1603 96),(R (R (R Z7670 u21 21) u85 85) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z3046 u115 115) u121 121),Z5308⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R Z7065 u122 122),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1931,(R (R Z7850 u119 119) u122 122),Z1931,Z1931⟩,Z3399,Z5743⟩,⟨⟨Z724,(R (R (R Z7332 u21 21) u85 85) u89 89),Z724,Z724⟩,Z2204,Z3760,(R (R Z6246 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2411 48),Z4989,(R (R Z6550 u98 98) u118 118)⟩⟩,⟨⟨⟨Z275,(R Z6840 u98 98),Z275,Z275⟩,⟨(R u96 Z1652 96),(R (R (R Z7693 u89 89) u98 98) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z3152 u117 117) u121 121),Z5463⟩,⟨⟨(R Z559 u67 67),(R (R Z7111 u21 21) u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,Z2014,Z3460,Z5832⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7350 u89 89) u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2235,Z3859,(R (R (R Z6356 u21 21) u82 82) u85 85)⟩,⟨⟨(R u83 Z1395 83),(R (R (R Z7528 u82 82) u98 98) u122 122),(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R u112 Z2481 112),Z5071,(R Z6618 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6704 u122 122),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1502,(R (R (R Z7636 u21 21) u85 85) u89 89),Z1502,Z1502⟩,Z2754,Z5143⟩,⟨⟨Z334,(R Z6935 u89 89),Z334,Z334⟩,⟨Z1796,(R Z7741 u98 98),Z1796,Z1796⟩,Z3264,Z5618⟩,⟨⟨Z628,(R Z7140 u118 118),Z628,Z628⟩,Z2083,Z3618,Z6004⟩,⟨⟨(R u83 Z1023 83),(R Z7409 u82 82),(R u83 Z1023 83),(R u83 Z1023 83)⟩,(R u112 Z2287 112),Z4751,(R (R Z6462 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6769 u98 98),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1559 96),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2962,Z5241⟩,⟨⟨Z403,(R (R Z6987 u89 89) u118 118),Z403,Z403⟩,⟨Z1871,(R Z7795 u122 122),Z1871,Z1871⟩,Z3328,Z5709⟩,⟨⟨Z668,(R Z7297 u98 98),Z668,Z668⟩,Z2144,Z3668,Z6138⟩,⟨⟨(R u32 Z1215 32),(R (R Z7450 u98 98) u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2342 u110 110),Z4916,(R (R Z6494 u89 89) u98 98)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6821 u21 21) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1607 96),(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3052,Z5417⟩,⟨⟨Z517,(R (R (R Z7083 u21 21) u82 82) u85 85),Z517,Z517⟩,Z1948,Z3420,Z5748⟩,⟨⟨Z739,(R (R Z7336 u21 21) u85 85),Z739,Z739⟩,Z2217,Z3813,(R Z6255 u98 98)⟩,⟨⟨(R u10 Z1317 10),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u112 Z2431 112),Z5014,(R (R Z6560 u98 98) u122 122)⟩⟩,⟨⟨⟨Z287,(R Z6847 u98 98),Z287,Z287⟩,⟨(R u96 Z1656 96),(R Z7698 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3157 u117 117) u121 121),Z5480⟩,⟨⟨Z565,(R (R Z7117 u21 21) u85 85),Z565,Z565⟩,(R Z2024 u119 119),Z3493,Z5852⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7358 u98 98) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2239,Z3863,(R Z6376 u82 82)⟩,⟨⟨(R Z1409 u89 89),(R (R Z7536 u82 82) u122 122),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2485 112),Z5083,(R Z6636 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6648,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1430 32),(R Z7545 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u116 (R u114 Z2666 114) 116),Z5105⟩,⟨⟨Z295,(R (R Z6874 u118 118) u119 119),Z295,Z295⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7708 u89 89) u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3182,Z5534⟩,⟨⟨Z600,(R (R Z7124 u89 89) u119 119),Z600,Z600⟩,(R u48 Z2044 48),Z3514,Z5870⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7375,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2249 48),Z3871,(R Z6398 u82 82)⟩⟩,⟨⟨⟨Z158,(R Z6726 u118 118),Z158,Z158⟩,⟨(R Z1516 u85 85),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2795,Z5152⟩,⟨⟨(R Z348 u67 67),(R (R Z6955 u82 82) u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1819,(R (R Z7750 u98 98) u119 119),Z1819,Z1819⟩,(R u112 (R u96 Z3300 96) 112),Z5632⟩,⟨⟨(R Z643 u9 9),Z7150,(R Z643 u9 9),(R Z643 u9 9)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3635,Z6030⟩,⟨⟨(R Z1119 u21 21),(R (R Z7427 u21 21) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2314,Z4769,(R (R (R Z6474 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨Z194,(R (R Z6781 u21 21) u85 85),Z194,Z194⟩,⟨(R u32 Z1578 32),(R (R Z7660 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3005,Z5265⟩,⟨⟨(R u65 Z450 65),(R (R Z7056 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1912,(R Z7811 u118 118),Z1912,Z1912⟩,Z3352,Z5721⟩,⟨⟨(R u10 Z677 10),(R (R Z7309 u82 82) u89 89),(R u10 Z677 10),(R u10 Z677 10)⟩,(R (R (R Z2184 u74 74) u98 98) u110 110),Z3701,(R Z6152 u118 118)⟩,⟨⟨(R u96 Z1235 96),(R Z7484 u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2351 48),Z4932,(R (R Z6516 u89 89) u118 118)⟩⟩,⟨⟨⟨Z256,(R (R Z6827 u21 21) u85 85),Z256,Z256⟩,⟨(R u96 Z1645 96),(R (R (R Z7685 u21 21) u85 85) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3105,Z5455⟩,⟨⟨Z529,(R (R Z7091 u82 82) u119 119),Z529,Z529⟩,Z1977,Z3428,Z5803⟩,⟨⟨Z765,(R (R Z7342 u21 21) u85 85),Z765,Z765⟩,Z2226,Z3831,(R Z6294 u82 82)⟩,⟨⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R Z7517 u82 82) u89 89) u118 118),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,(R u112 Z2436 112),Z5061,(R Z6586 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6684 u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1445 96),(R (R (R Z7557 u82 82) u118 118) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u116 Z2671 116),Z5127⟩,⟨⟨Z299,(R Z6880 u119 119),Z299,Z299⟩,⟨(R u51 Z1771 51),(R (R Z7714 u89 89) u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z3222,Z5582⟩,⟨⟨(R Z617 u74 74),(R Z7130 u98 98),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u112 Z2058 112),Z3559,(R Z5974 u82 82)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2269 112),Z3876,(R (R (R Z6452 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z6737 u89 89),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7647 u21 21) u85 85) u98 98) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u51 Z2805 51),Z5185⟩,⟨⟨Z354,(R (R Z6974 u21 21) u85 85),Z354,Z354⟩,⟨(R u116 Z1850 116),(R (R Z7765 u98 98) u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3317,Z5636⟩,⟨⟨Z650,(R (R Z7164 u118 118) u122 122),Z650,Z650⟩,Z2122,Z3642,(R Z6114 u82 82)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z7432 u21 21) u85 85),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2334,Z4861,(R (R (R Z6480 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6795 u82 82) u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1600 96),(R (R Z7665 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3031,Z5283⟩,⟨⟨(R u10 Z475 10),Z7060,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7828 u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3392,Z5731⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z7315 u82 82) u118 118),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z2189,Z3716,Z6162⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2402 48),Z4984,(R Z6532 u89 89)⟩⟩,⟨⟨⟨Z263,(R Z6832 u89 89),Z263,Z263⟩,⟨(R u96 Z1649 96),(R (R Z7689 u89 89) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3121,Z5460⟩,⟨⟨(R Z536 u9 9),(R (R (R Z7108 u21 21) u85 85) u98 98),(R Z536 u9 9),(R Z536 u9 9)⟩,Z2004,Z3445,Z5814⟩,⟨⟨Z774,(R Z7346 u89 89),Z774,Z774⟩,Z2231,Z3848,Z6314⟩,⟨⟨Z1376,(R (R Z7523 u82 82) u98 98),Z1376,Z1376⟩,(R u112 Z2474 112),Z5068,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6694 u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1466,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z1466,Z1466⟩,Z2748,Z5139⟩,⟨⟨Z309,Z6893,Z309,Z309⟩,⟨(R u51 Z1784 51),(R (R (R Z7727 u89 89) u119 119) u122 122),(R u51 Z1784 51),(R u51 Z1784 51)⟩,Z3260,Z5606⟩,⟨⟨Z622,(R Z7136 u98 98),Z622,Z622⟩,(R u112 Z2067 112),Z3613,(R (R Z5984 u21 21) u85 85)⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R (R Z7406 u82 82) u118 118),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,(R u112 Z2279 112),Z4738,(R (R Z6457 u21 21) u85 85)⟩⟩,⟨⟨⟨Z185,(R Z6765 u82 82),Z185,Z185⟩,⟨(R u96 Z1548 96),(R (R (R Z7651 u21 21) u85 85) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2890 u118 118) u119 119),Z5236⟩,⟨⟨Z380,(R (R Z6980 u21 21) u85 85),Z380,Z380⟩,⟨(R u116 Z1863 116),Z7775,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3325,Z5652⟩,⟨⟨Z665,(R Z7293 u82 82),Z665,Z665⟩,(R (R Z2134 u97 97) u121 121),Z3660,(R Z6130 u98 98)⟩,⟨⟨(R u83 Z1191 83),(R (R Z7440 u89 89) u119 119),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2339,Z4910,(R (R Z6488 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1604 96),(R (R Z7671 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z3047 u115 115) u121 121),Z5312⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z7066,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1934,(R Z7851 u119 119),Z1934,Z1934⟩,Z3412,Z5744⟩,⟨⟨Z735,(R (R (R Z7333 u21 21) u85 85) u98 98),Z735,Z735⟩,Z2205,Z3762,(R Z6250 u89 89)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R (R Z7508 u21 21) u82 82) u85 85) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2428 112),Z4993,(R (R Z6552 u98 98) u118 118)⟩⟩,⟨⟨⟨Z281,(R (R Z6844 u98 98) u119 119),Z281,Z281⟩,⟨(R u96 Z1653 96),(R (R (R Z7694 u89 89) u98 98) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z3153 u117 117) u121 121),Z5473⟩,⟨⟨(R Z560 u67 67),(R (R (R Z7114 u21 21) u85 85) u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,Z2016,Z3467,Z5833⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7354 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2236,Z3860,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨(R u83 Z1403 83),(R (R Z7529 u82 82) u98 98),(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u112 Z2482 112),Z5072,(R Z6620 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6708 u122 122),Z141,Z141⟩,⟨Z1508,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z1508,Z1508⟩,(R (R Z2756 u50 50) u53 53),Z5144⟩,⟨⟨Z335,(R (R (R Z6947 u21 21) u82 82) u85 85),Z335,Z335⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7744 u98 98) u119 119),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u48 (R u32 Z3274 32) 48),Z5621⟩,⟨⟨Z632,(R Z7142 u122 122),Z632,Z632⟩,Z2084,Z3619,(R Z6012 u118 118)⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,Z2292,Z4757,(R (R Z6464 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6772,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1561 96),(R (R (R Z7656 u21 21) u85 85) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2970 u50 50) u57 57),Z5242⟩,⟨⟨Z404,(R (R Z6997 u98 98) u119 119),Z404,Z404⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7799 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3333,Z5712⟩,⟨⟨Z669,Z7299,Z669,Z669⟩,(R u10 Z2145 10),Z3670,Z6142⟩,⟨⟨(R u32 Z1218 32),(R Z7451 u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2344 u110 110),Z4924,(R Z6498 u89 89)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6822 u21 21) u85 85),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1608 96),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3077 u52 52),Z5427⟩,⟨⟨Z518,(R (R Z7084 u82 82) u89 89),Z518,Z518⟩,Z1954,Z3422,Z5752⟩,⟨⟨Z740,(R (R (R Z7338 u21 21) u85 85) u118 118),Z740,Z740⟩,Z2218,Z3816,(R Z6274 u118 118)⟩,⟨⟨(R u10 Z1327 10),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u112 Z2432 112),Z5027,(R Z6564 u98 98)⟩⟩,⟨⟨⟨Z288,(R Z6851 u118 118),Z288,Z288⟩,⟨(R u96 Z1657 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3158,Z5501⟩,⟨⟨(R u10 Z567 10),(R (R Z7118 u89 89) u98 98),(R u10 Z567 10),(R u10 Z567 10)⟩,Z2025,Z3495,Z5858⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7359 u98 98) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2241,Z3864,(R (R Z6384 u82 82) u118 118)⟩,⟨⟨(R u32 Z1418 32),(R Z7538 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 (R Z2487 u110 110) 112),Z5091,(R Z6638 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1431 32),(R (R Z7547 u82 82) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R u114 Z2668 114) 116),Z5117⟩,⟨⟨Z296,(R (R Z6875 u118 118) u122 122),Z296,Z296⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7710 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R (R Z3205 u110 110) u118 118) u122 122),Z5538⟩,⟨⟨(R Z612 u74 74),(R (R Z7125 u89 89) u122 122),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u48 Z2047 48),Z3528,Z5871⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7378 u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2259 48),Z3872,(R Z6400 u82 82)⟩⟩,⟨⟨⟨Z159,Z6733,Z159,Z159⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z7643 u21 21) u85 85) u98 98),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2796,Z5160⟩,⟨⟨(R Z349 u67 67),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1822,(R (R (R Z7760 u98 98) u118 118) u122 122),Z1822,Z1822⟩,(R u112 (R u96 Z3306 96) 112),Z5633⟩,⟨⟨(R Z644 u9 9),(R Z7154 u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2110,Z3637,(R (R Z6054 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z7429 u21 21) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2315,Z4775,(R (R (R Z6476 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6785,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1580 32),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z3006,Z5266⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z7057 u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1919 u97 97),(R Z7816 u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3375,Z5723⟩,⟨⟨(R u10 Z678 10),(R (R Z7310 u82 82) u98 98),(R u10 Z678 10),(R u10 Z678 10)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3703,(R Z6154 u119 119)⟩,⟨⟨(R u96 Z1236 96),(R Z7485 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2363 48),Z4957,(R (R Z6518 u89 89) u119 119)⟩⟩,⟨⟨⟨Z257,(R (R Z6828 u21 21) u85 85),Z257,Z257⟩,⟨(R u96 Z1646 96),(R (R (R Z7686 u21 21) u85 85) u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3108,Z5456⟩,⟨⟨Z531,(R (R Z7092 u82 82) u122 122),Z531,Z531⟩,Z1989,Z3433,Z5811⟩,⟨⟨Z771,(R (R Z7343 u89 89) u98 98),Z771,Z771⟩,Z2227,Z3832,(R (R Z6302 u21 21) u85 85)⟩,⟨⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R Z7518 u82 82) u89 89) u119 119),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,(R u112 Z2437 112),Z5062,(R Z6590 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R Z6686 u118 118),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u96 Z1446 96),(R (R (R Z7558 u82 82) u118 118) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u116 Z2672 116),Z5128⟩,⟨⟨Z300,Z6886,Z300,Z300⟩,⟨(R u51 Z1773 51),(R (R Z7715 u89 89) u122 122),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z3234,Z5601⟩,⟨⟨Z618,(R (R Z7132 u98 98) u118 118),Z618,Z618⟩,(R u112 Z2061 112),Z3560,(R (R Z5981 u21 21) u85 85)⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R Z7400 u82 82) u89 89),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2273 112),Z3880,(R (R (R Z6453 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨Z180,(R Z6738 u98 98),Z180,Z180⟩,⟨(R u32 Z1523 32),(R (R (R (R Z7648 u21 21) u85 85) u98 98) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2807,Z5186⟩,⟨⟨Z377,(R (R Z6975 u21 21) u85 85),Z377,Z377⟩,⟨(R u116 Z1852 116),(R (R Z7766 u98 98) u122 122),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3319,Z5637⟩,⟨⟨Z651,(R Z7165 u118 118),Z651,Z651⟩,(R (R Z2130 u97 97) u121 121),Z3651,(R (R Z6121 u21 21) u85 85)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z7434 u89 89) u98 98),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2335,Z4903,(R (R (R Z6481 u21 21) u85 85) u122 122)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6796 u82 82) u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1601 96),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3032,Z5305⟩,⟨⟨(R u10 Z478 10),Z7061,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1924,(R (R (R Z7843 u118 118) u119 119) u122 122),Z1924,Z1924⟩,Z3394,Z5733⟩,⟨⟨(R Z721 u110 110),(R (R Z7316 u82 82) u119 119),(R Z721 u110 110),(R Z721 u110 110)⟩,Z2191,Z3756,(R Z6238 u82 82)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2404 48),Z4985,(R Z6534 u98 98)⟩⟩,⟨⟨⟨Z267,(R (R Z6835 u89 89) u119 119),Z267,Z267⟩,⟨(R u96 Z1650 96),(R (R Z7690 u89 89) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z3130 u53 53) u57 57),Z5461⟩,⟨⟨(R Z538 u9 9),(R (R Z7109 u21 21) u85 85),(R Z538 u9 9),(R Z538 u9 9)⟩,Z2007,Z3446,Z5816⟩,⟨⟨Z775,(R (R Z7348 u89 89) u118 118),Z775,Z775⟩,Z2232,Z3849,Z6348⟩,⟨⟨(R Z1385 u19 19),(R (R Z7524 u82 82) u98 98),(R Z1385 u19 19),(R Z1385 u19 19)⟩,(R u112 Z2475 112),Z5069,Z6604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z6700 u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1479,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1479,Z1479⟩,Z2749,Z5141⟩,⟨⟨Z325,(R (R Z6920 u21 21) u85 85),Z325,Z325⟩,⟨(R u51 Z1785 51),(R (R Z7728 u89 89) u119 119),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R Z3261 u119 119),Z5610⟩,⟨⟨Z626,Z7137,Z626,Z626⟩,(R u112 Z2071 112),Z3615,(R Z5990 u98 98)⟩,⟨⟨(R u83 Z1021 83),(R (R Z7407 u82 82) u119 119),(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R u112 Z2281 112),Z4741,(R (R Z6458 u21 21) u85 85)⟩⟩,⟨⟨⟨Z186,(R (R Z6767 u21 21) u85 85),Z186,Z186⟩,⟨(R u96 Z1549 96),(R (R Z7652 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2958,Z5237⟩,⟨⟨Z386,(R Z6983 u89 89),Z386,Z386⟩,⟨(R u116 Z1864 116),(R Z7790 u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3326,Z5658⟩,⟨⟨Z666,(R (R Z7295 u21 21) u85 85),Z666,Z666⟩,(R (R Z2135 u97 97) u121 121),Z3661,(R Z6132 u98 98)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z7441 u89 89) u122 122),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2340,Z4911,(R (R Z6490 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1605 96),(R (R Z7672 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z3049 u115 115) u121 121),Z5342⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7070 u21 21) u85 85),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,Z1936,Z3417,Z5745⟩,⟨⟨Z736,(R (R Z7334 u21 21) u85 85),Z736,Z736⟩,Z2209,Z3763,(R Z6253 u98 98)⟩,⟨⟨(R u10 Z1315 10),(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R u112 Z2429 112),Z5007,(R (R Z6556 u98 98) u119 119)⟩⟩,⟨⟨⟨Z282,(R (R Z6845 u98 98) u122 122),Z282,Z282⟩,⟨(R u96 Z1654 96),(R (R Z7695 u89 89) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z3155 u117 117),Z5477⟩,⟨⟨(R Z563 u67 67),(R (R (R Z7115 u21 21) u85 85) u122 122),(R Z563 u67 67),(R Z563 u67 67)⟩,Z2018,Z3488,Z5837⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7355 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2237,Z3861,(R Z6366 u82 82)⟩,⟨⟨(R u83 Z1404 83),(R (R Z7534 u82 82) u118 118),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u112 Z2483 112),Z5077,Z6624⟩⟩⟩,⟨⟨⟨⟨Z146,Z6712,Z146,Z146⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2759 u50 50) u53 53),Z5145⟩,⟨⟨Z336,(R (R Z6948 u82 82) u89 89),Z336,Z336⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7745 u98 98) u122 122),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u48 (R u32 Z3280 32) 48),Z5624⟩,⟨⟨Z633,Z7143,Z633,Z633⟩,(R (R Z2105 u9 9) u33 33),Z3620,(R Z6018 u122 122)⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R (R (R Z7424 u21 21) u85 85) u98 98),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,Z2295,Z4758,(R (R Z6465 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6775 u119 119),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1573 32),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2971 u50 50) u57 57),Z5249⟩,⟨⟨Z405,(R Z7018 u119 119),Z405,Z405⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7800 u122 122),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3337,Z5713⟩,⟨⟨Z670,(R Z7302 u118 118),Z670,Z670⟩,(R u10 Z2146 10),Z3675,(R Z6149 u118 118)⟩,⟨⟨(R u32 Z1219 32),Z7461,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2345 u110 110),Z4926,(R Z6504 u89 89)⟩⟩,⟨⟨⟨(R Z244 u85 85),(R (R (R Z6824 u21 21) u85 85) u118 118),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1629 32),(R (R (R (R Z7682 u21 21) u85 85) u119 119) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z3078 u52 52),Z5429⟩,⟨⟨Z519,(R (R Z7085 u82 82) u98 98),Z519,Z519⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3424,Z5788⟩,⟨⟨Z748,(R (R (R Z7339 u21 21) u85 85) u119 119),Z748,Z748⟩,Z2223,Z3817,(R Z6282 u122 122)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7513 u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u112 Z2433 112),Z5056,(R Z6566 u98 98)⟩⟩,⟨⟨⟨Z290,Z6856,Z290,Z290⟩,⟨(R u96 Z1658 96),(R (R Z7702 u89 89) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3163,Z5508⟩,⟨⟨(R u10 Z568 10),(R Z7119 u89 89),(R u10 Z568 10),(R u10 Z568 10)⟩,(R Z2027 u119 119),Z3496,Z5862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7362,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2242,Z3866,(R (R Z6388 u82 82) u119 119)⟩,⟨⟨(R u32 Z1419 32),(R Z7539 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u51 (R u49 Z2586 49) 51),Z5095,(R Z6642 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17133 ok17133)
