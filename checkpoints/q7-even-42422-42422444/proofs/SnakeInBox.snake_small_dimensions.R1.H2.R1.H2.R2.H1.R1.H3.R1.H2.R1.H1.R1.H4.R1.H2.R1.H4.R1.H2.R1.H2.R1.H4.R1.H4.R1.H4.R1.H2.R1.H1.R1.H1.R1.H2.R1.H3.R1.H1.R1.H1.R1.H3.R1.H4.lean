import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37710 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 8560181037701221892104) (lf 90117)) (node (lf 12483674284) (lf 1144046255204073507) (lf 9003056034351061729318) (lf 12483674284)) (node (lf 1695823) (lf 7896125284738862252062) (lf 1695823) (lf 1695823)) (node (lf 1639378441399271468) (lf 1157503178686709768) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 94568470151309) (lf 3277173) (lf 9076743917160580661260) (lf 94568470151309)) (node (lf 16443187381) (lf 6862900447727854010392) (lf 16443187381) (lf 16443187381)) (node (lf 16443416787) (lf 9371864816135868874792) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672243) (lf 141296774512654) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330573028833030774806) (lf 783712101566103580) (lf 747682203089190934) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 7896107267041817853976) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 9298239972726016966702) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523833463) (lf 1157552658589745188) (lf 8523833463) (lf 8523833463))) (node (node (lf 270361) (lf 1135002771931029550) (lf 9076707896060143026202) (lf 270361)) (node (lf 14295867593) (lf 9297996768450533867548) (lf 14295867593) (lf 14295867593)) (node (lf 1827037) (lf 9298086864632337252424) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 137449758998636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3391829) (lf 9076897037348888281096) (lf 1122313)) (node (lf 103915460010125) (lf 6198817656675055681552) (lf 9076743949046417866822) (lf 103915460010125)) (node (lf 999913480378728646) (lf 9298239963929923944478) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140753663492272) (lf 1157552656710696968) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 9961448981879765196810) (lf 3195259) (lf 6125012664882062114830) (lf 9961448981879765196810)) (node (lf 11437512784544570728486) (lf 7379454317788934766616) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65427317907479) (lf 9371927866530652176424) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957162926262) (lf 111061479538710) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10404369013426366930954) (lf 837756396606275614) (lf 891803990382395414) (lf 10404369013426366930954)) (node (lf 16980091037) (lf 9371873814539030609944) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 7822320307239519846454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 1157552658723962918) (lf 2105599) (lf 2105599))) (node (node (lf 125906229502117) (lf 981886979388424227) (lf 8560036937906308562980) (lf 125906229502117)) (node (lf 127008023060679) (lf 6346436652957855711262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 9371927886321861476428) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 9224002615577585745928) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490266249) (lf 3514795) (lf 7305604284502109274124) (lf 13490266249)) (node (lf 3288703017) (lf 8043618164838932889616) (lf 1126015363751706706) (lf 3288703017)) (node (lf 14027432137) (lf 7379508369780556333096) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 891801246301208588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854089) (lf 3506559) (lf 7305658328797149446158) (lf 26939175854089)) (node (lf 3825541145) (lf 6862972505321892069400) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951430) (lf 9372026947921477763116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979483) (lf 738675009941438490) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478164998020239958042) (lf 774711499381112872) (lf 1107996566926999574) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 7895918118056491204636) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 9150666024534118629430) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1157552660871446598) (lf 3416479) (lf 3416479))) (node (node (lf 15503532199) (lf 1135019264605519939) (lf 9076707901557701165092) (lf 15503532199)) (node (lf 15638012103) (lf 6862972508620426952734) (lf 15638012103) (lf 15638012103)) (node (lf 1108013067185733798) (lf 9372026966613175435342) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3440941) (lf 909801896485765128) (lf 3440941) (lf 3440941)))) (node (node (node (lf 24740957888523) (lf 3309933) (lf 9002758782482003574796) (lf 24740957888523)) (node (lf 12550856885) (lf 9372026932528314974224) (lf 12550856885) (lf 12550856885)) (node (lf 133055269994707) (lf 7600896320263237877800) (lf 133055269994707) (lf 133055269994707)) (node (lf 134705544077493) (lf 1157509776159227918) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295670941) (lf 981863889644052496) (lf 8560199055398266290190) (lf 14295670941)) (node (lf 11585104751533025091610) (lf 7379517368183718068248) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885013) (lf 8855337970971087274030) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 1098966830100152346) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696838159) (lf 918828887084392492) (lf 7748380193164053757978) (lf 34636696838159)) (node (lf 1564833) (lf 9297915703657241051164) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 8043735281518988918842) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 1044950573076250706) (lf 3244303) (lf 3244303))) (node (node (lf 128104447402149) (lf 981902372551442467) (lf 7748524314949199642662) (lf 128104447402149)) (node (lf 120410416455883) (lf 7527109338470707314718) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 9298239996915272777818) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506491) (lf 7305649318299359805448) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3260747) (lf 7748542312855034740744) (lf 548875)) (node (lf 1417261) (lf 1144050653250650147) (lf 9076897053841562697766) (lf 1417261)) (node (lf 43435743043599) (lf 8043708244528061857822) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523472943) (lf 738665108095639560) (lf 8523472943) (lf 8523472943))) (node (node (lf 112161730035853) (lf 3252619) (lf 693632409685639182) (lf 112161730035853)) (node (lf 16443154597) (lf 7822131139562495524888) (lf 16443154597) (lf 16443154597)) (node (lf 16443482325) (lf 9150512894450206359592) (lf 16443482325) (lf 16443482325)) (node (lf 140204444672183) (lf 1157560353694859278) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14564139161) (lf 981870486713819164) (lf 1044919782924828694) (lf 14564139161)) (node (lf 4094009373) (lf 9298059816646293913624) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 7379517383576880857140) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800671) (lf 1157560355171254308) (lf 8523800671) (lf 8523800671))) (node (node (lf 1319065) (lf 1135006070465912884) (lf 9002956948562189631514) (lf 1319065)) (node (lf 125358554317000) (lf 8043681221830785957916) (lf 125358554317000) (lf 125358554317000)) (node (lf 1826977) (lf 8855401035659521736776) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 1126035157578367094) (lf 3277083) (lf 3277083)))) (node (node (node (lf 22541666164741) (lf 3490135) (lf 6124958620587021942796) (lf 22541666164741)) (node (lf 3154436111) (lf 7895918111459421437968) (lf 945866979670638666) (lf 3154436111)) (node (lf 999913480378695822) (lf 7600833269868454576168) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577896691) (lf 1157560353292206088) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671497359) (lf 3309947) (lf 8559982882616152113166) (lf 10671497359)) (node (lf 12819292327) (lf 7895963151853741735960) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 9298275998224501112872) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 127554154201110) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073885339) (lf 963857187447529502) (lf 91266713174038) (lf 120409073885339)) (node (lf 4228341791) (lf 9371909843336049639448) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 9150485880549023481910) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 1157559255793827878) (lf 3162371) (lf 3162371))) (node (node (lf 125356406538405) (lf 1135009369000796218) (lf 9224119724561060380708) (lf 125356406538405)) (node (lf 15503843527) (lf 6862945487022662680606) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 9372081008709192351820) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 7305550239107557474312) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 7305649320498383061004) (lf 110512261243017)) (node (lf 7583703081) (lf 9150485859658302554128) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 8043591156435308150824) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 1044923633632083980) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849072136) (lf 711647910458277904) (lf 747675610717143054) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 7822203197156533583896) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 7600878309163263246382) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104218) (lf 891801247240732698) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12684861595) (lf 918826688061136936) (lf 1126035154961088534) (lf 12684861595)) (node (lf 17114325167) (lf 9297870667660967264284) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7822320309438543102010) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1107994370789785670) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531660455) (lf 963883575726948387) (lf 9002956954059747770404) (lf 1035927981531660455)) (node (lf 15638143177) (lf 8855220868584682405918) (lf 15638143177) (lf 15638143177)) (node (lf 62129453998121) (lf 9372081013107238862932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408175) (lf 1125974681820774408) (lf 3408175) (lf 3408175)))) (node (node (node (lf 42332338626565) (lf 3244399) (lf 7748524300655548481548) (lf 42332338626565)) (node (lf 12483739828) (lf 6420169582758764707864) (lf 12483739828) (lf 12483739828)) (node (lf 64327403610195) (lf 8855274917277769089064) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150688575524852891828) (lf 1157515273717448718) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14228553884) (lf 1116971880478695440) (lf 9224281842053018107918) (lf 14228553884)) (node (lf 12685107355) (lf 7896026202248525037592) (lf 12685107355) (lf 12685107355)) (node (lf 16711884953) (lf 9371864819434403758126) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 1125988427864424474) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614550798350) (lf 1080958476085649452) (lf 9076545766473557393434) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 8043591149838238384156) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 9371909862027747311674) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 1108000967859552338) (lf 3457297) (lf 3457297))) (node (node (lf 97318121808009) (lf 1117010363385823267) (lf 9224263840848648126502) (lf 97318121808009)) (node (lf 14631420107) (lf 8043618172535514284062) (lf 14631420107) (lf 14631420107)) (node (lf 8855486620552901755048) (lf 9298276037806919712880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 738665112927502344) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 2483134469) (lf 3457357) (lf 9076707886164538376200) (lf 2483134469)) (node (lf 11068316686594672459788) (lf 7895891089861657165840) (lf 8560199086184591867974) (lf 11068316686594672459788)) (node (lf 5302181903) (lf 8043735266125826129950) (lf 5302181903) (lf 5302181903)) (node (lf 201219084238894) (lf 1157516372826439688) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 43431850270731) (lf 3375481) (lf 909805195020648462) (lf 43431850270731)) (node (lf 12685058213) (lf 9150296712871999160344) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587207) (lf 8855392010868080934952) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323415) (lf 141297579147286) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 32437673631771) (lf 1134992876326379548) (lf 891802890870751254) (lf 32437673631771)) (node (lf 12685107373) (lf 9298077831044803428376) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 7896107282434980642868) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 1157533967026012198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 927841584031490102) (lf 9224416956638909235226) (lf 1351717)) (node (lf 15302557900) (lf 8043744272225569259548) (lf 15302557900) (lf 15302557900)) (node (lf 1810593) (lf 8855419050058031251528) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 5682227753418909384712) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3440987) (lf 747674506507763724) (lf 40134926082057)) (node (lf 12819226791) (lf 7895963147455695224848) (lf 1044946171472969802) (lf 12819226791)) (node (lf 5436448785) (lf 7600842277067709333544) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 1157503178955145228) (lf 16846348531) (lf 16846348531))) (node (node (lf 11745353871) (lf 3416479) (lf 7305649321597894688782) (lf 11745353871)) (node (lf 1515577) (lf 9297915701458217795608) (lf 1515577) (lf 1515577)) (node (lf 135804653068499) (lf 7379535393577343860780) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 134151224066070) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981886983952629915) (lf 1080950779503992862) (lf 909835981346619414) (lf 981886983952629915)) (node (lf 8523341879) (lf 9372080980121890029592) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 8855364996966898057270) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 1125991177113255974) (lf 3227907) (lf 3227907))) (node (node (lf 10846928735012546469922) (lf 1080973869248479299) (lf 891802893421166628) (lf 10846928735012546469922)) (node (lf 57730333745223) (lf 7822176178857304195102) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 9298122896727891165262) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 639585921125171208) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 738667311950757900) (lf 5033271307)) (node (lf 11879702673) (lf 8043708236831480463376) (lf 11879702673) (lf 11879702673)) (node (lf 12470404365078758056002) (lf 7600878305864728363048) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104664576213) (lf 1157559254048997388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6493974569610265067656) (lf 783705503086960656) (lf 7453376396575170412558) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 9150368770466037219352) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 8043618181331607306286) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 909811795781828634) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 1080956277062393896) (lf 7748371185964799000602) (lf 8117414157133615939724)) (node (lf 516145) (lf 6641584557038233780252) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 9150485882748046737466) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 945866983227408458) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128487) (lf 1080977167783411779) (lf 9003056033251550101540) (lf 57727649128487)) (node (lf 1663051) (lf 8043591150937750011934) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 9371927891819419615318) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391797) (lf 7453178234893030866952) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217674757) (lf 3342703) (lf 9076689873965052117004) (lf 42334217674757)) (node (lf 16241868982) (lf 7600761203478323494936) (lf 16241868982) (lf 16241868982)) (node (lf 1531287651155091538) (lf 7822320299542938452008) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 69827109511255) (lf 1157533965415399438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447000599) (lf 1143993478645571600) (lf 9076743918260092289038) (lf 47832447000599)) (node (lf 1532059) (lf 9371765728147973521432) (lf 1532059) (lf 1532059)) (node (lf 52232909905947) (lf 9150512897748741242926) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672121417788) (lf 747687706754334756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 855771900802187406) (lf 1144008871808360492) (lf 8560181047596826542106) (lf 855771900802187406)) (node (lf 2105529) (lf 8043600157037493141532) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 9371927876426256826426) (lf 778329) (lf 778329)) (node (lf 3227927) (lf 141302814310504) (lf 3227927) (lf 3227927))) (node (node (lf 6789194545579406164104) (lf 1117012562409111587) (lf 9002920926362240368678) (lf 6789194545579406164104)) (node (lf 12249052440094493458444) (lf 9371783745845017919518) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727060930637) (lf 88521021857818) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 7305658325498614562824) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1368207) (lf 3227987) (lf 9076743914961557405704) (lf 1368207)) (node (lf 12684992677) (lf 7379400270195359711248) (lf 9224281872839343685702) (lf 12684992677)) (node (lf 114912858300559) (lf 9150566932148176764958) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194609) (lf 1157536164036034568) (lf 7584194609) (lf 7584194609))) (node (node (lf 25840603750411) (lf 3473785) (lf 1098956382188781582) (lf 25840603750411)) (node (lf 34638307581975) (lf 6420223625954293252120) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 9298122875837170237480) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363734) (lf 91270269943830) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50029859659787) (lf 783713199668355102) (lf 90167201529878) (lf 50029859659787)) (node (lf 12685058205) (lf 8043708241229526974488) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 9371927873127721943092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 945847192018108454) (lf 1056895) (lf 1056895))) (node (node (lf 10773132750418740527108) (lf 1116992771199516707) (lf 9224480007033692536858) (lf 10773132750418740527108)) (node (lf 1468220762757849154) (lf 9371927859933582409756) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105553) (lf 9372081006510169096264) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 7748263089678137262088) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342585993) (lf 3408225) (lf 76973061881868) (lf 11342585993)) (node (lf 1450033) (lf 7896026197850478526480) (lf 1044950569519480914) (lf 1450033)) (node (lf 14027448525) (lf 9150368779262130241576) (lf 14027448525) (lf 14027448525)) (node (lf 2056435) (lf 1157509776025010188) (lf 2056435) (lf 2056435))) (node (node (lf 927837191354318991) (lf 3539325) (lf 738668411462385678) (lf 927837191354318991)) (node (lf 8120639543) (lf 7600833261072361553944) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 9150485875051465343020) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302812229816) (lf 137449758998550) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025421) (lf 1134993975837745182) (lf 1107994367903711254) (lf 33537051025421)) (node (lf 12819325111) (lf 6715326497336932417564) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 8043744286519220420662) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1157536168196784198) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 981896874993221667) (lf 7748542328248197529636) (lf 100617059377319)) (node (lf 12101532535098593321030) (lf 6862963501421172195358) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638257831) (lf 9298140911126400680014) (lf 15638257831) (lf 15638257831)) (node (lf 3506473) (lf 693629111150755848) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1155085) (lf 3178861) (lf 7305658327697637818380) (lf 1155085)) (node (lf 16174686381) (lf 8855401004873196158992) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 8855256902879259574312) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 1157562552583929868) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252833928) (lf 927820693310300176) (lf 9002902898769591320590) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 7379508360984463310872) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 7600959373956556062766) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663316666) (lf 1044923634571608090) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915351) (lf 1144006672784883747) (lf 9076536759274302636058) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 7600815248872875294748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 7896134307331279798330) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 1157559258209747018) (lf 3293453) (lf 3293453))) (node (node (lf 89464347826477860678582308) (lf 1144027563506122787) (lf 1125990074984267812) (lf 89464347826477860678582308)) (node (lf 12175256455500821782594) (lf 8043600158137004769310) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136904835899593) (lf 9298276023513268551766) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 9002704737087451774984) (lf 3424567) (lf 3424567)))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 9076707888363561631756) (lf 95118293082253)) (node (lf 1387172460931514421) (lf 6346391613663047041048) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14832804051) (lf 9150485872852442087464) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537923154006) (lf 1157540562485264398) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033067543) (lf 1134990677303123992) (lf 1107963581578444814) (lf 1252047979033067543)) (node (lf 1548349) (lf 7896044216647034552344) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 8855401021365870575662) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 909817295487451172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619609742) (lf 963865983540641827) (lf 7748542322750639390746) (lf 999903581619609742)) (node (lf 9445588753034933305504) (lf 7896044218846057807900) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 9371864833728054919240) (lf 1056861) (lf 1056861)) (node (lf 3375385) (lf 1157562558757945448) (lf 3375385) (lf 3375385))) (node (node (lf 8560118009301034123400) (lf 1144034160575987779) (lf 945847188461338662) (lf 8560118009301034123400)) (node (lf 13758980237) (lf 7896107270340352737310) (lf 13758980237) (lf 13758980237)) (node (lf 1639378441600868428) (lf 141304022384673) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3227975) (lf 9002758780282980319240) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3539273) (lf 891787500258377736) (lf 286725)) (node (lf 1425580) (lf 1144046255204073539) (lf 9224416963235979001894) (lf 1425580)) (node (lf 5436465227) (lf 9298077834343338311710) (lf 5436465227) (lf 5436465227)) (node (lf 8523751503) (lf 88519813021704) (lf 8523751503) (lf 8523751503))) (node (node (lf 112160656195725) (lf 3162487) (lf 9224317869750525509644) (lf 112160656195725)) (node (lf 12685058213) (lf 7379409281792660979736) (lf 12685058213) (lf 12685058213)) (node (lf 16443449557) (lf 7822347321140702724136) (lf 16443449557) (lf 16443449557)) (node (lf 136905775538391) (lf 1098966829294845966) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107210760) (lf 819740898585133084) (lf 891797393312530454) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 8043681219631762702360) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 9298276001523035996206) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243728991) (lf 141298250907684) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270353) (lf 1144009971319816227) (lf 9224281848650087874586) (lf 270353)) (node (lf 15369609417) (lf 9371783744745506291740) (lf 15369609417) (lf 15369609417)) (node (lf 1827033) (lf 9371873840927309676616) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 141304022384748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 9224479997138087886856) (lf 13745036271621)) (node (lf 846773498580074636) (lf 6862900443329807499280) (lf 9224317901636362715206) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 9372026940224896368670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663295664) (lf 141296371859464) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9961593097067841052682) (lf 3219847) (lf 7305604285601620901902) (lf 9961593097067841052682)) (node (lf 93696104730989123407757334) (lf 7527028270378879615000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 9150666016837537234984) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 141300800765974) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404369013426501148682) (lf 900806791725080606) (lf 909818389160312854) (lf 10404369013426501148682)) (node (lf 1564735) (lf 7896161310237346398232) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 7896107283534492270646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 91270270517286) (lf 2105597) (lf 2105597))) (node (node (lf 98967590600869) (lf 981886979388497978) (lf 747687705345048612) (lf 98967590600869)) (node (lf 14430052551) (lf 6420223629252828135454) (lf 14430052551) (lf 14430052551)) (node (lf 1990885) (lf 9372026965513663807564) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 639585915353808904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 7453178237092054122508) (lf 92919001391241)) (node (lf 3288702993) (lf 7527172381168909221904) (lf 9224480037820018114642) (lf 3288702993)) (node (lf 16174948557) (lf 7600869298665473605672) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 909815644810723340) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898505) (lf 3539327) (lf 7453232281387094294542) (lf 44531361898505)) (node (lf 8120639529) (lf 7379481339386699038744) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 9372080991117006307372) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 1157515274522755098) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280076) (lf 783718698635870248) (lf 1126015363751493654) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 8043492070646436053020) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9372026953419035902006) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 108862456561734) (lf 3449251) (lf 3449251))) (node (node (lf 12282355879) (lf 1144026463994478627) (lf 9224281854147646013476) (lf 12282355879)) (node (lf 13490512009) (lf 7379481342685233922078) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 9372062995410194464846) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 945830694041600008) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42333143932939) (lf 3342701) (lf 9076545758776975998988) (lf 42333143932939)) (node (lf 16308953269) (lf 9372080975723843518480) (lf 16308953269) (lf 16308953269)) (node (lf 133055538430163) (lf 7822257249148155150376) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513108) (lf 738668406630522894) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12080873624) (lf 981863889644314640) (lf 909805197302775822) (lf 12080873624)) (node (lf 11585104751533025091610) (lf 7527091320773662916632) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368537) (lf 9150485876150976970798) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084829) (lf 1157559254988521498) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 52228882882575) (lf 927836086473162787) (lf 8560036932408750424090) (lf 52228882882575)) (node (lf 2105535) (lf 7379472334386467536924) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 8043744288718243676218) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 1157552661676752978) (lf 3293455) (lf 3293455))) (node (node (lf 128104984289447) (lf 981902372551442499) (lf 891803992932794406) (lf 128104984289447)) (node (lf 119860593524939) (lf 7600896314765679738910) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835670185) (lf 9372026973210245202010) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 7453223270889304653832) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1161964990027087876) (lf 3293515) (lf 8560199052099731406856) (lf 1161964990027087876)) (node (lf 59926672416805) (lf 1144052852273938467) (lf 9224471006431507546150) (lf 59926672416805)) (node (lf 6375989323) (lf 8855364983772758523934) (lf 6375989323) (lf 6375989323)) (node (lf 201219084517454) (lf 738678858701897736) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 918828892453732493) (lf 3277175) (lf 738668406630432782) (lf 918828892453732493)) (node (lf 2007221) (lf 7895918115857467949080) (lf 2007221) (lf 2007221)) (node (lf 1810645) (lf 9298086847040151207976) (lf 1810645) (lf 1810645)) (node (lf 136905775308983) (lf 1125988427059118094) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454280) (lf 1080949679992627228) (lf 1107970178647539734) (lf 972878685320454280)) (node (lf 8389107757) (lf 9371846792941266337816) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 9371765743541136310324) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 1125990077601628196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319057) (lf 1144013269854748707) (lf 9076743924857162055706) (lf 1319057)) (node (lf 14228750536) (lf 9150485866255372320796) (lf 14228750536) (lf 14228750536)) (node (lf 1810649) (lf 9150548940839411433544) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 1157562559697469558) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 7748272099076415275020) (lf 22541666230281)) (node (lf 11142112670088899641358) (lf 8043492064049366286352) (lf 9002956974950468698186) (lf 11142112670088899641358)) (node (lf 999912930287337614) (lf 6641611585233067819048) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 1125988426656464904) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 3342715) (lf 9076491716680959082510) (lf 11745239183)) (node (lf 16577454263) (lf 8043537104443686584344) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415315) (lf 9372062974519473537064) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 141302814277654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 963857187447791646) (lf 1098969576328445974) (lf 120409073901723)) (node (lf 8523341883) (lf 9298140881439586730008) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 9371846809433940754486) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 1107976778603741222) (lf 3187075) (lf 3187075))) (node (node (lf 125356406571173) (lf 1144016568389681187) (lf 7453376408669798318116) (lf 125356406571173)) (node (lf 1035945575865450695) (lf 7379454321087469649950) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1908965) (lf 8043744299713359953998) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 7453124191697502322696) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900812294652559497) (lf 3260771) (lf 7453223273088327909388) (lf 900812294652559497)) (node (lf 7583703057) (lf 7896125277042280857616) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 9150395800859894513704) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 1157552656979132428) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849055752) (lf 756683906732064784) (lf 9002758783581515202574) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 7895990173451506008088) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 7896026214343152943150) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104186) (lf 1157533966220705818) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14832345243) (lf 963862685005709347) (lf 6125057707475405668378) (lf 14832345243)) (node (lf 17114325151) (lf 9371657643955939688476) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 7896107285733515526202) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 1157560357452955718) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 963883575726948419) (lf 9076743930354720194596) (lf 1384489)) (node (lf 14564270217) (lf 9371729702649489375262) (lf 14564270217) (lf 14564270217)) (node (lf 66527500509225) (lf 8855419057754612645974) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440943) (lf 6051225685288554807304) (lf 3440943) (lf 3440943)))) (node (node (node (lf 24740957921293) (lf 3260783) (lf 8560181039900245147660) (lf 24740957921293)) (node (lf 133053390700724) (lf 6862891440528599253016) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327672045651) (lf 9150422822457658785832) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298262528114529304756) (lf 747675612126429198) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116560313417880) (lf 1134986279256350736) (lf 8560235084195285319694) (lf 116560313417880)) (node (lf 1564859) (lf 8043600154838469885976) (lf 1564859) (lf 1564859)) (node (lf 1794139) (lf 7896134300734210031662) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1157562553523453978) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614550765582) (lf 1116987273641484332) (lf 9224119719063502241818) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 6863008536317934354460) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 8855419042361449857082) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 1157560358258262098) (lf 3490065) (lf 3490065))) (node (node (lf 101716168319113) (lf 1144031961552699427) (lf 7748542329347709157414) (lf 101716168319113)) (node (lf 1679437) (lf 8855274911780210950174) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 9372063014101892137072) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 9002749773083725561864) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1171593) (lf 3490125) (lf 9224281838754483224584) (lf 1171593)) (node (lf 90673421238059478307602444) (lf 5829873768000938803216) (lf 909835983628353606) (lf 90673421238059478307602444)) (node (lf 6375989263) (lf 8043744273325080887326) (lf 6375989263) (lf 6375989263)) (node (lf 1974385) (lf 891801246032773128) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 3408249) (lf 945833992576483342) (lf 25840603766799)) (node (lf 16443154597) (lf 9297870665461944008728) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587159) (lf 8043744278822639026216) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323383) (lf 90170758299670) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 50029859676187) (lf 1144000075715076124) (lf 909817289648668694) (lf 50029859676187)) (node (lf 12685107357) (lf 9371864807339775852568) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 8043681235024925491252) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118423230) (lf 909818394999078950) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10773132750418941878306) (lf 963870381587218467) (lf 1125984577426128922) (lf 10773132750418941878306)) (node (lf 1630279) (lf 8855419025868775440412) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 9298239987019668127816) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 6051162634893771505672) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061028098951421956) (lf 3490139) (lf 891789696731103244) (lf 9740061028098951421956)) (node (lf 11745419407) (lf 8043564121643404345360) (lf 9003056054142271029322) (lf 11745419407)) (node (lf 7583965257) (lf 7895990182247599030312) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 88520081457164) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892837519) (lf 3441021) (lf 7453223274187839537166) (lf 13892837519)) (node (lf 3825655861) (lf 9371702677753190219800) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 8043618180232095678508) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 141303619682326) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119859250954395) (lf 1080950779504255006) (lf 945864778902454294) (lf 119859250954395)) (node (lf 4228243487) (lf 6198817663272125448220) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 9150512902146787754038) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 1125991174965772326) (lf 3252619) (lf 3252619))) (node (node (lf 1324083581899038754) (lf 1117002666804314179) (lf 9002902910864219226148) (lf 1324083581899038754)) (node (lf 57729259986953) (lf 7895963155152276619294) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876133) (lf 9371909873022863589454) (lf 1876133) (lf 1876133)) (node (lf 3375401) (lf 9002650693891923230728) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1812062219) (lf 3211625) (lf 9002749775282748817420) (lf 1812062219)) (node (lf 16174686383) (lf 8855364976076177129488) (lf 16174686383) (lf 16174686383)) (node (lf 1522263958689046594) (lf 7822239234749645635624) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 1107974028415385612) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 783705504496336912) (lf 7748524301755060109326) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 9297942723055982067736) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 9297996778346138517550) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 1157536165243994138) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 1116985074618007587) (lf 8560027925209495666714) (lf 1302559)) (node (lf 499769) (lf 6715371533333206204444) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 9298059835337991585850) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 1157540566511796298) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241161) (lf 1117005965339246659) (lf 9076843009546522525732) (lf 57727112241161)) (node (lf 50033081294923) (lf 6863008537417445982238) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 9150666042126304673878) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424565) (lf 7748326140072920563720) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 9224263826554996965388) (lf 42334217805837)) (node (lf 1482805) (lf 7895909108658213191704) (lf 1482805) (lf 1482805)) (node (lf 1531287651155116117) (lf 7896107275837910876200) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69827109511223) (lf 909815644944941070) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 963853888912646168) (lf 9224317870850037137422) (lf 47832447049751)) (node (lf 2056379) (lf 7379535382582227583000) (lf 2056379) (lf 2056379)) (node (lf 67626072694859) (lf 9298086850338686091310) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 1157516374705487908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999887088878043278) (lf 918829986596020270) (lf 891797395863027738) (lf 999887088878043278)) (node (lf 1450145) (lf 9371765730346996776988) (lf 1450145) (lf 1450145)) (node (lf 1056863) (lf 9150666026733141884986) (lf 1056863) (lf 1056863)) (node (lf 3277079) (lf 1157559260223012968) (lf 3277079) (lf 3277079))) (node (node (lf 8560118009301034123428) (lf 1135026961187029027) (lf 9076707902657212792870) (lf 8560118009301034123428)) (node (lf 12249124504285802504204) (lf 7527172388865490616350) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930605) (lf 141302814277665) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 7453232278088559411208) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1630351) (lf 3277139) (lf 9224317867551502254088) (lf 1630351)) (node (lf 11611185293) (lf 7526974222785304559632) (lf 8560235114981610897478) (lf 11611185293)) (node (lf 122609439695047) (lf 9298140884738121613342) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722695761) (lf 945844441561317384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789794827) (lf 3506553) (lf 1107963581577740302) (lf 43432789794827)) (node (lf 65425170161687) (lf 6641584554839210524696) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 9371909852132142661672) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968363702) (lf 141298384551958) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738740763) (lf 819741997224189982) (lf 1098968476816801814) (lf 50031738740763)) (node (lf 16980091061) (lf 8855364980474223640600) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 9372026952319524274228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 945847189870624806) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 1135007169977434147) (lf 7305658340891777351716) (lf 99517413531813)) (node (lf 118211393167559) (lf 9298239962830412316700) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 9298086866831360507980) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 8559919828922833928200) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490069641) (lf 3440993) (lf 1107962482066112524) (lf 13490069641)) (node (lf 3288719401) (lf 9150404794865009737744) (lf 9076843034835289964626) (lf 3288719401)) (node (lf 14027448521) (lf 9297942731852075089960) (lf 14027448521) (lf 14027448521)) (node (lf 1990867) (lf 738678858970333196) (lf 1990867) (lf 1990867))) (node (node (lf 1187857) (lf 3359103) (lf 9002749776382260445198) (lf 1187857)) (node (lf 3825639465) (lf 7895981166252251250712) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101266) (lf 9371864818334892130348) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302006923448) (lf 141304022384662) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069837) (lf 1134993975838007326) (lf 1126008766681628694) (lf 51129237069837)) (node (lf 12819325103) (lf 6862900449926877265948) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8855401025763917086774) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 945864784204152902) (lf 3318163) (lf 3318163))) (node (node (lf 11745435815) (lf 1080976068271767587) (lf 8560199067492894195748) (lf 11745435815)) (node (lf 12101532535098593320968) (lf 7379472335485979164702) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577781959) (lf 9371927887421373104206) (lf 16577781959) (lf 16577781959)) (node (lf 3522857) (lf 738665108095549448) (lf 3522857) (lf 3522857)))) (node (node (node (lf 15944059559947) (lf 3195245) (lf 7748380185467472363532) (lf 15944059559947)) (node (lf 11879653521) (lf 9371909838938003128336) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 9150404808059149271080) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 88520215674894) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147990681) (lf 927820693310562320) (lf 9076689875064563744782) (lf 12147990681)) (node (lf 1531963) (lf 7600869289869380583448) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 7822320302841473335342) (lf 16711885015) (lf 16711885015)) (node (lf 1135045111048782010) (lf 1157552657918656538) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696870927) (lf 1144006672785104936) (lf 9224110711864247484442) (lf 34636696870927)) (node (lf 1564861) (lf 7895963154052764991516) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 8043708259921224646714) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 1157560357721391178) (lf 3326221) (lf 3326221))) (node (node (lf 89464347826477860678582280) (lf 1144027563506122819) (lf 9076897052742051069988) (lf 89464347826477860678582280)) (node (lf 12175202411205714526218) (lf 9150404802561591132190) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108474212521) (lf 9372062999808240975958) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473719) (lf 9076491713382424199176) (lf 3473719) (lf 3473719)))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 9224281840953506480140) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 6420178589958019465240) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 9298059825442386935848) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537923153974) (lf 1044923633766301710) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 1143997876691820568) (lf 9076897040647423164430) (lf 1252047979033116695)) (node (lf 4094124085) (lf 8043618169236979400728) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 9150548926545760272430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 1157536165915082788) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1318945) (lf 981880382318559267) (lf 8560199061995336056858) (lf 1318945)) (node (lf 581699) (lf 8043618171436002656284) (lf 581699) (lf 581699)) (node (lf 1056857) (lf 8043708267617806041160) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 141303619682412) (lf 3408153) (lf 3408153))) (node (node (lf 8560118009301034107016) (lf 1117024657037197379) (lf 9002956955159259398182) (lf 8560118009301034107016)) (node (lf 14027432077) (lf 8043681222930297585694) (lf 14027432077) (lf 14027432077)) (node (lf 1639378441600868396) (lf 725156514947497992) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3260743) (lf 9224119709167897591816) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 9076689871766028861448) (lf 548869)) (node (lf 1523884) (lf 1135043453861691427) (lf 1098969576329019430) (lf 1523884)) (node (lf 5436465223) (lf 9371864810638310735902) (lf 5436465223) (lf 5436465223)) (node (lf 8523751471) (lf 141296371154952) (lf 8523751471) (lf 8523751471))) (node (node (lf 112161729937549) (lf 3211639) (lf 9076842996352382992396) (lf 112161729937549)) (node (lf 1548469) (lf 7526983234382605828120) (lf 1548469) (lf 1548469)) (node (lf 1777877) (lf 7896134297435675148328) (lf 1777877) (lf 1777877)) (node (lf 140204444672231) (lf 1157559254183215118) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10330573028833030774792) (lf 918820090991370268) (lf 909811792090447894) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 8855337958876459368472) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 9372062977818008420398) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243728959) (lf 1157559255659610148) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1319071) (lf 963869282075574307) (lf 8560235090792355086362) (lf 1319071)) (node (lf 15369674953) (lf 7527172387765978988572) (lf 15369674953) (lf 15369674953)) (node (lf 1827025) (lf 9150539933640156676168) (lf 1827025) (lf 1827025)) (node (lf 3195163) (lf 1157560360539963508) (lf 3195163) (lf 3195163)))) (node (node (node (lf 22541129293829) (lf 3359063) (lf 639588114377064460) (lf 22541129293829)) (node (lf 1433647) (lf 7379409277394614468624) (lf 9224480031222948347974) (lf 1433647)) (node (lf 936862535504150670) (lf 9372080983420424912926) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011328954544) (lf 1157559253780561928) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 9961593105863934074890) (lf 3244411) (lf 7453178238191565750286) (lf 9961593105863934074890)) (node (lf 12416639143) (lf 7600815246673852039192) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151174) (lf 9298239969427482083368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 115459526115350) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 927828389891694622) (lf 945847186716147734) (lf 102815008792731)) (node (lf 4228341815) (lf 8043744270026546003992) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 8043681236124437119030) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 141298385125414) (lf 2105593) (lf 2105593))) (node (node (lf 1026919682631073957) (lf 1080966172666970147) (lf 9002758795676143108132) (lf 1026919682631073957)) (node (lf 127008023109831) (lf 6641584558137745408030) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 9298276018015710412876) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 6051171642093026263048) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187435657) (lf 3162467) (lf 7748326142271943819276) (lf 110511187435657)) (node (lf 7583703085) (lf 7600959357463881646096) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 7822230227550390878248) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 945844441829752844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361882121) (lf 702640711203520528) (lf 7748380186566983991310) (lf 44531361882121)) (node (lf 8120639513) (lf 7527055291976643887128) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 7379508373079091216430) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 747686059164614682) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958028) (lf 819747495654899752) (lf 1108013059601661974) (lf 10478164998020239958028)) (node (lf 17114325175) (lf 8855148809891132719132) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 9372062982216054931510) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 141300532609094) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 1144026463994478659) (lf 8560235096289913225252) (lf 127005875364007)) (node (lf 15638077641) (lf 7600842271570151194654) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 9372081009808703979598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506477) (lf 1044909887320145928) (lf 3506477) (lf 3506477)))) (node (node (node (lf 15944059559941) (lf 3162479) (lf 9224119711366920847372) (lf 15944059559941)) (node (lf 16308986037) (lf 5829873772398985314328) (lf 16308986037) (lf 16308986037)) (node (lf 133055538446547) (lf 7896044225443127574568) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618513076) (lf 738678859104550926) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14228357272) (lf 1080943082922598416) (lf 9002920913168100835342) (lf 14228357272)) (node (lf 1548475) (lf 7600878297068635340824) (lf 1548475) (lf 1548475)) (node (lf 16711885001) (lf 9298059828740921819182) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019293) (lf 1107974029354909722) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431767) (lf 963864884028997667) (lf 747682207786909722) (lf 52231030431767)) (node (lf 1548473) (lf 8043555121041219354652) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 9150548933142830039098) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 141301337915474) (lf 3408145) (lf 3408145))) (node (node (lf 128105521160359) (lf 1080981565829988387) (lf 9002902911963730853926) (lf 128105521160359)) (node (lf 13826097355) (lf 7822257243650597011486) (lf 13826097355) (lf 13826097355)) (node (lf 9150666052579048063176) (lf 9372063002007264231514) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 7748371176069194350600) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 909801898767892488) (lf 872488965)) (node (lf 59927477723173) (lf 1144052852273938499) (lf 9224480013630762303526) (lf 59927477723173)) (node (lf 5302214671) (lf 9150512888952648220702) (lf 5302214671) (lf 5302214671)) (node (lf 201219084517422) (lf 738665114336788488) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 1171471) (lf 3309943) (lf 747675606019391502) (lf 1171471)) (node (lf 12416622757) (lf 8043492068447412797464) (lf 12416622757) (lf 12416622757)) (node (lf 2007253) (lf 9371873823335123632168) (lf 2007253) (lf 2007253)) (node (lf 140204310421719) (lf 1157562552718147598) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269787) (lf 1116978477548462108) (lf 1125984577425457174) (lf 1269787)) (node (lf 8389107741) (lf 7600977376260437671960) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 8043618184630142189620) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118619870) (lf 1157562554194542628) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 303139) (lf 1144013269854871604) (lf 9224317877447106904090) (lf 303139)) (node (lf 15302492360) (lf 9371846795140289593372) (lf 15302492360) (lf 15302492360)) (node (lf 1810641) (lf 9298122893429356281928) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 5239505895649074839560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 693631310174011404) (lf 40133852274697)) (node (lf 11879702695) (lf 8855148803294062952464) (lf 9076743951245441122378) (lf 11879702695)) (node (lf 5436465169) (lf 6715398561528040243240) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1157562552315494408) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 3375485) (lf 9224065669270903930894) (lf 13892722831)) (node (lf 16577388711) (lf 8855193843688383250456) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 9372080988917983051816) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 10805411862) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102265185861787) (lf 981871586225446942) (lf 1107976775717404694) (lf 102265185861787)) (node (lf 4228309039) (lf 9372026936926361485336) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 9371864823832450269238) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 1157560355305472038) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 981894675969933347) (lf 7748524313849688014884) (lf 1368103)) (node (lf 1646665) (lf 7527028273677414498334) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8855401038958056620110) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 7748272096877392019464) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 7748371178268217606156) (lf 1006739467)) (node (lf 11879702701) (lf 8043699229632225706000) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 9371756729744811786280) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 88520082161676) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 79724190736521) (lf 774698303698001936) (lf 9076545759876487626766) (lf 79724190736521)) (node (lf 16711622839) (lf 8043564126041450856472) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 9150404811357684154414) (lf 8120901717) (lf 8120901717)) (node (lf 1702428837122097210) (lf 909811792090505242) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12684861581) (lf 963862685005930536) (lf 7305649328194964455450) (lf 12684861581)) (node (lf 9371806279240076607646) (lf 6346436651858344083484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 8043681238323460374586) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1126008769299300422) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 981897974504865827) (lf 9224317882944665042980) (lf 22542605918217)) (node (lf 15638012041) (lf 6862999530218191224862) (lf 15638012041) (lf 15638012041)) (node (lf 1621361844068098120) (lf 9150566962934502342742) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457327) (lf 6125012661583527231496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42333143965709) (lf 3285391) (lf 891789699281633292) (lf 42333143965709)) (node (lf 16241836212) (lf 7379400274593406222360) (lf 16241836212) (lf 16241836212)) (node (lf 1531274456747122770) (lf 7527172394363048755240) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9298276040562678857908) (lf 1157516373229092878) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650343447) (lf 1134986279256612880) (lf 945833994321805326) (lf 30238650343447)) (node (lf 16845889723) (lf 9150404799263056248856) (lf 16845889723) (lf 16845889723)) (node (lf 51133398278171) (lf 8043708253324154880046) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 747687700647411745) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218076303) (lf 1135001672419401772) (lf 7453376403172240179226) (lf 122606218076303)) (node (lf 1515697) (lf 7379517370382741323804) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 9150566947541339553850) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 1126015366369067090) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160357) (lf 1080983764853276707) (lf 8560199068592405823526) (lf 128105521160357)) (node (lf 59928820162635) (lf 9150422816960100646942) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579047833768) (lf 9372081028500401651824) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 9076536749378697986056) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1368201) (lf 3359055) (lf 8560235080896750436360) (lf 1368201)) (node (lf 11879686309) (lf 6198808649475800924176) (lf 9002920943954426413126) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 9371909846634584522782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194665) (lf 1157533965012746248) (lf 7584194665) (lf 7584194665))) (node (node (lf 43432789811215) (lf 3424633) (lf 1044913185855029262) (lf 43432789811215)) (node (lf 1499191) (lf 9371657641756916432920) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8855401018067335692328) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 90168610816022) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029725442059) (lf 1144000075715338268) (lf 945846087204503574) (lf 50029725442059)) (node (lf 16980091067) (lf 7822347312344609701912) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 9371864822732938641460) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153061708849987774) (lf 1157536166049300518) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10773096719422698307588) (lf 981884780365135907) (lf 9076897047244492931098) (lf 10773096719422698307588)) (node (lf 1468216364308684866) (lf 9150566931048665137180) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105561) (lf 9372026963314640552008) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 6124949611188743929864) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 945832893064855564) (lf 9740205152083120300036)) (node (lf 12819226767) (lf 8855220860888101011472) (lf 9076843030437243453514) (lf 12819226767)) (node (lf 5436416017) (lf 8043564134837543878696) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 141296639590412) (lf 2023667) (lf 2023667))) (node (node (lf 13892968591) (lf 3473789) (lf 7748371179367729233934) (lf 13892968591)) (node (lf 3825655849) (lf 6420241640352802766872) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 7822320301741961707564) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360920) (lf 135250735710230) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119859250970779) (lf 1116979577059827742) (lf 108858899480598) (lf 119859250970779)) (node (lf 8523341871) (lf 6346391615862070296604) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9371873831031705026614) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 1157562554328760358) (lf 3260675) (lf 3260675))) (node (node (lf 1324087979945549858) (lf 1135017065582231619) (lf 9076689887159191650340) (lf 1324087979945549858)) (node (lf 57729796874249) (lf 8043537107742221467678) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8855419053356566134862) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 9076437670186895654920) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033287691) (lf 3260777) (lf 9076536751577721241612) (lf 5033287691)) (node (lf 11879686313) (lf 9150512881256066826256) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157712302146) (lf 7896026211044618059816) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 1157560353560641548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 900799095143686160) (lf 8560181040999756775438) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9371729699350954491928) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9371783754641110941742) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513306) (lf 945844442769276954) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044242358287) (lf 1116985074618228776) (lf 738675008532152346) (lf 17044242358287)) (node (lf 499761) (lf 6862945485923151052828) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 8043699252721969889338) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 1157552661139882058) (lf 3195149) (lf 3195149))) (node (node (lf 57727112224777) (lf 1135020364117164067) (lf 9224416962136467374116) (lf 57727112224777)) (node (lf 43435877294091) (lf 7379517371482252951582) (lf 43435877294091) (lf 43435877294091)) (node (lf 136904835915977) (lf 9298239994716249522262) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 8559982879317617229832) (lf 3359031) (lf 3359031)))) (node (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 7748542315054057996300) (lf 81000834017446539126980612)) (node (lf 1387141674337476644) (lf 8043483061248158040088) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14564368595) (lf 8043681228427855724584) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 1157536164438687758) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252030385236410391) (lf 981868287690563608) (lf 9076842997451894620174) (lf 1252030385236410391)) (node (lf 16845856923) (lf 7527109335172172431384) (lf 16845856923) (lf 16845856923)) (node (lf 50033349713947) (lf 9371873826633658515502) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 891802896977936420) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581619609754) (lf 927837185984806947) (lf 9076689881661633511450) (lf 999903581619609754)) (node (lf 2105521) (lf 7379535384781250838556) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 9372026955618059157562) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 1157560359734657128) (lf 3293463) (lf 3293463))) (node (node (lf 8560081976655523119240) (lf 1135026961187029059) (lf 9224281855247157641254) (lf 8560081976655523119240)) (node (lf 14027432139) (lf 7600959365160463040542) (lf 14027432139) (lf 14027432139)) (node (lf 62129722466349) (lf 17247862817) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 7748380183268449107976) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1630375) (lf 3293523) (lf 9224416946743304585224) (lf 1630375)) (node (lf 12684992653) (lf 8043483056850111528976) (lf 945864780647383110) (lf 12684992653)) (node (lf 113813078204559) (lf 9371927861033094037534) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 1157540562082611208) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43433863536651) (lf 3539321) (lf 1125977980355657742) (lf 43433863536651)) (node (lf 65424633159703) (lf 6715371531134182948888) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 8855419032465845207080) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968232630) (lf 108862456250390) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10404224882845128286218) (lf 819741998096760862) (lf 1107975676205760534) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 9150512885654113337368) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 7379535399074901999670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 1157540564095877158) (lf 1056889) (lf 1056889))) (node (node (lf 125905692598437) (lf 1135007169977540662) (lf 7453232293481722200100) (lf 125905692598437)) (node (lf 127007486189767) (lf 9372026939125384740892) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 9371900864724097204300) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 9002641686692668473352) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342651529) (lf 3473761) (lf 6051225687487578062860) (lf 11342651529)) (node (lf 3288719377) (lf 9371765723749927010320) (lf 9224416987425234813010) (lf 3288719377)) (node (lf 16174948559) (lf 9371729708147047514152) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1157515273583230988) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 3383707) (lf 9076536752677232869390) (lf 9346855575561)) (node (lf 3825639449) (lf 6641611576436974796824) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068102) (lf 7896134299634698403884) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854496202495295672) (lf 738675003700289562) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10478020867438799962124) (lf 1144001175226703902) (lf 945866977925742614) (lf 10478020867438799962124)) (node (lf 12819325087) (lf 7379409283991684235292) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 9150548930943806783542) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 1157540566243360838) (lf 3326211) (lf 3326211))) (node (node (lf 127005338443943) (lf 1080976068271767619) (lf 909817291930681380) (lf 127005338443943)) (node (lf 14027399367) (lf 7895981169550786134046) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 9150666037728258162766) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 747672307484508168) (lf 3375405) (lf 3375405)))) (node (node (node (lf 24740152582155) (lf 3244397) (lf 8560036924712169029644) (lf 24740152582155)) (node (lf 16174686377) (lf 9371927853336512643088) (lf 16174686377) (lf 16174686377)) (node (lf 133605361361107) (lf 9371765736944066543656) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461493) (lf 141296773808142) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295474329) (lf 963849490866135056) (lf 9224263827654508593166) (lf 14295474329)) (node (lf 1414164371881811994) (lf 7896017195049270280216) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384921) (lf 7896107279136445759534) (lf 14564384921) (lf 14564384921)) (node (lf 1144052310303523002) (lf 88521021685786) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52228882915343) (lf 783720897659125804) (lf 7305658335394219212826) (lf 52228882915343)) (node (lf 1564857) (lf 8043537106642709839900) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9298086856935755857978) (lf 14967070935) (lf 14967070935)) (node (lf 3162383) (lf 1126010968322555978) (lf 3162383) (lf 3162383))) (node (node (lf 89464347826477860678565896) (lf 1135023662652096579) (lf 9224480012531250675748) (lf 89464347826477860678565896)) (node (lf 12175256454401242972170) (lf 9371765731446508404766) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136905372803273) (lf 9372081014206750490710) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 9224065665972369047560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552868493) (lf 3506545) (lf 8560235083095773691916) (lf 112711552868493)) (node (lf 12416622757) (lf 6641539518842936737816) (lf 12416622757) (lf 12416622757)) (node (lf 16443416787) (lf 9371846801737359360040) (lf 16443416787) (lf 16443416787)) (node (lf 1684412239320891446) (lf 1157552657113350158) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 711654507528044572) (lf 9224480000436622770190) (lf 1253401)) (node (lf 4094124077) (lf 7600959361861928157208) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 9371909855430677545006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 945846092506480676) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270367) (lf 1080959575597105187) (lf 909811794372542490) (lf 270367)) (node (lf 614467) (lf 8855274910680699322396) (lf 614467) (lf 614467)) (node (lf 729121) (lf 8855365006862502707272) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 135250735710316) (lf 3424537) (lf 3424537))) (node (node (lf 12550791341) (lf 1135039055815114787) (lf 9076743931454231822374) (lf 12550791341)) (node (lf 14832738445) (lf 9150485867354883948574) (lf 14832738445) (lf 14832738445)) (node (lf 1639371844329504812) (lf 1157502079175065608) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3293511) (lf 7453376393276635529224) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286731) (lf 3244363) (lf 9224263824355973709832) (lf 286731)) (node (lf 1523886) (lf 1135043453861691459) (lf 1125991174495895590) (lf 1523886)) (node (lf 5302214727) (lf 7896134291938117009438) (lf 5302214727) (lf 5302214727)) (node (lf 7583948847) (lf 725164211529007112) (lf 7583948847) (lf 7583948847))) (node (node (lf 918828892453732493) (lf 3228023) (lf 9224479999337111142412) (lf 918828892453732493)) (node (lf 1482917) (lf 7600770210677578252312) (lf 1482917) (lf 1482917)) (node (lf 16443449557) (lf 8855364989270316662824) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672215) (lf 1107974028549603342) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12416393353) (lf 963856087936163868) (lf 945840589646282774) (lf 12416393353)) (node (lf 8389107765) (lf 9150485864056349065240) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 9372080992216517935150) (lf 138003676356819) (lf 138003676356819)) (node (lf 8523833439) (lf 1107975679092113444) (lf 8523833439) (lf 8523833439))) (node (node (lf 1319069) (lf 981883680853491747) (lf 945840591391571994) (lf 1319069)) (node (lf 15369674957) (lf 7896107269240841109532) (lf 15369674957) (lf 15369674957)) (node (lf 2105567) (lf 8043744296414825070664) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 1157562559563251828) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133315338245) (lf 3424599) (lf 6051171644292049518604) (lf 40133315338245)) (node (lf 3288719399) (lf 7600770206279531741200) (lf 8560235117180634153034) (lf 3288719399)) (node (lf 999913480378728590) (lf 7379472340983537303592) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011328954544) (lf 1107974028146950152) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 9961593105864873598986) (lf 3277179) (lf 7748326143371455447054) (lf 9961593105864873598986)) (node (lf 16577405111) (lf 7822176175558769311768) (lf 16577405111) (lf 16577405111)) (node (lf 103367511432038389123694614) (lf 9372026945722454507560) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440393833) (lf 141301337702422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194837147) (lf 954849988058832926) (lf 1044926379994693654) (lf 120407194837147)) (node (lf 4228341807) (lf 9150548914451132366872) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 8855337975369133785142) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 1098969579348983846) (lf 2105585) (lf 2105585))) (node (node (lf 125355869667493) (lf 1135009369000722467) (lf 9076545771971115532324) (lf 125355869667493)) (node (lf 14430101703) (lf 6715371534432717832222) (lf 14430101703) (lf 14430101703)) (node (lf 16242229476) (lf 9372062994310682837068) (lf 16242229476) (lf 16242229476)) (node (lf 3162407) (lf 6124958618387998687240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261177481) (lf 3195235) (lf 6125057699778824273932) (lf 110512261177481)) (node (lf 3288670225) (lf 7896107262643771342864) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 7896017203845363302440) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 1157540562351046668) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072140) (lf 711647908310794256) (lf 8560036925811680657422) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 7600842268271616311320) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 7600869301964008489006) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 1157516374034399258) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10537361549) (lf 900812289283219496) (lf 1126027458379579414) (lf 10537361549)) (node (lf 12819226783) (lf 9150296715071022415900) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9372080996614564446262) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1157559257941311558) (lf 3514795) (lf 3514795))) (node (node (lf 15503646887) (lf 954876376337989699) (lf 945846088949710884) (lf 15503646887)) (node (lf 14027399305) (lf 8043564129339985739806) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642281) (lf 9372026969911710318676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 1107960283042856968) (lf 3359023) (lf 3359023)))) (node (node (node (lf 24740152582149) (lf 3211631) (lf 7453376395475658784780) (lf 24740152582149)) (node (lf 16308986039) (lf 6198808653873847435288) (lf 16308986039) (lf 16308986039)) (node (lf 1744981) (lf 8043618178033072422952) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 738668412871671822) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14228553880) (lf 1080943082922860560) (lf 9076707889463073259534) (lf 14228553880)) (node (lf 16845873339) (lf 7822239225953552613400) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 9298077843139431333934) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366109) (lf 1157560354500165658) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550798358) (lf 981879282806915107) (lf 9002758790178584969242) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 6862972507520915324956) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 9298122885732774887482) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 1157559258746617938) (lf 3440913) (lf 3440913))) (node (node (lf 128104447402121) (lf 1080981565829988419) (lf 9076689888258703278118) (lf 128104447402121)) (node (lf 14631403723) (lf 7896044219945569435678) (lf 14631403723) (lf 14631403723)) (node (lf 9150666052579048063144) (lf 9372081016405773746266) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 8560027915313891016712) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 2483101701) (lf 3391821) (lf 9002920909869565952008) (lf 2483101701)) (node (lf 59926403915789) (lf 6715299469142098378768) (lf 7748542346939895201862) (lf 59926403915789)) (node (lf 6375989319) (lf 9371873817837565493278) (lf 6375989319) (lf 6375989319)) (node (lf 201218144714798) (lf 747686057956655112) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 25839664226315) (lf 3342711) (lf 891790796242731022) (lf 25839664226315)) (node (lf 16443187381) (lf 8855148807692109463576) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 7896161319033439420456) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 88521021014038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 17044376608779) (lf 1134992876326117404) (lf 747687700647411734) (lf 17044376608779)) (node (lf 12685107381) (lf 8043699234030272217112) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 7822320306140008218676) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061709118619838) (lf 891803996489564198) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 319523) (lf 900819985864613942) (lf 9076843004048964386842) (lf 319523)) (node (lf 15302557896) (lf 9371864809538799108124) (lf 15302557896) (lf 15302557896)) (node (lf 2105565) (lf 9371909869724328706120) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 630578716099051528) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 738667307118805004) (lf 40134926016521)) (node (lf 11879702671) (lf 6715371526736136437776) (lf 9224317903835385970762) (lf 11879702671)) (node (lf 7583965261) (lf 7379481348182792060968) (lf 7583965261) (lf 7583965261)) (node (lf 2007283) (lf 725157614727577612) (lf 2007283) (lf 2007283))) (node (node (lf 113811198713999) (lf 3391869) (lf 6125057700878335901710) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 9150341748868272947224) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631495) (lf 9371765739143089799212) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 17247862806) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119857371906203) (lf 981871586225709086) (lf 1125991174495322134) (lf 119857371906203)) (node (lf 4228309023) (lf 9372062965723380514840) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 7896134305132256542774) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 1125991174495322145) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 981894675969933379) (lf 8560181053094384680996) (lf 30239724216359)) (node (lf 57729796874311) (lf 7600815249972386922526) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 9150548944137946316878) (lf 2007269) (lf 2007269)) (node (lf 3309863) (lf 8559928836122088685576) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1812045835) (lf 3342691) (lf 8560027917512914272268) (lf 1812045835)) (node (lf 11879702697) (lf 9371864802941729341456) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 7379517376979811090472) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 141296640294924) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114908697043081) (lf 774698305241579536) (lf 9224119712466432475150) (lf 114908697043081)) (node (lf 12416622761) (lf 8855220865286147522584) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9371765740242601426990) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936633724986) (lf 909815645750247450) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14832345229) (lf 981877083783626787) (lf 7453223280784909303834) (lf 14832345229)) (node (lf 516153) (lf 6420223628153316507676) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 8855337977568157040698) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1157562556476244038) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 1080977167783411747) (lf 1044925280752042020) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 7379508364282998194206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098088) (lf 9298140915524447191126) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506479) (lf 7305604282303086018568) (lf 3506479) (lf 3506479)))) (node (node (node (lf 42334217707533) (lf 3309935) (lf 9002902897670079692812) (lf 42334217707533)) (node (lf 16241868980) (lf 7526974227183351070744) (lf 16241868980) (lf 16241868980)) (node (lf 12544308438262711230546) (lf 7600959370658021179432) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 891801246435426318) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 1143993478645309456) (lf 9002956941965119864846) (lf 47830836387863)) (node (lf 12819325083) (lf 9297978751853001097240) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978123) (lf 8855364992568851546158) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 747687708901818404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 1144008871808172067) (lf 7748524308352129875994) (lf 122608365592731)) (node (lf 1515681) (lf 7896026204447548293148) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 9298140900131284402234) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 1157562557281550418) (lf 3211543) (lf 3211543))) (node (node (lf 128104447385737) (lf 1080983764853276739) (lf 909818391442309158) (lf 128104447385737)) (node (lf 59928551710733) (lf 9297996769550045495326) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 9372081032898448162936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 9224110701968642834440) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1630345) (lf 3195219) (lf 945830695786921992) (lf 1630345)) (node (lf 11879686285) (lf 6862891436130552741904) (lf 9076707920249398837318) (lf 11879686285)) (node (lf 114912858300615) (lf 8855419026968287068190) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194641) (lf 909815644542287880) (lf 7584194641) (lf 7584194641))) (node (node (lf 43433863553039) (lf 3449251) (lf 78072573509646) (lf 43433863553039)) (node (lf 31339772698647) (lf 6346436649659320827928) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470487) (lf 9150548923247225389096) (lf 52232641470487) (lf 52232641470487)) (node (lf 135805189939383) (lf 141298250317846) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50031738724379) (lf 756691603313459230) (lf 1044925280483049494) (lf 50031738724379)) (node (lf 12685058221) (lf 7896134288639582126104) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 8855419039062914973748) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 945847186716147745) (lf 2105473) (lf 2105473))) (node (node (lf 10773132748219717271556) (lf 1080963973643788342) (lf 9224470999834437779482) (lf 10773132748219717271556)) (node (lf 1468220762355195970) (lf 9298140883638609985564) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777825) (lf 9372062992111659581512) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 7305541231908302716936) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268844169) (lf 3375457) (lf 1044912086343401484) (lf 10268844169)) (node (lf 855780697969049742) (lf 7527091316375616405520) (lf 9224416983027188301898) (lf 855780697969049742)) (node (lf 7583965201) (lf 8855220874082240544808) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 725164211797442572) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198828687) (lf 3506557) (lf 8560027918612425900046) (lf 113811198828687)) (node (lf 3825655833) (lf 7379472332187444281368) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 7896107278036934131756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 141303753916438) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 1116979577060089886) (lf 1098987168514752534) (lf 1286173)) (node (lf 8523341855) (lf 6641539521041959993372) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 9371900852629469298742) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 909835987185123398) (lf 3285391) (lf 3285391))) (node (node (lf 1324087980348203042) (lf 1144024264971190339) (lf 9224263839749136498724) (lf 1324087980348203042)) (node (lf 57730333745161) (lf 9150341752166807830558) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 9150566958536455831630) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 9224011622776840503304) (lf 3457321) (lf 3457321)))) (node (node (node (lf 5033385995) (lf 3342697) (lf 9224110704167666089996) (lf 5033385995)) (node (lf 11879686289) (lf 8043744265628499492880) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846519874) (lf 8043600163634562908200) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641205941) (lf 1125988426924900364) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674638256168252850312) (lf 918813493921603600) (lf 891790798793261070) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 6715425574329711493144) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 7527172397661583638574) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513274) (lf 1157540563290570778) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870935) (lf 1134999473396146216) (lf 9002749782979330211866) (lf 34636696870935)) (node (lf 1056829) (lf 7379454319987958022172) (lf 1056829) (lf 1056829)) (node (lf 6376087583) (lf 9371864826031473524794) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 141300801044554) (lf 3244301) (lf 3244301))) (node (node (lf 89462576903014139050622984) (lf 1135020364117164099) (lf 1107975676206350372) (lf 89462576903014139050622984)) (node (lf 50033081278475) (lf 7896026205547059920926) (lf 50033081278475) (lf 50033081278475)) (node (lf 128108608430249) (lf 9372026971011221946454) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408183) (lf 693629116653715464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 81000834017453136196747268) (lf 3441009) (lf 9002920912068589207564) (lf 81000834017453136196747268)) (node (lf 11363716799950966136868) (lf 6198817661073102192664) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368595) (lf 8855337967672552390696) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 945844441963970574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047977422454807) (lf 1134990677302861848) (lf 9224416950041839468558) (lf 1252047977422454807)) (node (lf 16845856923) (lf 7600896311467144855576) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 8043744282121173909550) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 1157533966891794468) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104910) (lf 927837185984978990) (lf 9224263834251578359834) (lf 8191210140627843104910)) (node (lf 2105505) (lf 7822257242551085383708) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 9372080998813587701818) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 1126027460996972648) (lf 3326231) (lf 3326231))) (node (node (lf 8560118005452542083208) (lf 1144034160575987747) (lf 8560235097389424853030) (lf 8560118005452542083208)) (node (lf 14832738507) (lf 7822320294045380313118) (lf 14832738507) (lf 14832738507)) (node (lf 68726792233005) (lf 141303619682337) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 747672312182259720) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 108862792384648) (lf 3342675) (lf 1107960283043561480) (lf 108862792384648)) (node (lf 97318390243469) (lf 8855139796094808195088) (lf 9002956972751445442630) (lf 97318390243469)) (node (lf 122609439694991) (lf 9150666011339979096094) (lf 122609439694991) (lf 122609439694991)) (node (lf 140753663492304) (lf 1044923633363648520) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 43433863667727) (lf 3187075) (lf 6051225688587089690638) (lf 43433863667727)) (node (lf 11437260579666835849238) (lf 6862945483724127797272) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 52232641372183) (lf 9150566937645734903848) (lf 52232641372183) (lf 52232641372183)) (node (lf 9150697582724241866934) (lf 141300532297750) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10404368998033204142090) (lf 837756396002107422) (lf 1125990074983677974) (lf 10404368998033204142090)) (node (lf 16980091053) (lf 9298086838244058185752) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 8043618185729653817398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 1044926383820439590) (lf 1056881) (lf 1056881))) (node (node (lf 125906229469349) (lf 1144014369366392867) (lf 7748380198661611896868) (lf 125906229469349)) (node (lf 13893181639) (lf 9372080982320913285148) (lf 13893181639) (lf 13893181639)) (node (lf 23757078562) (lf 9298122895628379537484) (lf 23757078562) (lf 23757078562)) (node (lf 3195173) (lf 9076428662987640897544) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490135177) (lf 3490145) (lf 6125012663782550487052) (lf 13490135177)) (node (lf 7583703087) (lf 7527109330774125920272) (lf 1108000964973789266) (lf 7583703087)) (node (lf 14027448465) (lf 6715425583125804515368) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 747686058225090572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 3441023) (lf 9224110705267177717774) (lf 26939175854093)) (node (lf 8120639541) (lf 6715398552731947221016) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101254) (lf 9371909854331165917228) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 738678859909857306) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875817996) (lf 1144001175226966046) (lf 1044946171204288534) (lf 10478164982626875817996)) (node (lf 17114325179) (lf 7822131141761518780444) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 9371909859828724056118) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1044943976006484038) (lf 3350935) (lf 3350935))) (node (node (lf 12282306727) (lf 1135019264605519907) (lf 9002920925262728740900) (lf 12282306727)) (node (lf 14564270279) (lf 8043555122140730982430) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 9298239990318203011150) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 891787497707847688) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42332338626571) (lf 3260781) (lf 747674511205515276) (lf 42332338626571)) (node (lf 16174686353) (lf 9298239956233342550032) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461395) (lf 7379535391378320605224) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664330421) (lf 725164211931660302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670937) (lf 963849490866397200) (lf 7748542316153569624078) (lf 14295670937)) (node (lf 1414197357364871227) (lf 6863008534118911098904) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564368585) (lf 8043681231726390607918) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 141297579819034) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 900814488306475052) (lf 7453232287984164061210) (lf 52231030431771)) (node (lf 1564849) (lf 9150341751067296202780) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9371873833230728282170) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 1157562556744679498) (lf 3211535) (lf 3211535))) (node (node (lf 101716168335525) (lf 1144030862041055267) (lf 7453376409769309945894) (lf 101716168335525)) (node (lf 12175256455500754599946) (lf 7379535385880762466334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803241) (lf 9150666044325327929434) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 6125057697579801018376) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112711552966797) (lf 3178869) (lf 945832894810177548) (lf 112711552966797)) (node (lf 1515701) (lf 6715326495137909162008) (lf 1515701) (lf 1515701)) (node (lf 1745107) (lf 9298077839840896450600) (lf 1745107) (lf 1745107)) (node (lf 1684415537855774774) (lf 88520216379406) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 31337759301641) (lf 774704902311346204) (lf 738675003700232214) (lf 31337759301641)) (node (lf 4094124061) (lf 7822320290746845429784) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 9150666020136072118318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 1044925284308811812) (lf 2089087) (lf 2089087))) (node (node (lf 270365) (lf 1080959575597277230) (lf 9002920919765170602010) (lf 270365)) (node (lf 680003) (lf 9150422815860589019164) (lf 680003) (lf 680003)) (node (lf 106390194915959185433296928) (lf 9150512912042392404040) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 141303753916524) (lf 3473689) (lf 3473689))) (node (node (lf 12483674284) (lf 1135039055815114819) (lf 9224317884044176670758) (lf 12483674284)) (node (lf 990906280989769868) (lf 9298059819944828796958) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13429788193594314162220) (lf 725157614459142152) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3342663) (lf 7748524298456525225992) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c42d35315821a02340c28171021a4c4408b9314a64729dc990c2cf01c54c7e17f82b105a20b541658ba5174e4c7619292df04e94c6e2dc85a6a633062442c859509c6139c0748bab262f0c5c12a8378a62b0d840468173068e160c2b1856d10b22b3404b8b18a62706140b8531186c202340b9833d068e160c2b68859261f2bdc04b8ac0a61b2ea416a8a80a60f1e541ac87470fdd4c0e2a486fc98f72ac48258c7aa5f706140c48a76a5c30a340ef81a8a107038c84180e8a0f32f0c8258a7a800706c409b8155004602ec0408083042e087410d83eb001e000c00090790c7218ec8e683f9238613d4938507987d6003c002800125c20a5407a876f0e5e20141fc907907ba13ac27a92fb260a473297dc2f30db609bc391854905161bf283cd19d1df63be483c52e184e209b417582f31e163c3497052b3a5661dba970c27f06f149463bb92510b3d49be1c185a6a10f0a1c137508389c6216283dc28701c541e615282a906f1412e0c484e7021521660c4810a904b061419e81708ebf1d7c45188048e6f16f42dd801e892f4acc3d44413900e206214bc00102461b343c58835115106c6012802302aa0a5c24b82290042003c0068137082606c42d186351ca6415414380e901c606a427182d5021506c6001800103620a5413882db24dd15e6186930a892f0a5c012802302aa104c275849709ee13e40d6808d001a008400180010af20fa420082290e6d1dce3d5872b91121d822bcd0790af241d224bc4eb052e0554046849709ea00340128023082606b400780210e560bcc14c92ef044a0a540d8472ba10e15e4841449782aa125a2ffc5b30b4d125e0128023001a003c0018001045206cc0d887ab052a1ccc3b080a708020fa483d904b0c7217fa14bc229052d124e24b84930afd17fe143826c8af318cc00f85738966119222ac8bd0fb9104e001829d26050a661798206852f00940aa800300021cdc09b80bb001e0a5c2068454852f0094001829710b21cac9864297852e0c340aa800f001a060c0608025004606c4983813701764bea14bc4130a5a003c006818301820094011815503624c1c14c8297026e4c2c2bc81450e961e3c3c988250e821d143f4881125ee00940aa800300021cdc38f857b0ae60094011815503620a7406180bb001a003c0018773261e1cac42c85ff08aa4c4497080f6a623102427a84a4a61f000c986c7a703651dce1e983f0882700940aa80030002104c39bc0a70ec21ccc3d581b288ab0204041821b07f246f2209c02502aa000c000841305fe49ba209c02502aa000c000926f001a060c0608025004606c42bc874b104a1f7414b829926160a74002800305be104c20881b30f521eb43978737102e22843b986c901ee1c641ac87e90e821e3c0a285750a661152937d26f024515e63c687e70af14c2e38d853906b205143f4930991621e3a983c30904221efc3e187410e8a1fa43c985798af24bda982c47f08c52026002800102461e2439b880907bd4c0e07a87730e6e1eb40da530190324bfe44488a4a5f74bec04152fd87820eaa937d26f0f094bee1f58600a5f3086c04052f7852e0a641ac52f58b62169a979c6350b4d4bc62bf84a5106e22f441252ef84d209c431a8639050e4772976c89f10b14bae1fc8082a5d31cac42c85f8a5cf0a4c0d552e5a52e06ca971c8470b3d115622a84a4a5c31dcc39b87ad03654b7e3e887d30e821d0c3f4879106b215e62bc81448363000c0d880f50f5a4b764368772a5b71c9c39187211b8a18146df52d989ee4ae2635c59906ee0dd403e80d498d31c9c3928c6b18be171463452d7a57a0e5296ac8350ff94a1e94383de8e631cc4005473f8f62115c39f881ea5a71e743d352d1a50a1e1a6e9c7270e4a374a39dc00b0e731cec39c52cf8e7e1ec2966c7b107324b2e39f87fea5931cbc1bd87f707314b1e1bf92b6a58b055409180a70f0a4b0e451875ea5830dec2049276a57f126c75b52bd8ffa20d43d752bb893a3a7a6a0c7270e4a17242e58d40a5730dfc95c4dd38b92172c6e952b989324ade1cc8457256b1fdc959c8a3102d201e44488068e531ca400552b1843606aa957c17517b91e9639f87a4a55b18e42d352ab8e461c8431c9292a5531c8c39085a525254a9e1fc8390a54b0dfc22a484b88ae206c39b884b06fe167a94ac18f25294a8e41a881ca54301bc727529f86fe191494ec59f08aa212c94dc86d10354a662cf88470e5e081c3d48225036d4a5e2cf87a91146211a94ac229036d4a4e17986d6a523073c0da528f9096167a3cec89f0f391d4e44f8752a51b11fc074527186fa49c2945c7250e461204331528987ba4a1e0058807250b222439852838076035a940c47f072149fe33b8d04a4fb19dc93dc6751b8549e639287230512199293bd26907bd49d641a880aa4e73bec0e78f54a4e349a41ee526f8e5e1ea40d9526d9e0a073c7b9526b8e4e1c943908cab1946181461c5269a4ae201a933d25910094996392872109661a62931c37d0b3d49861458664a4bf063c2cf525d8b3e0e6492dc84724b3228c3fb52578e664956424859e998f1c943918cc719e219046794dbb9b7618146da525389721a62928c73f109d493e4448848a49b228c3d4524b86f60df479c5249831e06da923c7250e461c8434e869904c2168433252458b7a1a6a228c37f08a1) (ReplayFast.packedGroup 6 0x1f1454240f5a0a60d6c0aa80230042003c0068183018603040128027021a000c5dd817114ca061c9b48a8901ea054429285410a9615345468a8515260d5c38d864526e21b1437788b3116a1d0c3a28823102211c427a83f081eb055401181710042003c0068183018603040128027021a000c5dd936915122a0c829936f20f2025c543843b06c629940c38001029e01fc542852f06ae4dc416d9373152a0d3438c829501ea1dbc3978785023e15549bc8a8b09b215942ce5379898a113c2bf846d26ef20e49bac8b110414dce21d836306460d142b58a7f0b3a4d2c272871d15214dc619180011502047419c833f0f0a29fc54a872f05661c643b7835901ee1fbc2628559107f1d1c41f857ea6df0cec9b78a8086af14bc829832302e20084007800d0306030c06080250046009c086815500062eec000835705f62a0408e8339067e0cec3c28a7f152a41e439780970ede03dc26285590cee15fc41b88390e961d0445d880f0e160fc427c8808a6d3414c1b1815500460084007800d0306030c0608025004e04340018bbb02e229940c38a8314ee02342a384df26d20b6c9b79079012e2a1c21d936b0b3a06fc2b5834ca6df0c8c1a0834914fe2a549b6c71926954da6010800f001a060c06180c1004a008c013810d02aa000c5dd81711506137c8298a77011a0004540811d06720cfc19d878514fe2a5483c872f012e1dbc54380f708760e7c9b5848f0cee0f3c0e085e303c211fc35091b50936472a829c15500460084007800d0306030c0608025004e04340018bbb02e229948298a8314ee0384544936714f21f049b447c58a5e17d43e2536b873e007a9b4c0210046009c0128a7714ca0c640c38379049e003c0068a8301c24d9c10147c18e461c943938a9315222a3c298830b0c7e13342f984730426208c44b87c0a6cf0954998819b00fe07ec9adc5db0721414e0aa80230042003c0068183018603040128027021a000c5dd817114fa2a0c53b8a6526b60be41b3831d0642053453c8a9310262a141c08383151206ac32281fb20a6178c33648138a6a17dc3e2c21307e61f144208812a6b7060c060802302aa000c010800f001a030c0128027021a2eec0b88a7d26b629940c38a8314ee0de412a825d049e29e4547907906061c7c04b8a8726ca4d7c0a885250a8e152c2a68a89150a2a4c32285f704261bcc3e1887b11694d7e0c3814f26bd4d962b5860515294d8e3f39361917a22ea9afc43b0b3a4d7626f80e6a6b7003c00087170e421c8c3928a9515262a441838641057e09ec3e887410fd20d641958331023a03d43c2935991461dba9abc7170e421c8c3928a9515262a4419a9353860e0afc988c641263905c6010800f001a060c06180c1004a008c013810d02aa000c5dd808d030a05c40b9833d06860d1c1a5931106460d6c2c0856d14d2054499b933f0e324d2c538935526a62a6404b8aa4a6ab2b0c04b8afca6a703841af8021269a07ec2ed839100fe07fa9a8c6730cee2c9a9a7d1cd09ea470a9a6c19b03fd4d2e17d82b325bf0d6496f8274a69322c43e8533f95aa025c5905337957e025c572531f97e62ffe0fc801d079d2fce0f083c1003d29c655e809715b529a6534809714e12eee046818910b2130c2c1858b0b2a138c27384e909ba05cc5d58bf917ee2ff459e871d01b62f3c32182bf0a6e1284297853117e62ffc190837902a20c8c03f8bbb06064c7613d835925bf1f4445887e889431c7423988210e8220e4449857f09421aaa29bc25517760c0c13d87d30e861f04108400382aa043401180250182060c046800d001e000c158835d262614dc53b82cf059229f453f8305263a4c3413a87d325be1d0c19687c114f6084498ac1fd14f114de15882d105aa0b2c98f8ba9174e2e9418282750fa64b7c3a1832d0f822e8c10881b183fa2e82001c00302aa009c01180250182030c0c180bb001a008498a81b114ee4d2454186bf026e003429b800d001e4cfc99893368f0f22243c353498042008c98a8155004e003405d8183018600940d893488a6f03941b1835f06b6122c24685370df20c3454953498042008c98a8027150602ec09b80e5026e4c62997c0eb26330e0404141b1826e216427184e7263203a45d5835f265e06c4991c1fb20af16ac1c741b183360202001c155021a008c01280c103060234006800f000606c41ae9313026e4c8c16882d5263e2ea49a382f320ad4d1e2d981a8a68b133423953438462081a29bc48b070212345428537028a1e4c3a2881107e61bf454985f126832a3c22393338bc2189a0d8c021001e00340c180c30182009401180270362000c98a9333026e055499780e3050e415c1769046a67f04dc07142ed85da0aa431c8270a65f04dc42c84c309c6139c27484dd01d22eac5fc8bf717fa14cc38e933f17760c24997533f86be0d6c99ec19b04454cce0aa9332a6771e4c3a287c304214ce62f186bca66704dc98c8a7726664cde53c8309150604dc07282110f861d143c981450a6e0e0454253358b6606aa999c0e32663095418b819b1c7b38f471d8378a63304dc42c93190986138c27384e909ba2eec5fc8bf717fa0c24299871d265f05143c787910e821d0c41c8823092611b298ec30526394cb62ed85a69e173c2c7868378a657062442c859506f14ca60a2827b0f224c9e44b87d2a64b)) (q (ReplayFast.packedGroup 6 0x11c4538802726aa00841af813d06c60614046800d02e6049c17084d909ca4d4434e8147269a4152170d33f266e02341708a69175a1cdc220867316a11cde34e87370d3618cc1d184b896a303840a38b8d20a929a60a5859c85c3178c99c81f90d76196432785bd0d460e8c23184b8827b1a841a5834706860cf41b1832301ea06140018027004600940608183001a29a45508a6715662a7c54e8a990e320bfc04b813d154a1e343c7856d08761d2c3a087dd0fd20d6415c8aaf05c2139436386c30b3a2aac29f8ab094d31a841a58343067a0d8c1ad832301ea06140018027004603040c1808d001a00845a88c4d14d215b4625817294d30d2c1a38343067a0d8c1af832314d131365368b0b15e62b8438c82ff027a1e343c7874b0e821f743f4835905722c1c17086bf0d8e1b0c5818b090caa14fc37c4c4b9896137c0724c4b88761674099853b01c929a60c1933726aa4cfc9878a690e320bfc09e878f0e821fa41ac82b9175a178c0fd84e505264ce25d6cb1d012e2b42176c2ed16152d6e1df84228d4303d40c280270046009406080c303060234007931302f2160c2c385630ad215b42b78b5b024a2eb43508ab315562aa438c876f01c22a9a350c31906f24c5c12781fe8d3b1a742d286a0965709c4977862f0c721b1c36186f916552eb60c18bad15362acc5528a9f0e32025c2388a99153a070c624c2af185718d41374bad98561c645978bad161530ae0c18c2b049e29c49878471266e31161378635037e0aba615c14906f12eb62f193390d7618a41374b5b811a06140bc856f0ad2158c2c385810a9e03d40018023004a030c0c1800d16a22d6c5338ab315562aa438c852d0ede04fc553878d0f1e1d2c3a0882d107215fc24984c909fa2abc35f86c70d82196454f8ab1061e1be25adc00f001a0304011800301ea2d445ad808d262606140bc8ba18ac604ca5c6c19f07212db62f19339079e1aec3278b618b761a8a5adc08d030a05e42b6858703060c3c1bc8255049e29a45ad8b5f86124cec09e4b5b956a025c55c4b2f8e321c745974b538e92210a5a8c0f501c52d3632986f885db1c645708ad908e22bca07ac1850006009c01280c10186060c046800d001e008407a82b106ba0d941b882d105aa0b2c16c931302f2153c2c085630ad215b42b78b4d05da049406e8b5116a611c462b8c550ede314a5a9cc6518ce1dbc6314b51989231143b78c4685db00945a682ed02652d3638c871d19550bb600180250182030c0c1800d001e0bb45a68b6d027a2d6c5a88b5316be13240b886410c7a2d8417b86f896db003c3c787910e821d0c3f487d306b209d46268331187d2d365b68b51060607f45a64b8b8e8622525b6c3051892312c623852d09922d8e09f87c58afe1e3c458883885db060c17687c5169f0c1409e87910e861f4c13a47c596b2025c5a742ed9856025c62140f5830a216426185830b16165427184e709d213740b9817906460cf41a1834b05da049c06d87c5116a03d438c871d1b2d03d65b1852701ea34449a58d2296c7344c9a58d24916b36146878d210e3a4d2a3e2cd510e3a35246a58d4d0edf149c07a42ed86460bb462f8c79189e2d5c17f871d05720fc6983813c85db03a41af832305da2db45c68b8b16ea1c6415c932303362d8c17e835904221fa41a9c8b10f7d0bb61af82ed027a1e3c3c887930e821d0c3a2883910461f0c991819b06a614cc2368211196e32e438e849286a7084465a42ed86be0d6c1a982ff061a0c246a48d4b1aa2354c65885330942066c31e81f105da1be21a6c5250a82151c5468a8901eb15449bc40038306030c06080250046055400180f5011a04341ae9313069a29dc16b8a910002003c1678a7d059229fc38e8471023a1e14397876f01ee1324532837106ca0ac41f881710c7a190c3208a891526151c37e4471864a4d2a1f8c183018603040128023004e055400180f5011a04341ae9313069a29dc16b8a91059e29f45418a6506ca0ac4010800106060bec53c930d023a0d5c3c28a850e5e1dbc07b84c903ca2a24321852f0941079604684df03fa29ec04b8a8708760e7c9b581e5079d0d361b282b1021a003c00082d105aa0b2c16c8b33174e2e945db80dd1762190c266817106060bec5d0811d06ae1e145d6872f0a5e1dbc25080f682e31c7413d87d10e821fa4449835905361aaa07ac0f520a60d8c1af835b02aa008c010800f001a060c06180c1004a009c0868003177605c45328187150629dc0708a8907e229e41a68a850f8a0c2c2388a930a9a05423e2c7c5268111c605d834d0042003c0068023004e060c06180c1004a04340aa8003177605c45328a7720a60d6c1af80f507e202121a6c15500460084007800d0306030c0608025004e04340018bbb02e2299453b905301ea03845448a83011a110445a8a87073e4dac0df81bb08e20b6c1a693338ad610a2238c0011502047419f8785152a1cbc38c876f01ee15642388441085122d61af8a83012e41e41a481bb152a07e42f088118c062a3a238c55f151a149c9bc43f181c20554541810d033607ec2ed839106af061c2a5807f02a103d6010800f001a060c06180c1004a008c013810d02aa000c5dd81711506414c53e936f20f2025c543843b06c60d7c1ad8a65030e29dc07a8a7906064ccc547936526be05442a3854b1512) (q (ReplayFast.packedGroup 6 0x1ccc54884e515091cce092818701ea008c0608183001e000438e82bf08e2204454080a706261d841bc87330e461dc454980f7060e19042648170951f093c0dc823690231c740c3847115020c4c1bc87210e4e204454a4a85830e1c942f1933906f207ec2d8831d035504f60c1808d15e604f483c43f1860e14ac360834d8e161bbc45d88bd115904f69ae813c86470d5c542413d830e29f49ab813d15221c7421d88b515160c8c1f8834d0b390fc615f871d0a9e157c2b58a8d152a19c419a83f114da2a04170c2fb0d8e0b82536c18706260ce41bc48b58876061c2b2839b0b3a0f3c2a3854b26b50c8e53e818726ae04f4548871d057e10ec54584c906462a2432184a10ede14945ad8a8c86472a4453f8a8b0cea10ec0c385470b3a15ac54a869d06460fc612e8605151d0c8e5348147263e415209ec4e52672123407341278306216482580db01ba130c2c1858b0b2613a426e832301260584093824f116a14dc09e83f105660afc6944537868231121f8c13d07e214dc38e8d8b01e634a245ac31306764caa29bd34b116a0bec694864326390fc668e80f31a9504f668480f31a21049e0c1812719b633746628ce30c860afc38e84a10ede14bc66f8cd707c204f40a383fe827b04f428d432390b2137427480dd01b6412c09b8bf917ee2eec5e78bfd0c86052415f871d0a6e1dbc9958bfb064604a45ef82fb2639049607a8003004e008c01280c10306003409282b107e229b45508bab16ae0b4416c816118822d7c63c4a6d85620b3c16a82d715b22a0c5368b63160d0fc609282b101ea000c01180250182060c006800f00422adc5998a7714ce024c0b0809515322a945a783f105fe0c2454f81fd152d2d3e21d837106da1c7438f8aaf155a18962ee862496670dc41b782b1030602ec04684e705a20b645998161012a2d3c21d8b59073e04bc1e785ab16552d665ac934720792d665ac8082971b16b40d44b59870203a25a7cc4319122d7c5ac4b3396662d3c5d24b6382c22d7e182871d07e129ee04b809514f52ade09282d5264104fe0ef8236824b03d40018027004600940618183001a0084092813f15422eac5ab885902c6130c27184e918e231e4299871d16c504fe09280f50006008c01280bb011a00340078021209629dc0498095153204fc5524a7186760de209fd04b14ee04fc53880e509be29dc1cf812f26d6070c2af8a9d08fe03cc25c8aa894e340f42d98287035104fe825813f08760d841b18341153a03cc55484d90aca0e6c2ce83cf084616ac24592a6827f10ec825932f0102020c126831707f22d34213412581ea000c01380230182060c05d800d001e049409f8a711506024c0b08ac314da038c5c68ab706b60d8c1a4833b0682313255bcb5f26622ada5c6c08103fa04b25adc55f0b392bce5798a86965710ec2af8ac70d4216741f084df072129c6538813f024a03d40138023011a008459580211561189e39384470c4d2ac61278ab1037607c2595caf3150e04b459580e4969b161c2c48378965710ec26f839f079e175c2ed82650b4d2c2e2af843b160b0f842134b038e4e189a579c097012a41e2563c53b0a7a0e4255fc3e108450bb61a4833b06820bb2543ca8701262b1a27ec7e906b104fe09280f50006009c01180c103060034007813f06460d6c1b184fd1506024c561834906760d0462682ec89fb29c409280030176003400784fd26320392558cbf3037607e2538c12501c520b630a860e82e703cc572413f824a000c01380230182060c006800f02e629b40718b5f156e066c761813e82e70494001800d001e05cc07146a188762d6c2ce4173817603940b984fd850e40f2249ca7f01262afa0b9c17309263b0a0b9c13f02e5124e0cd81738702022a09fc19b1d7e4c5a092c02110b2138c273812506be415c1c785b303f504f622f84610c6e147a092c02110b2139c27185950b26162c0c480f50006009c05d800d001e04940749317010204f41278127025e0e2c1f083fe827b216427180e9027a4caa092c85909ce138c2ca81890176049209ec30f0259049e0938097012a2f0a093cbf501263362092c0e9262e020481e819f071d03d60018023004a03040618183011a0034007818501ea049c158835d262605e42a785630ad215b42b7813d024a04fc5598aab15522a7c38c832b0d8e05cc16682c7155e2a6c33882fb05c31c2c9b1835882e72acc38c8aa90ede2a9c54e847101c22a6a09fc36d06ba023416782c905ae2cbc09f814b837608da09fc18314e24cdc238930e827b02340c2835d02f215bc2b485630b02153c1b8836503064c845338ab315562aa438c852d0ede04fc553878d0f1e1d2c3a0882d107215fc24984c909fa2abc35f86c1169a2ac2093c0f5004e008c012808d0d420d1c0938aa11532025c552856d16d9049e09e86a106960d1c1a1833d06c60d6c07a8185004e008c0618183011a003c170856d02e6049c5b68b0b15e62b0c5708b030e32052c582859d171a2c1c3398b2a971b138426d8aff0ede2c02582c43d0c0a2c125b6c43b16a30e7c21442e18d420d2c1a38343067a0d8c1af80f50006009c01180c1030602340078021266e4d5499f930f0e3211c453882e10b0616142b4816f16da4d4434e8a69a63e4562170c02301ea1a841a3800f0306030419e930f06864cdc1a5933f0e32) (ReplayFast.packedGroup 6 0x1dbc2508a8d0a5e04a41914213887622d41f88a8b0ede2a320d8ca7b150e10ec164849305ae0dc40c3808d0a8e137c2ce88b50ad62a2c54a869d0cee06c40a39055073e2fcc1e741b1859e45641c281e5035504f61b882b103060b4416a82cb05b204f40d88163012a084c6208c4f18f21c742388c5f01ba31c4266864302e20c0c0fe8c2684270b6416582d505a20dc415884e701ba084c21d83f105da1dc46238c97191e324c38e84cd0c86149c54f42ed81e6315c61f8c5318b6149c26686430941084e1588c8918863144641871d099a190c238817118c20c0c0fe8c2883630b6416582d505a20ac45d28ba7176e1c7423880dd261a2ec4266864302e20c0c0d8413d827a2eac0498c2e827b04f40c184e701ba084c0498c2d01e61dc4619421388760fc45db8bb1176a1dc438e876f176504f609e8093012a30c209ecba3012e2eba093c12501ea000c0138023004a03040618183011a00340078021024e04f453b8aa1012605840b1809515322a9410982ed0e2e1c8c3928c7b155e03845348aa685db0bb4070881309b22a3e55480f3153a070c9b542139536084c38b87230e4a31ec9a98aae84272a6c550818705da084c55388130986160c2c584d909ca2aa4557876f057e190c5558a85894214bc3508aa290272a9c21d83f10ee22aac3b78aa884272a8426f821285db1c741768aae8ee310ec0c38565073616741e7854b0c4b16ac1c842ed88761c7c55682530c49084e54d8aa10876061c2a3859d0ad615945598aa90e3203cc54e834105da0de4126825303462a5c55683030ee22abc15f86710992084a3b8c771028e123423f86bd209a0f0424d90488ee311fc24691510d7a126c1e0914c85db2a8417c831d06422a5c63d881307022a8a09ec183011a216482580db01ba130c2c1859309d213745d58c4118e231e463980950c861c7415f876f18de128463a852f160a31b2093c125030e03d40138023004a03040618183011a00340078021024e04f4541809302c2058c04a8ac315fa093c17683190ee20de41a08ae114e303cc58083a70f7f06ec00f47718e2e1c8c3928b09160e03845348afe85db093c0c38ad905da06fc1bc87170e461c945849353160d06fe1898173863a081209ec021001e003406180c1004a008c01380f5024a049c001808d027a1efc0b984d91562024c0468af3159603cc0df849282e702540b181610306023454281730e2e1c8c39280e10ee2204458e8b1f162a29a62668ab48ee3093c54787250e421a743b88ae916524d4456a47718e4a1c842cc80f315e22bb43388acf14d10d3657380f3164505ce1278319030e0de41a4833b06820d34597817310222c8457b8ae5163a19cc15c80e1162a13345388b190a8215742ce8441088e2c3458d852f0afe20e441d87410e86203c44a877107e505ce18c8187049e0de41a4833b06820d34597817308760fc4070864f15d22c9c5948af916462c94266935114e1193e0798ae70ede2baa1a6c5e32672196432786bb0c7a1954408866f163e2c8457b8b150e360d32542c1630126060c0468af30e662b2c0708ac9098a2a1438b87230e4a2b4c5688ab58c7e14c454fc57f26ee11ca542c43b07e22b343b7871b0e3a2b4c568865526711efe0468ab10f7d29c638c85270d8e1f062bf87c10e150d3618086c30a620d323e0d361106d193e12785e32672193c35d81f9037a1a8a3dfc183011a2bcc3df858316d91efe21d873315161efc548871d01c22a243b78a8d07e20d8c3e0936714f106fe1cf81bf003d1efe21d8725267219641f8865515122a34549871b0edd0fc60c38ac0827b0084007800d018603040128023004e03d409281270006060c046813d02c2058c04a83f10f7e130c2ca84d909ca137c54f8173151e093c0c38a8515d22c9c59182b30e3a190c238817115f20be45384a8581e62bb4573871d057e190c3b784a115d614bc5858ae282e72c5c54781728f7f093c55a8a8508761efc4088a8f030e2af45748b270e3a11c457c831306760de4390869d165219cc56a4abd81e62bb455e8ac50e422bc434e867115ab3b9c567c1471ca92b160c3837906920cec5788adf0ce20b845758ac18a822d6a55ec2bf0e3a0be4190835915de1fa43208741156f1f4413d4a85849e061c5478ae505662adc5428b1d0e3a11c457b831306f21c8c5368b1e956f0d2419d8b2126da2bda55acadb10222a7e56e80f315ae2a3e1a08a8e902310ec2b2839b097212fc1e786330b6a4cb23dfc43b049e1c942f19339150a22d435d83cf0c520d241a08b6087e3024c0c38183011a2bcc55e83f10986160c2c5859509b2139426f8acb15a22b2438e82bf0c861dbc2508acd0a5e2b14350c3e10d410fc621d809302c605840c1808d07e22b4438e82bf0e662b2c079849310221efc3918ad314db0c1c98847bf830e1efc2ce48118a82151c566876f15911efe26482bf0e3a157c2b58acd15aa19c41708ac114da095412e8ab5159e0c0c109c3590fd21fac3a087430f7e225410987718c2a1ab2170c2bf0e3a0b82399c43b0aca0e6c21443f18126058c0b081870306023439285e3267222d435d863d159619bc2d780f31656124c566868915aa1c643b78ac90ca60fc4569413d8042003c00680c301820094011802701ea049409380030306023453e813d044a093c9b78a8f14fe)))) (q (q (ReplayFast.packedGroup 6 0x34ac2e284d108660dd41b582230322066c1dd8c5d100609240ee87490f752a1639087251a8a057457882c514fe1c9c6a183f31a56171426884330e46351c38b8f7b0d5e17c444c8d2d0e8a20041dd87838e42057457883f31a560084016874d1479057653c87210e4e350c3928d4507e634ac2e284d10e46351c38b837506d62a143c180df01ba342c5b98307057e1abc0ae889304461d040c88ab68f0729e439087251a8a1c8c3c18d46950b29fc53c87210e4e350c3928d450e46351c65785f31ef61e0e3208a8482bb016439087271a861c946a283f31a56171426887231a8e1c5c3c1815d0be228f403e8d2c950b037c6854a7f891a29e639087271a861c946a283f31a5617143918d471a6e18fc538c38f20ae16bc7b9481b807a21622edc7270e4a1c8c2d486630b4a17921f9c7210e4a35143938d430e46351c2ed8d2d0be20fcc69b863f1ef6203e2d7839087e71c843938d430bb634b421787231a8e17c429a881b00421c946a287170b32165453883cf0b8629e451e824b0c3a21d43a0880f07e601b45b980e1091a342c3208f7a94f31c843938d43103600842cc837706ea035c05580ad199e181c69a4a718e421c9c6a187231a8e176c69685f1103600842c3837706ea0dc41b5836300360e8c0bc932b1d5e34fc5ee80ef15e1176e1c087210e4e350c2ed8c5d103600843918d470b2a0dc453c85f3195e1d3451e802b14e129e639187211a8e1c946a28d370c7e1c9c6a185db18ba171c7b88f7b0b522a122edc81b00421c94391837506e229e453f8f7b0bb6170c0fd838107060a4c33645db94f229fc7bd8f710bb60e04542c7210e4a1c8c2ca85870cc618a43168f7f1eca0f047a284b7093234fa53fc7210e4a35143918d470c7e0e0469b415d8e461c846a3830d0a721c9c6a184370496060c3928d450e2e0ddc3578893112a1d043a1878f0ece20ec0a180c70afe04340ae808d004e2f7253cc7210e46351c53c87251a8a1c5c1c08d370c7e13342988a7f0b861abc4498741104211ca53fc7230e42351c1c08d370e4a351431f83830e4e350c40d80210be632bc1ba837103f6066c33686151ee5206e39087251a8a1c9c6a187231a8e0dd41b8881b0b86171c62e8a7f1c4607ec2f985f10b6632bc696819b0702342c33686411c4929fe39087271a861c946a2881b0b8e010462e4a7d819629ee3b388b58e861df408241658e461c846a387170b0e0ddc1b18539061a15fc0a1835902ca0434957481b94f222d440d4a798e421c946a2859506e20b1453c8a7190b22bc240dc7210e4a351469b84cd0e46351c31f87271a86206c2f88d2d0be632bc38b837506d61abc44a87430ece29c4710874d1c4a28f42d4824b0cda198c40985a50446066c2f34a718e421c946a28d37099a1c8c6a3863f0e2e1abc44c87450f6e22543a187670e4e350c40d85f11a5a17cc657837506d629c4409822307060f340c88f7303ba19b40cd8c5c9027016403e8a3d0306204a53cc2c3058a31740248af094e309241258c5d008e28f2534c4a31a7d22d639087271a861c8c6a383811a5a17c440dce23079a3dc2409c4370195204627c8f528f7f0c1c3794783861a14e435786f30ee3224c3b7c8b1115d1d362cc837706ea01f406c47338c7e133429886af0d4311bc9ba88928c9f18b4945452f8e921e0a292c5390289128631c82f504e1124e2d18270869b0df402a83da86473c14393872106ea0dc40f98f29039e329a176c4071e9d0b862d882138c5e49e20f2c00b103621b439a41b1913e1d320b8d297036d04f67a28f2506ea0dc41b58363002602ac7578e23265616542c3837106c619bc251829d097e0abc57481b7147200b4093c7b1024b4b2c1cb40f584aa066c0f840c389921c7415c832d0cea0d643568b8b0fd503062c38428804f0d8c2c381768007009c01180250182030c0c1808d001a003c010800301ea04940c3812705620dc409e817114ee2a84049809515322a945a781b1154e204c26185830b1613642728aa9155e03cc3b78a9d15560b1c54d8643150906c621d8371030e151c26f859d0aca2a3a0b8c13d030602ec04682c9036207940b08163012a05c45708a7115f905c616b82c9059e0dc4158821305c20bb4191834d15d22b7459384cd0c8605c41818abb05f607f457c432389b22042176c2d705920b3c1588adb15ca2c7458a871d099a190c238817115ee0c0c0fe8ab885c3061c24780f3069a2b9456b8aed099a190c250871d0a4a14bc3278ae30abe1a82109c2d705920b3c1b881870a8e137c17082ed087620442ce8ae915ba2c9c2b5871d0d3a2ca4238867304262be2176c2ed162d0b8626f854705ae0b241678371030e123c0798ae515ae2bb421d83f10b3a2bac2b5869d15e219c41708adf0427084c0a39055073e077c00f41e585ae0b2416782b103062a0c53e8a7f15221c74238930d03ca2a24266864302e20c0c98a41e585ae2a4404681e509922a2c176c3a30f7d07962a382d715220b2453f82cf14fa0dc41b282b1030602ec10981e514f20c0c17b81710c7a190437c8a928427151c1b2818702a20e040fe808483630b2409e808d14f6124c54381b1012603cc5618733159506c609e8a7b150e0b2424982d7059e0dc41b282b103062a0c53e8a910e3a11c498681b1151213343218171060629e410984d91516) (ReplayFast.packedGroup 6 0xdac1b1801526551496393872507e61c846f58b2d194e36542e580311c41058e2f885f7198102a605580a8818716a439387250e46176c2f280e10cc902ae246880e81531c843928da701520b0c3338c8081531c9c3908da30e4636a40b185f31976022c0548079149e10dc1258183028e016429285c30e4a369c38b858706ee0d8c3758d9d099a18fc13c86af1dc6345444a889b01b61d0c3a38b130ece1e0408080c702aa05d460240a981861c843938da30e4636a404580590a4a1c946d387170b320ddc1ba8b8f010605fc29c830d028a1e3c2f6874119020fcc3f482490076035c05580a919d2301419982c306b11bae29285c30e4a1c846d387231b521c5c06e80e11626345426a82788bdb16641bb837506e200e42f681f084f3190418382790d5e1f4445888928ccf1c943908da70b2a0dc4162881b162518761e6838c82c7199c30e801902c5187671180c31e061c841ba83711479058e29285c30e4e1c846d1859906ea0ddc06b8a4f04961c5c21b861d10f21d1441e87ed10ee1d0c44a8e811bea1c946d387231b52161c1b8836b06c63abc99581791626301426a82c502c60584357857f0dd60d62333c08b00b2149439287230042199c7bd85a90fbb18bc930408b8a4a170c06187210e4636a43938da30e2e163c2c3837706ea0dac1b18223197609142f9830b1bea22d4527808b086e2e3c30e815110e621f4086874b0e8e1f743b58a790042004c0648eaf02f20bc46028d5702c20b7253cc0c30e4e1c846d187231b520dac1ba8223197617cc45a8a4f1c9e3c0c1b88e23017a3a0400c8a3d83e23c940e68c80916b0dd42cc837701b221d600980d48edb1d243b6452581861c943908da70e4e368c43a8c810b8e3c042c3837706c614940868a3d1e42073471080131169149606185250e420dac1ba82230e4a369c3938da310ea32042e3858706ee0d8c76d814705e2020c09680a902f128f639287211b4e1c9c6d188751902171c76d858706ee0d8c00c88b59d5605d473e8155180921d6061880386ea0dc4400c1fb002a07ca3b2c2c514f5149639087251b4e1c8c6d487271b4632ec2f98f710b8a171c6bc88451901030e39087251b4e1c8c6d487271b46149464085c7018632ec0d385f30b5a3dc2336d25b0b3d030e10d80c28ccb1694332452581861c843928da70e4636a429286410c7e34546ce819b01c20222292c0c300b2064439287211b4e1c8c6d48525149e19b45c780890a720c340cd8d15057e05fc994466d81861c843918da90e4e368c03c88008a4b1c843918da90e4e368c292819b197617cc1498f7a8a4b1c9c3908da3086e092c0c180c300b206443928da70e4636a438b8d15060e0afc3368b1304f61f443e987410e861d943f48791018e0d644018525171d200e04687250e461c841bb814701ba009c0b28c0502b63b8a336c7250e42369c26a82bf0e4636a418387271b4610dc1258183018601640c887170b0e0ddc1b1827b0fa21d043b2877b0fd2031c0808359011a05840bc8c0481871c943908da70e4e368c06185c7190219b4401819d0e421c9c6d18391091a18547bd48458b3216541ba837100822ffa409c01d03f1200e33687210e4e368c3918da9100332ec2f98f7b0e5f16c4973466d8e421c946d387271b46030c2e28d790b8e32043978a4f0e4636a4320863f1a2a36740cd8cbb011619b2397c59906ee0dd402380d881871c8406182871a2907862d687270e4a16e40f085e681870b8439087231b521c946d382bf060e190413988010b5a06444e189c50e2e09dc3e8874111261abc2688d790b3e06a42eb88470e5e1fdc3d487250e42369c3918da90c8237dc18388010b5a270c4e287271b4616641bb83750bce17940e581ef03c20eb406c8f29149e06cc0da824b01860e5c1e08f4690031c843918da91ee20b847b986e125563de23ddc8450b3d1e0e24681648cdb03845c746678e4a1c846d387231b52190431f8d151b3a038406f8b8f162605fc29c830d028a135416281050bdf1e3c458877a8bdb006406b44339aae1b146d0408b826e08242f9806b0116393a1f9c5ef0b4217b21ddc5bf1efe0a7479241e790f620020b2c66d0b46199a0aec37506e2004c0fc40cd8e4e1c9439187210e2e351c6a18d4507e634ac21984d10b8a05745788181058a033465782450be6187443b87430efa04140b280590e42057457883f31a5616641bb8375004200b406c8a3c82cb1c843938d4307e634ac21987251a8a17143918d47019a32bc2f98717048a187443c8745107a1fb443b87430efa21d43a0878f14fe3dec3208d0b02ba2bc4162818114f21344070810102ca2dca066c72102ba2bc453c87271a861c946a283f31a5617143918d470b320ddc1ba837106d62a143208d0b077634b42f88f7103ce088c07080cd0106008401880d718ba006407a41e78e4e1c940d0819b0bdd033639087271a861c8c6a385f11c461c946a283f31a5617147b8815d15e20b1426884330e2e0dd41b187830c3a08fc124824b199e317451e81e7019a08da3c1c181116a21da1ddc7210e4a35140ae8af1058a06041f98d2b09a21c9c6a184330f060eec02c807f00fa2dcc51e824b10261d943b387690e821d0c3a2878f0efa1fb441e816502050eee3c187210e4a35143918d47150a1904685815d15e20b143938d4307e6)) (q (ReplayFast.packedGroup 6 0x37ac1ba836b028a088c6608323057e346c3208f05041e3942191c30d0a721c5c2c785870c7a16bc3278a8e857f1c84393859506e2098406680ed165a216406f8a91007e176c82b832314e1051601d87230e421c9c6f6830d0a721c946f587170f7e1bcc68d8261152203340768b2c808702cc013403b80861d043c781451d5e1c84393807906d60dd401d82231982083c74b403b857e010c3a088210e461c843938ded0a721c946f5803b07021edc6e3403b8e421c9c3918ded14fa0afc021874101521e3c29c817f149e01b401d8a60857f0afc43ac5b3071d1f461ff816301510afe53e819100861d043e8878f0e461c843938ded061a14e40bf80790e4a37ac2cc837706ea293c13d8d1b057e21d453042bf8e4e1c8405d806b152e330213dc641057e09ea54bc19b1527037c0254a7d80861d043c787230e421c9c6f6853902fe01e43928deb0b320ddc1ba80d914c229f46e38a930c82346c527806b1982066c54b80df0a492a5e03c87210e4e16641ba837701b229843918ded0a7205fc02187410f1e293c036808b14fa0e046e34a938e4e1c84021874114fa371c457878f0e4637b418685390e2e2a4c3774a958056329a549c6bf0e421c9c3918ded061a14e40bf858f0b0e0504086848d08fe14747b384f71bc529f6390872710421c8c6f685390e4a37ac3dbc63f2689051639087270e4637b418680458a7205fc0a240438e421c9c0bf87251bd61dec0218b2d09aa0b1408040438e421c9c3db8d1b11261c946f5837506e20dac1b1932b1522037c7598dc70526133402182c3007a329a021c371152201e471a837506c60dac99587210e4a1c9c6f587170d5e010c530806b04463302021c043008a206a44acdd70cea03323dbc7230e421c9c6f687251bd6190413987831d651df639287210b7a0ab431a869a8af321ec3db45778436069a29ac7230e421c9c6f685390a622e740708dc68863225c3be43558fd60d62185c5ab0bc909e639387210e4a161c1bb837506e20d8c00d801d02f207e40f88c230b6e16b454b85e51bae0e7c0778dc1012a39720b0c24700561c8439287271bd60b1426a81810e2e16642ca877d0f6a2254081807b079e170c0ed86ad035a19bc54d407b8e4e1c842c3837706c60e7c00d8dc11c0205e404a8c2280f31c8439287271bd615e459682c509aa01643918ded06d601ec1aa830d060e0c2c5ce8d1b1982051c070835700f202a453084310f0200b40158d95194e1894422407b8e421c943938deb0af22cb416284d500b21c8c6f6871706ee09e42bb85390a6214d45ce8dc70152051c070807f00f6346c6608a610c82090c06180271846058435785c30f0200b40158d95108a329a3c0c18114f91cce3be88970ecd05860c0889511361d0c3a387670fd61e04063835902c20402061c7230e421c9c6f687251bd6038468d8641165a006c009801907022a8c6ca80c3005a389213cc7210e4a1c9c6f58579165a0b1426a87171526006c00980191546170c13c86ad0d5e19bc31e8a9b152909e639087250e4e37ac2bc8b2d058a13540c080590e4637b438b85950b0e0ddc1b1889311361d043a3878f0f02293c0808b9d028e05d461180ef1bae12e4226873304f22a966e380e11a352a8e2cc859506ea0dc40fc83cf0a492a6e39387210b2a161c1b88363097e0abc54ccdd701e20332549c7210e4e15e459685950b0e0ddc1b1817918462a4c54c80ef1bae2a5c25c84bf0c662a6c23f85790e461c843938ded0e4a37ac6e380e50c7e051c77181551d092a6e2d7928a95331c8439287271bd615e459682c509aa060402c87231bda1c5c2c785871d46040454a877b0c7a1d043c788af149e1bbc5ce86bf028e147c74884f91bc52a4e1fc8a92952f1c9c390859906ee0dd41d380170746370406b8d9514c200b404a8e0095271c84393858706c60ddc0bc8c230af22cb40558a9501de375c1f283a715260f9a54ac7210e4a1c9c6f58579165a0b1426a818100b21c8c6f68eb3020218fc320877b1b8e346c3a080e10f1e293c5ce4a938e421c9c2c3836306ee05e461187231bda1c946f58595097211642898dc70c7e3b8c74281551d652a4639187210e4e37b43928deb0c7e19046e380df1a351f5645e87d48af30dd41b8836b06c64cac02c87270e421c8c6f687251bd600f401f88b5006e004c65383f31036308c53082c31be63aac73e824702c205542bc8edb028e2e72547c51d0d7e1bba3e2c17f0226155c3e2814295133d1c75987270e4216542c38f6709722a1e24d8dd6950b0b143558105113629fe4208780901f17244074a799e82101c7aa4a4f861a05123dfc6410f7d28f63a381810f02041243bcf291d660dc41b182af1f0a0a74066481b8e4e1c8440d85c510ed206e39387211036365241dc59906ee0dd405680d48ed31df444b883a8e8b1d143b448b58b2a161c1bb837106c6216400981788f2f22f43cb48858e4e1c8c3908c250be2308a43ec8a311091cd639a800a8dd73d147b284991efd058e39387230e42058c3758dec8fbb1c9439187dc90f3036453048778b96329a439c5b10351206e2e38c7c81bb1c9439180dd01b60592407c02f1c411fa639287230e4237bc33a8ddc8dd717d46614667852616c4071803d03511996157826c82c71c9c39081628bdb0dd41b8836b06c64caa2edc37506e2) (q (ReplayFast.packedGroup 6 0x1056755849b1ec50c8e24d8ddc857f12341c7427b8d3a030a13cc6290b52058e2da85a682c316642c38426828b1234072412580761c8c39085990b2a0dd41b881fb079e32b44078d9881bb14e452780dd0de5037e2d7864e81871c8c39087e90186377206ec8b7018b21043ca40c381e23ada055c5bf0b6e3c84045c6151e4901ee2d785a6807b00f45cc8b8302362d2a01ec03d17e2044c6b840798e921e6a01ec1170222307201dc03d002e1c8439287271bd600ec5ce808b00f203745968181007a008438b84d5150a19bc2ca858706e20d8c00a82af097e225203cc03d0116163c03c836b06ee1c84393803b173a05442cc858706ea0d8c009801701aa3a14544817914c2308c04a8dc108460bc42898134807b022c03c807b007a394203dc7230e4a1e0c390872700762e7406e80ab0e421c9c596859906ea0ddc03c80d914c209e46538525005601ea055c7270e4200ec5ce80e11b8e14d43928deb01ba2cb416284d501161c5c2cc85950b5e11cc1c78821079e1d042e188930d5d00f639087270b320dd41bb807901b229840458e25017a3a1439087270b320dd41bb807901b229840458e2500762e742f68b2d0056329c01e83710032030c0f8828701cd00f639087270b320dd41bb807901b22984045859506e202ac712803d194e00ac42c8b2c81171c84393803b173a1c8c6f687251bd618fc3208aa4807b1c84393859906ea0ddc03c80d914c200f405587231bda1c946f5808b1a3619047128e51017a3a1403c836b01560dd4111819d072211fc00d8a88807b02a403c87270e4233040b192a0807701e439187210e4e37b43928deb0b320ddc1ba837106d60d8c01e80d926562984596803b015201b46fe802b194e02ac72886411a36022c0b18e4e81170dd41b5933c8077166403c803b0b1e0ffa01ec7230e421c9c6f6830d0a721c946f580210116371c06280df165a135401e40df818a00ec39187210e4e37b4186853902fe01e43928deb0e2e16642c7837506d62a4406f8d1b02821e443ca87430e8e1f4c45b827b0de6064411187d0818b00ec39387210b1e161c1bb8363021a05d461181131bc611fc28d408b80761c8c39087271bda0c3429c87251bd61c5c2c7858706ee0d8c31f84cd011604340ba8c230226378c28f851b0d7e113437788b30e860afa045c7210e4a1c9c6f584cd028900f60bf82c5020a17bc0a0403b8e421c943938deb0076371c26687231bda18fc04580c5021a0c3429c817f026e1c5c0a080e50f1e00f401f8741194e206c44982c30d5d00ee04580c50e4e1c840928de30a2600ec39387210b2a161c1bb83630026005c0bc84b91846375c0778b2d15221234544408b8e4e1c84062803b024a378c28983230e4e1c84062810d082a371c04587270e42031408684151b8e05843928deb06ea0d8c1b5837100764cac59682c509aa16641bb807901b229840928de30a261c8c6f6830d0a7205fc38b85950b0e00ac0a08ca70f1e1d0444988450b861abc35686410cde346c25d82631531105639087250e4e37ac1ba836306d60dc49958b2d09aa05163918ded061a14e40bf863f028205143c841618e421c9c1ba836306d60dc401d932b165a16641bb807901b2298406281251bc6144c2ca85870646022c0158ca7108a09e42eb84b902c2375c0778c2281171c84393859906ea0ddc03c80d914c237f4036838101150c8e390872706ea0d8c1b5837126562cb42cc837700f2036453085950b0e3654292802d04f2387425c8a871c290496275812482c3161c1b1837702f21c9c39287210b2a22d400d8019165a12e434c8a9a824b031409b858706ee0d8c1f4812f016605e2062c0790e4e1c842c3837706c605d461181251bc6044c2ab8e3902c22cb439087250e4e37ac16284d50e4637b4186853902fe01e438b859906ee0dd40a0878f0e821dec41c81050afe0084062887882c31c8439383630b0e0ddc0ba8c2302262a4477185af0fb9049639187210e4e37b4186853902fe04940b08b2d1522050477187950e8e22dc1914161824a1c8439383630b0e00ec1bb817518461c8c6f687251bd616542c780ef01da375c0668161082a371c22c851d09761a3c36b44158e4a1c8c233841482c31c8439387251bd604943918ded02c2371c20ac63f1dc60a2c0b242bf904611ba0b0c7210e4e0d8c2c3803b06ee05d461187231bda1c946f587170b2a163c26a82c501de03b46eb80cd08b212ec28e866f0d7e058432082611a35058618685390dde1dc435541458e86208c23941258e421c9c1b1858700760ddc0ba8c2302aa01e41ba837106d6051409280a907ca20ec530806d1c62004c00c932b1bfa07c454a8b2c824b0f44393872107c204946e041458076055409b859506e205140b088591522199c7424161826e41ea0a2c7270e420dd41b8836b06c6004c00d801926562cb455180ef01da2a6c2d68dd7019a16d434785a6824b1c8439383630b0e00ec1bb8175184604446ba810f02b2055403c859906ea0dc41b58145115a22bc459874b0e821d0c40a8839024a004c00c80d9265607c45308b2d194e058429241258e461c843938ded0a7205fc03c8a0314021c946f587170b320ddc1ba80d51c6239a45308011085a002c2bf84150e7a13242688124828b1c8439383630b0e00ec1bb8175184601e43918ded0e4a) (ReplayFast.packedGroup 6 0x13cc56e4ae386f6161c2c7851d1e6a3e2c7b7818f09322b9c57183e895cf2b9c1768f5e95d3172464f4ae79f163dbc7758f5f10ef13d495c413d844a1c0406188770dc23c940c7813c9577169455d8ae588fe118256dc2ed15b52b8e200925c95bf3b6c7aa805709f20f7a56dc057150d2b662cc858706ea0d8c7468e6d1ce22b642da8237085239f410382f11cc22b7c2758adb05b616d473e837b031e1c9c39287210d3a0a542cf88471092228c44487f70f5222940db81b50d9e1e4430283950b9636f256fc7270e420fa473a840709f22b766dd8cec95b7123c10382db06f6063c393872509d6167c4238849114622243fb87a9114a0e641cb86cf0f22180c67f85cb03652b667388e8d0e4216642c3837506c63a2455d8ad91cf2126411b84290e0222b43c88cfc90f31c8c39088791ac52b667468abb1d1239c41bd8e6d031e16941ba836308ca13ac11b82070e020b6c56bc6cf15ab495c4524ad3831e0dec92e4ad18e4e1c946c88ddf0b96327254cc7270e4a2a62567c08b156d2b36392815d102a31a455b85c90b8e3542565cf1d1d8e1c0424c84f71ba12aee2c38595097d1ce62cf800b0e72213255ccab315763d2a559cab915652b260c7884a958b370c6788ac38c0a36f2456c7270e4222b46754ac1844a05c255fcd2f157b19cc6d74abba5763cf2547c81b151e18145584ab98932128c7534ab18e4e2ac255bc81b0e4e1c9441086c318d235cc2e58d4e90431c9c392872310412ad654d8aa30c1d2ab63938723035e181465286c1193928d6556881b0d821c0451a88b295674afc7b54ab1992a374c6c44aaf8b0e165425f8e8d1cfa3a247388e5d0e02128c54a4aad955a206c3808a359ed63adc24d8f4a90371c94390803b103628d42e48d96955b1c9c54a87011e963dac1bd8457102e228c3fb8399072e180c6e98c9495571b3c9808456954f3a6c24d8f1c954b0dec0db87af0f6220d43f287fd10e20e5430785c50b9249aa547c7270e4a2a3a551c5c70b92338a54dc7230e4230f461d86c118692a6667f8c370b96338254bc5a50a26119254ac7250e4200ec6ed85c719352a4630a8f82951f33ec61985c719f12a262d28270950f0dec1cc8a8580161fdc451872c94fb1c9c3928a7d1a82349c2e38d2894fb1c9c3928c5918b617146274a7ba52e06d2538cd3b18aa171c69e4a61990e32242e28c6e946b1c94390881b195528ce38086108e8f1c943908746916b1c9c3928cf119de171466c48b38e4632646e98d8c915f161c2ca84bf0e4e1c847c58f4f05da3aec25188ad9b6618146d647478e8e22b43398671199522b639087250e8e033433a8cfc90cf228c43348958b8a325a449cf8501be3daa43ccdcf0d863742422c5a506e20d8c3e9483b909e167a410cde9194a172c6c948158b321654407c013079d1fa636386c501851f4e15782708fa31b0c6dc47bf880e3d123dbc5a107191e6e39187211ab6357c3608d5c8f2b180c51a809517911e46304860700751e3e42492628f07063c972477b8ef628ac04f8a328ef7025404b8bc68ee31c9c3908c0f181618145e2476b8b8a36da3b4c59f24b60e523b0c155014e002c942876080870ddc021476582fe0b0408246518ca2196c2d3474b84ae03523a4c5610e291d1e666927f19f5041e08380e68e87112c12f80d68e830c8437d473788722afa378c4410a7a167232fc65f0a8a1be2347c72305a6195435c46678c6a119230ec30d0de113362d5861c88df16042c283fe885f13642b2843b0b390c8e00592d1023909ee316848108c5049e16284d50afe1da40804125824e06d2061c37706e2030c2ca80130216006409285ef0b561c9c392858706ea0d8c13d82af0b6a18d42f3846f03e212e4143847f01cd09ee390872306ee0dc406185950026042c59881250bde1c946a3827b0e4a1c842ca8587097212fc31d85b50d350496061808d0e461c843928def007616642ca866706463724266842f0b8a171c6cc8cad079e011c0248021024a298c5988183086e1d94064442f8cce030c391872106ee16642ca837506e2004c00c8e21079e07e40858d99195a00c459843238cce10bc7a087230e4216542c3847f1ec63aac25c8322885f199c061808d0e461c843928def007616642ca85c50b8e366465683cf0702011c0108125009236a45318b31085e060c16284d514f60322333c01b0185193e11982068bdf1c9c39285b706170f04185414b8b76052a2f6ce851cfa1a9c74445db8c76169a292c2c303b9052e3199264824b00ec39187210492092c656804714c5030e2c383630186005400b859906ea10a411b852481871c8c39080c31b320ddc2cc85950b0e0dd41b8836301ae298c092801d021605e45988c25005a380404982371a0d049601d87230e421c946f780c31b3217142cc8587029639f47a081251eaa108c2048dc4829716641ba80c30e4e1c942c3836307e610a40a585258e461c846e2803b0c0e341a092c7210e4616641ba837701ae298c01d87251bde030c6cc85c51cfa388409280bd0b660e341fc8e4a818714943918721018637122ebc8410ed514d61bb859906ea4a0a061c7230e4200ec39285950b0e0dd41b186071a0e08dc2ed81c3002a00745988d470e6e030a292c5990b0e2d42063c24b086e031a237c7250e4216d434c442d8c521a62061c4bf0185))))) (q (q (q (ReplayFast.packedGroup 6 0x22562c3858f0a3a02341b18375046e0dc4157810b04521d1a43ccf11053a3a7a40eca3901262f5a408c4991edd202e79a829d1d751f463928ab11ba622523cdcf411ef23b6c96c8f628087169439187212526010a3b5c8a30fee0ec61bd83948087010c00c80430b7a16e47468e7d1d121c041d8803a81572ac46c585c718e5010e2d287230e424a4c021876b01561e6a3b5c0430b761daa055c0430e0202aa1d8c6151d0102ae2dd837106c60abc01d85b7019a02ac14e83b10c2a3aaa3dbc701019a206c790829d1d551e6e00d8e8c8ed7006c744474d95c63dfa20ac41510223b5a20ac4f709e63b4a1ddc7250e4200ec6f285c71941042e2c3859509761c8479a8ec71e5a3a6c0858f1c876316ec1dd8eae8087169439187212526010a0d7c48f1095010e56c80430b6a06bc17883b110f23d3a1d8cad9008606bc1788a890d2e0a5410382250b6a20540ae837b07623cd47bc8ebb031e06dc54d87af093620d47b7880b152e199c7af84eb05da1d321d8c37b15b2010c0d782f115121a5c14a8207044a16d440a83b11e42063c0db87af0f6220d43f2880b103a21c43b58a971ec6105442284eb08ad1dae10382250b32161c2108a791eaa1e6c275874d87b20fac3db43b185e22a2434b85b5102a057410387230b32161c40d8acd156e1b0c30183b1084202dc56781348763322c2e48d80835f2b6402185b50b4a168439387250e461f440ae8815035e3d3c7888f41031e07441d884eb10f20b6c3b584590cc61d3243cc81502ba3d045528ab68ed713ac2da8f410b4a1c9c39182db248e1d367a38f4515c61b8430a89fe876316d47a088150cce0fa434b8aad016a1c9443c41d190363b2c7a787250b32163c2c3851f08423ce427c8ad10c061dac6bd41af95b2010c2da87d1102a0574226866f0b4a168439387250e461c5c1bb858706c62ad46fc8f351ef2206c560848f0d2e2a2453e81751d760cc43a683d1152220845658ad108b2198c7c18f870dd21b9c0d7822515de1014207870b117622f441b87e70afe4bdc1d881d118ed2bbe1bd83990c1e2bb63ee87f8835f20843938a99035e49ac56dc63f19212b2e2958555106713ec3858833108223023a6cf35031e3bac40a815d0b4216642c3837506e20dac1b184211ebe2b6c3a681fd0026069c716800f1e152b062da881506ee163c2c383630cce147c0ba8aca956b2b643e880430b6a163c2c38ab50a3e2b0422c881515d716841c74ac186f616d4392872106ee161c1b1869d052a05d45678f21031e2b0427585b50b4a081c16d92471ee63dc4571c6e10b3e1b3497f8848959f16d440a815d15c62b3c2d292471e523c9430a86e110412b3e40a815d159d2b8e2da881515971c84392869d052a0dec0c78ac10f6e0f843a64ab5808616d43e8881502ba199c2478ae307d202d41f383e908020d8c2c3837702ea0dec2da872506d6080c1ab8aeb1e420e643fc888910d22ad440d860515962b42575c3e908022b4a574c18f24b92ab640d8aad14f92b8e3e880430cce123c2da881502ba2b8c5698a791036180c56886c110412b8e7908ec71e2a3c9427c861515a11f4602185b50b1e161c28e87d11e9e3d0479e8ecb09ee057440a8ad1154b18547a247d18b0e163c28e80430b6a05743e88f351ede2a9424d8eba954b16d47bc88150b2a161c25c8a9b90361c94390869d15620a543028603151d1f462ca858709721f42459c6151b6921e654d8aa315311fa640d8a7d0c0a2ab45688f1d09ee3b1a3e8c5b5102a057439287210d3a0a543e883e907ce10044598207108a0894553841510f22b3455b87e90b8a2ba2459c7210e4a1a7414a837b0b6a1694130924711662a9c0c784151582063c1b1858706ee05d41b58203154a0d5c392872115c62bb430280c3103637945758d1895db1c9c39287231bc22b4468b8ddf15d719047b94ae39596206c76d84f71ec52b2e39387230c0a1b044108c211736044c76d48b38e421c9434e82950b6a22cc1128a8f1e423c9430a8ab0951f0dec966924891671c9c3908a8f1db63d8c27b8cf71ba218146e547d186c6161c1bb81750b3210844598aa7159608943e892490f621f9443887af106a202c1bd872510f22b7c30785c50b923222565c5990b0e10843a648b38b32161c2108ab3157629e4459881b1ba61b046494abb8e461c846d88db30d8236aa3a6c5a1040602e4009874d07192ace39187211b1e361c3608d8c90f30dec96b9248908b1c8c39088790fd235a43608d668fa3101c7a9849b1d451e6e39186110f361fa43e847dd911221a209ec4f51b55042e38084f7093a3742021c04305e22112021c5950b0e2aec25b87210b1e14740218f4f1e963cf4765870109ee4aec6e840438b0e163c55d851d0086042c05a83e882172aec0218ae306f6161c2c7851d0b2a12dc2d085990842042c3ee813c82173d6c7b5840709e62acc6d540439576081c16d82f100863d3c7a58f111e7a3b2c380818f06fe13dc56b40439576081c17885870b1e14741018595096e2b8c575804302161c042d2872106e20d8c00982af156609b43a380cd01ea06bc64d410b8e422b2a021c3e906ee16541b883631dce3dac27b801300860abc5598eb70216304c69c80ed16492bae2ca8587096e16641b8836308422b741578ab30e8e1e444564add8e4e1c847ad8f6b080e) (ReplayFast.packedGroup 6 0x14740608f4b1e823d3c7658f3d1e8e1c0435384f71bc903062c3858f25560bc428e859901820e541f48203016a10a21cac0c125560bc401385a704ca099c31782db038a06b40c7837506c62b9c3a38415044a08dc0ae81a50b3e211c42488a311121ea445281b30d9a49cc93686e10dd61efc56940c18b0e163c95582f10a3a009c2d38267038a06b42cc81fd148a228c3fb874707d210040608395073205741d68a9b10221fa45484a45908e071492f47478b0e163c28e8595096e16642108ae715ba1d1c3c88aac8427009c39287210b2a161c1094a258b2a161c2d18a2092ef05e409a481d86e20d8c405c5a30fa51d8e0708132836f3bdc0e781b725a6064a1d4c8350ec50e762518398833f0dd41b8819f03e5084e31a9252838b0dec1bf8f3c83833e2c7bc880b14e1010e5eb80951471009e0e281c1038a0dd41b880270b6e2ada013c043011a0d8c1ba82370406161c2cc8429042622ec1f28c6b004e081c1788ace8427009c021808d06c60dd411b82030b0e166421481c5039625dc4ba839d042616d49728f2c8427010c046836306ea08dc0e285a106e207cc0fc82130336331c7b9804111690e760138043011a0d8c1ba82370739009e3c88377008602341b18375046e081c17880270406161c2cc8429038a1c9c3928371075228942da81f303f2086c06a881d008229141148f20948b29240498a450b8a294a524cc0b0b8a2fd2512c2291e590ea61b183710cde0abc1d4481d981a024c52a43a9808602341b18375046e080c2c3859908524aa42c7820705e219bc1d4851f07ca31ac1bb80270b2a12fc30887250e42207455e8db287530ea42d285950b0e288625f84648c231c94390861124f60332308c6710cee34ca1cec5870b32010c046842906e20d8c33782af15a107161ce85bf0b0e1664021808d085216f42dc8a61038a3dd47a584110ed10716954839d0b7e161c2cc8043011a10a42dc8a211e822ad47bc8701144a08940e28611019a21bc96a8a48944b010c2df85b9156a161c2cc808d08521c841bb820705e2009c76d8aef181d28861ce8a610b7e161c2de8595103628840e28a7d0cee12fc0554a2186ee010c04683a9073a16fc2c3859908521da445d8ad9004e0f943938203152231ac04b809f145a28942e48a2094c316fc2dc85990b2a00541e7439d808602341ba8363046e0e7251dcbdb012a28ea524c37b0e4a1c8493e8398912b1a9c33e479597fa025452447698e4e29843b485cb0b8e35f23b4c7270e4a36f42e48d7e8a6b206c2ca858706e20d8c25f82af159602aa1cec3a90086023439387250e420ddc1018a990a6a16dc2dd8f2d1eea08a4548839d158210347ad83e515b231ac0138795112914d654c8043011a16642c38abf0a6a3cb42da8429152e2b0479045358086063c55f8a99040e1c9c39282f10a6a16d41f98f4b075a0dec20887688a6b161c2cc8043011a10a41bb80270a6a2a4455a8edb15de1dc229ac5870b32010c046842906ee009c29a8acf15822f1476d8aef82aa3aaa567c3770086023401387270e4210443ca8ecb1d3e05545e54a9995322b3c57892ab15dd2bc6337837106c60aba577c5b70e8e0e8454887b71ef12b6628983e895a33324392872119ea19cc6784acf953219bc1b88363055e19bc2ca8587097e1d1a54cca990b6e2afe2c3859900860234214820706ee0bc40138ad1152e2b6254cc66f040e010c0468377159e2b443c88abf15320bdc0138ad99d8e1dc40aa8e9a957f0e7455f4ad18452010a567c66f0b812b3639187210a221b52445c86d1115229e43688a6959719dc53e4ac18e4e1c946188cf10b8e33ba44ac03b1a0a171c61e43a9912a16fc1ba85b706e22adc1d44a998e4a1c843c882291e423cb479a87010076370c2e38c8c87530ea4021808d112a16fc1b18375046e081c2dd85b70b1e161c95482f10a3a0fa45608229153210347aa8f5f1eb61c0420a83ba95833c847968f1d1e2a3cd4279870107750ea61d48894957f3c84796881b0e020a6479a4ab7802e07e255ac4111e812ac639387250e461c846ac8dad1b6636bc6d88c850b8e1b0c7bc4aa3957e36ca459c097013e28a244ac8950b4a22cc10381c504e122ce95485950b0e22542de84b70b32010c04684290b721c9c2c782f10a3a0fa445d8aad156207f45518a9b10221bac20a88b2954729e45518f82956316542c384b70e461c844568cf519e633b43608810955b161c2c7851d0b2a12dc3938721044a22b440884151b752a463928a9094c31c9c3928a6094e31c9c3928a70954f145c36a48119e9e20447c547d18fa23cb2551c7270e4636b46d885f319792a6e7a08f7509323d8a54bc4111e2122562c385950972010c44a85870b320234214858f25520d8c1ba8237040e0bc428e83e91176169439287210d3a491c54b8261153633b466384151f0d2a6e54d82291e212a6e1148aa69533161c2c7851d0e4e1c946778cf119da30c420a85c71ef12a5e2c38599011a10a445d88ac95232a645518c390b8a30ba44ac8951e96010c04685990b1e161c1ba836325523e2c2148237040e0bc428e83e915b92a26178827094f31c8c390858f0b0e36cc6d88abb0d8614741788d588fa33c4424c8f1c81571c943e880aa912b16542c384b7008602341ba8363255208dc10382f1112922ee20684111e71)) (q (ReplayFast.packedGroup 6 0x30610980c11e9e1c841bb85990b2a161c1b18f4b096e1c04061803b033e04f400c84291ce20f947a285f3157205e465f8db3182a31ac04a8a5a833f03047a78f4b0e023d2c1b88363055e21e4066413d81823d3c7a587010b2a161c25b8f3d0e42163c79c851909e62ae46e8410b831e0492060c213011603040f085870b32042c21483770b1e0dd41b58363027a0f941f4851d05e20814111807f02f204b209ec58706ee163c1b18519033e04f417889768183042c1b18375046e161c2cc84290b1e07141f480c1040d0716085836306ea08dc2c385990852165425b819f102214d4456410b80320bb42c3808b004e1c9c392858f06e20d8c08583e90a3a0bc4102881d055e179c134801301e9042e200810b05e202d4103410b8b0e163c28e81c515722ba408542ed8b1e161c28c85990842165425b819f10223d7c09e82ed05e20e5445641b785b602ae10482048117022c0558f1125561df4375408ba556022c05583770b32161c1ba83630efa3c8479a8e9b05c206dc21482371cda05e4208877102aa3b1c330c2f1040d06de0db808b0e4a1c8401386330d3202ac790848f06f6167c42388a30fee0e5c1d980131c210b863938723031a3bcc1708f291e4a1b84308c61513f917b627992b6836f084c045419d88224ae2045c19d011602ac01385990b2a161c9558f8b1ef23cd40db863b0b4e00642148e8d07ca10441c184bf0bd906de055808b25563cd42cc8587003210a47468411036d17b60b887270e4a1da42f681b9115a22d43388ac2836f16542c384b70e4e1c947c58f79102205c46d788ad1b5a171c0dc8c84827b16642c384211ebe0bb409e419d8156022c0db85990b0e10842ca92ab1f163d7c30882ed0c76067413884bf1d7622bc2518ceb03722ac2308c08b25563e2c05581b70b32161c2108595096e184429a8811115a04f40b881b905e22ac209ec5870b1e146c2ca84b71ebe3dbc408813d1dd518462ca8587096e1664210823305323d7c40882ed115906de9558f3482e3184439287211545022e0db808b02e2009c2cc85950b0e18ec2d3801908520f9425f863b070e11822f6c7250e4200ec6e185c51b05022e0558f211e5a1c04045803a836f02ac0b885990b0e10840db86bf06ee16542c783630c76067413784bf08ca118428f801902f2038409645359176101c73a41b78e4a1c847908f2d1e2a1c042038dc30d4e037c794419d8c7616542c7858705e2147c5104171957206740cf81710b2a161c25b86bf0b3206dc103823304e210a40dc8a7908222aba0dbc6bf036d05c60ce819f0b2a161c25b86bf0b3218bc0db8207046610a455c86bf02e217b42088a78836f16642c7858705e214741f480190851067e2ca8587096e16642108ab90b1e161c35f85190e422aec422840705e23d6c20a87011ba106762ca8587096e02ac1ba83711e423cb43e8870102e22a5435381f305c23ca20b8c6bf0e4a1c8c390858f0b0e37646ed86c30d8235946e680c185e21472055c19d01564aac7a740ab8156009c0c780c106f61c942d187210d360a5434c848f02e1057617b8206815716542c384bf035a0304055819d25563e2c0ae8f790b4611841c2853482bb168c1b88363033e1992055c19d01824aac2d181ad0b2a161c1b88363096e20440db880b033a03049558f79035a16642c7858705e214741f483e708520e0c0ae80aa836f1ea4573419d8e4a03042d180270e4206dc3f4869b052a3d040d6837506e20d8c33087b10fca213c33681f302ba067411b82028cdb3d040c787270b3e16cc77b8aa5039e2542330c18f036a4a540e98e71002638520dbc7250182168c0138721036e1a6c34c848f052a0dec0c781718cc205c41cc466186f6063c33641b786f603040c781b705b6124c103859f052a0894423924d249107463808ad6836f06dc0e884eb0182168c0d6818f0b2a161c1b88363097e0abc230826d070a067c33087470f6e3dd23a3c37b0a6a1d347c241d1944a03020dbc0c10b4606b41b883630e8e16542c384b7036e1afc060858f0a3a0fa41f3840107061e6c55c837b07322acc3ff92cf03a11e6e3cd8f7483a306b40c7837506e2374c05581b303e608940ce8202836f1c9406085a3004e1c843e987e90d360a547a0818f03a230ac1398205040e08240d08225036d07462ca80c10b461c9439080270fa61fa434c858709723ce47a0924b0d7e06b40c7858f06ea0dc416d82f10a3e3b2c23184f9070a07440f982e11e8e2b8c7a247e98d7e1baa3e9c0c10b461c9439080270fa61a6c14a924b031e1fa417892988fd3165406085a30e4a1c8401387d30d32161c34d84b9091e0a54925859908421afc0c7858f0a3e118c1c287e902e31e440b847d38182168c0d687a90fa51fa62d181ad031e0e643fb87fd114620d440287af15be1da40e5819f036a0a5413647d38182168c2c786bf0b0e147c2ca84bf08ca161c2ca84bf0b1e1afc28f859908421c9c390841515722aec6e886031b950306060802725e51efe3708f728183030401385da8f530dc41b1874785e21f4a375cf4b1e823d3c55281c18e0200ea060d2ab018216542c384b7035a0dd41b88363040e08dc0ae82af157207042c381ad0182081c1b18375046e05742ca84b7102a1edc51a8f74872b02c409a40c1804e169c39287210b1e161c95582f10c5e) (q (ReplayFast.packedGroup 6 0x2edc5dd8de109e63d940e08bac97771c8c392872717622edc6f4803b0d7e163c2c3851917763dfc35386711ef637543168b9b0cc52eee2c785870a320eb401387250e4218cc34c8b9b071d2ede7ab837d176200ec35f80270e4e1c94390858f0b0e1b0404587011efe052c7b2851913da4a3c94d86350d32123c22b4bb18b8a022c562c5990b0e2b145d7c01b084d19e63808678958b2d7c5624bad9efe052c0454ba5949218025d1c1cf036520861d687250e4620842e485c519512e76045837506e20dac1b180e7002e4caa5cdc58f0b0e116428c4b8fa5a606ca5c5c1b3259e215a5c1c29504e609b217ac6d70daa0bd428d4b7386fe0df47a980df1eb12db61048194909b21341cc487990f20fa2566c63715992d8e0aa80a696c34b541d84b5f86ea0d8c00d801d046d2d6e3be8f1c96b3229c3674b53845206ca5a8c0530e752c663b787b0958b2c6439387250e422b125a7c73f24912d2e9679248966713cc22b4b3189e6212a597c6031a012cb6445928e964f063c92a4b2382a2038a41bc04d106d2c867b587011edd2c7e3cf924d03692c769718b1b8fa2174a3b5c3db0ed6201251eca3d06b12c663c887270e4a1c8467f86031a092a4654887910ed12c5658a8e21039e384258ac1cd03aa3c82589c2cd0d752c3605b81789617054418c80e6961314ec28f4b078c72421a582c2530c452bfe1df838e95fb185452485fc95f318dc28a846295ef2a141d84af38d4e173a578c3ad0bd12bbe951845695d3101c1ed4ae789320e6256fceab1d520de23adc0770eb6203256ec6090cfd2b5e377876f09f92b4e24e845295a30a740da4ab589462ad2567c317049a0de2565c6dd0dae14fc54c4ac39c8e39141bc4ac19dae3b541bc4abf8d4e192255ec44316052aee12c86229573222c3d64ab78dd214ac33248ad893a22b255ac29d0cfd2ace24c839695630a241364aaf8b66189c12e8259034d2ab6222874a9557007400d90c4954b0f3482b4aa38db61b5c1a2874895371b7436a83150df92a6618d86fc952f0b3435c48278812209c1d84a9588fa0e3a53cc1d3036929862d583c10719296e23d8462948b16bc5224a5588fe415a529c2d70d71293e26c84be8a0f140c283859c94934bb43dd4a4588fa0e4251ac63708c928962048a21a5aa0e623c7c3db100e1e3a4bbc43d0c4522f61d683889177104c95248b5a5aa0e5a458c6150ba122be31585a90b4d22b614e80fa914b0f0c1c74839839a20e2451c4070731227e007873a912f0a7492447998f320d62444c3ad08ce415a440d26707bd21fe1f58467072121ee2d59057071a135c2a1859c90f313ac22b486d875a21a6233838e90bb07343c1485387660e5a428c2730c971a9c32548299052167a427c40907b6499c1cc484da56a114a424c4e901cd0a4614881aa908f0ff41c84843868605e2420c499093a444241ec1d51073003c0ca4837817a0034398875700e920d6008819480f718ac03d48338b660e42417c63905ea09ba414d2a308a5209e1ed8823875a20761f5838c902b18ac97a481187de0f6a3f1c7e30afd202e27a84568ffb10241cc473f86fe1cfa0bfc37f1555049e0c0812681bb05fc06e47c58a5a1f1229bc2c90a6d1fde0bf930a8ecb133c3b2461d8e3618723f9c17f149d1fc616793168fdf1c9499c46af8e3a1aba356c71d0d59050e0bf8142828305fc0a0470b8e321c2a355c71d0d551bb638d86ec832b06340ca439786f60e5a0ccc18d0331065e0c68196832706340c940cb8306032a082c181020904060c081008207060408146ef8e361bba379c71b0de50f6e1be83da87bb0df41ee43d986fa0f621efc37d07bd1f8e3f987e28fcb2104414479990821e62005c7e500151dde3f287768eb71f943ad478b906a1e2a3bac8350ee91d6641a87588ea320d43a847cd90f61f323e1c87b0f851fb644b88268fd7225c41147d9912e1f623f4c8b1105d1f7e45887de8fcf21b4440478990da1e223e9c88910b91d5e44487568fa3228c429474f91461d3a3e3c89f10fd1ede44f88508b3f21342cf457f908615fa3dac83d0afd1ec641c857e8f5320dc2bf43598fde0d6239ec7ed06b1002e39e800a8e5b1cb4005479b8e361554360852b1065114e1bf845288af0dfc22b416782fa059a0b4c17d02d103260c180c8836b063c0da41b3831e06ca1ccc37b073105ae0be816a8e6f157c39b47498e421d2232fc7230cbd1d0639187408e97062c3a540c78306031a07ac2cf01e91dc639193028ec31e4496d40d983160362069c18b01a503460c580d081af062c06b40d5831603520a8c18702a105e60c2817882eb06140ba46238e4e188a310c7270c41187e393861e8dfb1c8c37e46bd8e4a1af238ac7210e291aee39286ba8d731c9435c46b78e4a1ada35ac7250d6905de0c281768e271c8438947118e421c42387c7210e1d1c36390870c8df71c8c37d46f98e461be237bc7230ded1bd639186f48e87062c3a14357863a0d5a3a6c1db0e8f0d643f586eb912e1ed2336c6df0db519961ac857f16a61fc22f6c1470265179e3f383588a6b0d643f987f08857063c948442586f612642f643958b3e493c43443778856161421242ed80a61d820f0c0552581042e1bd810a818322f43e3408b8182022c013863b0389030695580c0838b16ac2d3419f87f2088a09ed2590f3d) (ReplayFast.packedGroup 6 0x1d8404546798f22100404586790ec32d7c3b04679815216cc77d840101160eec39387250b5616bc7aa8f590c2a124c1c283c31c3218460ea8adb1945124e5af8a9087770eec0454395872a28ca1ddcb730b663c0c3088f7f01523d5c2d1858f0b0e1afc38084930cf2211428c83bb0b563dc2422c5a315c919e627584f308ca3d92249c5b31e0606343088f7f01523d5c1be928f11161c042d1848f0cfe0a5424984f915123b7a249cf7f01523d5c1be928f11161c04247867f052a074416d84928c2306340548f5706fa168c01387250e421a640a5848f1eca18445988f828c2302a417a42e1965a19e20d7c953163902a60548845158a06bc5ad81af108a02a417086150b563d8a170cac5035e02a435f80c316422bbc3088209108a1c9c39189ff13fa17e41f58ad5109506be3088209158a2114393872306fe06bc30a82e113fa49543e992ff0bf22b261f5884b840a0f9c3bec2db09d61b32170cac5108a06bc30a803b0e021b8417085af1f090b8630a803b0d821c9401387210b461a64247877d1096063c170484b86fe212a3dfc5a3004e1c843928699091e0dfc3be8ac91e5106be2d581ae8ec3030c3938723165e33ca109c225040506be562837f108a02a42d180270e4a1c840d7863d0dc21efc3808f750d360a543be82131e42063c41d92cf252a492473e841d0ec106be3088209158a21147b985b11e02063410281af14930b6c1bf925525fe0bc436684f71db506be1bf85a3004e1c9439085f300761c043608f75035e1a62308cac5108a2f140548845158a29243088aef0b563d8c30a85fb16b71b842d78f6695df02a442d924d0e4a009c39085a30d360a545ad8213252a006c73c4a4997962b1439280270e42168c3088699091e21143be8a4915de17f430086150dc22f3c79085a91e512f3e1bf8ac895df2bbc4304a498c221df40458bcb0e4a009c39085a30d360a54562884509d61b0427b83e90c02107442d8a49249a3b1c94a8e6097972b1430886bf0152163c2c383eb07ce14741f2808b083a29261ba83630efa08dc3304611958a211405486bf0c222f2c590837f0e0216bc7c286e10b561c9c3918f750c2a17ec4fe8a48979700ec2f880c28c2318443808bc58b5616bc3df46119ed60dfc3088f850b623c240c68bba8c230dfc37085ab0e4e1c8c7ba861117751efe01d80c30c2a1efa5ddc7bb15fa4bb47ba86010b521b847c24ac58b662b1439087230b461b547868ac507ce0fac05487210e46168c36a88451776083c1fc8e5897773dbc0c6837f15fa16ac7bc4ac5958a022c5af8660958b02a42c7858725561472422c8451d5d2a9e0c79297252921160548f6506fe168c39287210b2a161c56288451dbe2eec25d8f7f154e3e0c38080c31bb627ac971928f10fa4a6c33f8453052a18fc136828b1ef52a9e2d187230e422a9a5ddc8451dbe168c0548f65158a009c39287210d360a541bf877d1e4a063c94792dd253603ec22b8bad82a613ac566c2f1026921162d180a91eca2b1401387250e42211434d8295159a2dce9558f82959b022c0868f650b1e161c35f84f70a3a115c1f48817083a49343be8e81252a3c92422c10d0b463d9456287230e4216542c7858709762b3416d86d70a3a21147c14acd9efe168c56292ab1f0613dc0bfc70102fd2b1601387250e42123c24e86991efd221624e884a81532b1456687270e4a161c1b1808b029610740bc8bbb175a2dcc75d8f8b1dd605540548885126224cc60f86730ce2494407d48859f0618542f78f7881532b34045814b158a10745dd8b731d762eb477581551f06161c1b18179110a02a25b9cac5011610745d68acd02962eec2c3836302f210043908b731efe3abc76f870100a6055449e893f24aa167c395873b014e028c00182291c4600547924b73958a022c5e287010076030c2f880a981520f845b94bc5958a022c20e8bad159a052c5dd858706c605e420087270e463adc773805302aa16bc7c286e1018624e4610893b0c0a167c5e1c3a9014d2eb65d68bb097773a047468e890e0200ec06186150dc239f42d48e84976f014c9624bb18a260f9a5d6c5a3158a0f841c3846297371b045f84b738b460e9c2324ac587ca2b142d9837506d6067a562c08b16be080a4ddc3f907c912062408460904331dc63e8605185d204e31d8ae481bf037c04542f58c721c8c390858f0b0e0bd206fc0df15891da601385a68383170c216876881bf4aac06f845d011607042e18f5f1e6a10b41be8df90b8a00ec2aa8717104214ac40980171c59204e0c7883b259e13442e583b5107e1e0c0da88c1066a204a411c2290f05204e339870a88bb0074045442d86ea0dc421641c1875a20742e280df03824aac39385990b1e161c22e9271031a26ec4f68f0d07fe147c178821b01162d7c0ff445d80aa224c746442d802e204a0e0c0df25563d7a06fc3ad0d7e2ec401d81c1175a1b043708823176e1c9c1c7845d13da037c7ac927100aa224c74240df96e61c9c4f6928f2536119c06f842d091e11447a9927100aa39e4449c01b011510b601d80270e4e1c943908dcb0ce210b4952889288bb163c35f85870a32113401d80270e4a1c8422e8b9b0d321c044494bb78e4e1c942c785871bbe146423f838e975b1c8c3938bb113fa27fc1d681c10f764bb440e85f883832ec439387231eae)))) (q (q (ReplayFast.packedGroup 6 0x2cd6103831104052cc6116825904052cbe2b5871285d30ba4596c14902592cae0c6818f00560b043a3c74703ad2c86225825f0c452c76380867e885f13642174b17881a0f7a58ac3df15df104c22b4adb8e0227da56bc2f702692b5649c86c312792b3e1fb83bf06c52b261648a4894e329c41034ac586862a462b4817894fb0d0c53dc56302f129de1ef875f014d29ce19e817894e3080c524c2550622022a51dc2c9011526fe10a820292a70e6c21148b19162206a46ec185030e0bc409648b1912611fc1b7836906e60d840c68efd116238f40c68efd031e3bbc2cb85890316006400e80151cca3a4c77a84b91c16126c05e88dc916306340c78eef0316061c003808325d60fac77c8019003a39947498ef50936213a449c187031241ea43dc49b258d21160c58187010520760c2818924b249341cc81b501e203cc53b481b830e0624072481984c204b2401c18b030a062458b8a11012a2a2a3f8c63b08c103361bd80cc8fdf111c30f47c181f60e643bb87fe8f7f135c3cac56506c51d3e03a80350e9e1d523c9c63904dd1da619e8563025605d23b0c4f907bd1c9e1be92768e4b0364391c25104051c8626d86ba8afb15d42bd857d0d860cac56b471785ae1fba383c5670de30d1434a87108dab0c7c37d461984be0362308c3c90bd5167628883e68b2b080c19d82048b1f14f42a184628b0f0224041825701ad11ee2c5814f08f603a407282d110b1009e0138ace8a0f009c43d445d804e141a217c0270de10fc6013842e86f3009c5954375804e0fc21b8c0270fe10d8e013859c8117009c1bc403b86fe4a72013d2ab004e00ec1ba836308ba022c44982370406163c31d85870cc214741f382070b2a0d5c132801706e2216407145ef85b6081a2edc6150bf617e42ccc209159113be17a8c1a89a3044c5c044c9809a1cea249ccd319aa1b04668442d84e6193220ac3f909990eee10482028773156c19b87c086d74b8c3e888b0841b2d040768a72838314540974171966a2efc08b8bb882c30bdc10240c5818a05020a1c143018e1d143c9403b80761da20a5c18f14f5037e0e981b280874bfc36640278116010c01d80270e4e1c9400e80df07720e9c1d185e5082a3c8206fc043003a006c736859906ea005c06b858706c605e401d80270e4e1c941b882af1e5a052c1d383a30bca10b479080df0382206c53e86730f29052e021801d1e5a0dc41b182af003639b41068161081a05c2021c0430bde022a066c18f09460a740924043811606b410685990b2a161c1ba837106c6005c00d885902f2035c0fc814b075a0e7c1d183b9055e010c0668e5d1c023a240e9829d035f2e9c62a80ef153903361b88363035a0ee415780cd14e206bc0e98e29053a38120d7cbb3190a025451840cd86e20d8c0d682af0b2a21641be8725019a0dac7028eb703a619d40d7436b853a03cc0788e2903a629da066c7270e4a10346988c510b8e34ca021c37106c606b41dc82af0b0e05e4392837506d639f456f8f7502e20a7406680430ce228ea0a5c01b041a00ec1dd814b0772123c2498e7d1ec64aac02a8f7909e6115c40c8807103a0f72249c1ad07760ee41d3841586ea0dc400b81f909250eee01d80270b2a161c1dd85db09750eee00d8587004e166421383aa841b022c00d820c8773009c39287210c6a1a62106c03b004e176c10642f59ade04445cb420d8b1e4aac2c385191ebe39d47ab803b004e1c8c1b181791d4608341788ed3082a055460d86e11eb20b0e31785a6841b163c95585870a323d7c3918721026a3b4c20a8155183a306c3618be883cf014c5b140c3a586029201dc5ab0b66200c01d40a989ea4a9201dc0a90b461c9c39285b3077600ec36a861501860fac0f383f31e023d540c6837d0b5e3dcc1c584670f761f1c326827308fe3d8c17a826f14923de20f3c3bb0daa030c2fa8615011616cc0f3837d0b563c040c6838507863884007883b0f4a06641398b9c83cf0eec36a86150152079a061c6d50776185405480c303cf16ac7aa40c38076030c36a86050776185430c8611011616cc05485a3004e1c9439187210e2e16642c3837d03ce0e0c6cd8ce718fe36944df8427073602dc16186991b3e300c33884c90ab205f419b8f090d5a224444e93610a6a1c2c1068bba83cf00ec06186d50c0a022c392872303ce2d7c68141e78e4e1c941f9803b01861b54302808b0e46079c5af8ce483cf0eec36a86150b663c040c68df306fa00ec06186170c22022c1c9871709a20ee40f392552556201c7bc83d90e0e13bc3da46d58076184404580a90e4e1c8c2cc8587175e36fa01dc08b077616cc05487270e4a16ac2d7876100763d547ac86e11ebe1b547ad86a7194649cc00e8f148dab02a40a582f480771d8401d85af0c22022c2d988451e0a06343df8f870e421c8c2d186d509d61b5c1be9255100e0f7c17b80571dc51efe38086c11f0a052c3df8f66908b16cc1dd808b0c2216ac3b080a90e4e16642c386e125563c3400b801d00362c542138c868f23015c1ef47618b5e16ac30883bb0b6602a42d187230e4218542f88f011eaa3dcc0c6837d0dc23de436a84eb0cf349a41ec461181160eec33c840d0b56184430a801b1cf91846045801b0ec216bc2d58679081a100404585b30e4e1c947348e7d1d0a124c1c283c30c2238023b0c7910802) (ReplayFast.packedGroup 6 0x286646e8ec88bdf062c0c38189148e2c045c38c7300b62862047c28910e5018602e818b013a0064009801b030e237476c92eb16ad017604e818b030e017473d804d25d6392202ec3e507d602740c581870b360dcc003800925d62c0c0478e2f1cfe185457e806100ba287a04dc2250bdd023e04e859b06e62c0c0c5818725d6001c004804d011e393492a87dd0316061430a882d01360244516409d8316061c41092eb0139290e0c281891a7e30540768b28944f08dc14c409d80be062c0c284eb013a1cfe39f804d00a6315a39fce2f009e316a25bc5b725f9027600c801b002602e41128a43144e0d841b782af089a165c2c484b70e7e115c40b9259249a29a47958e531d6a02749244a69831606241cb8a691c0600bc0188a1094d3062c44b8e3f1c1e02740178a3894870d841b782af089a165c2c484b70316061c7208f491d3a3c3c24e829d18d91cfe22685970b1212dc5218f491d3a3c3c24e873f0365290e1b0836f055e062c5138457102e49649ac924d036638fc74c8e0f013a0e5c51c802d01f1289e24c849b1d6902760c58185030e0624521408f8316061404c809d011e289a521c20d00b6130202fca6900be20862da86350389017e6348b8f104231740268c6b00262e3c4108c6918ba0134635801b1486061400c85970b120dbc2cd8373031207e41e78b8500be0f846308f191c363d8425c8ea503a631cc550caa101de2eaa630c37306de07e42cd8b030b120d8428885130e263b647628e0703a631ba5c2cc750a263b641d98e069487318479d405f8316061c02f8a4300b62e1263ace1b07663d82638d2bd076120866348b8f0b120dbc1b4859b06e60d84029804f1c5e2b0c00d80190a221c4c581882118e12d5e0278e3f1c8239242cb836f030a061c2cd83731bf607e41e781d307662d5c0878baa904338fc7208e490b2e0dbc2cd8373002602d46fd81f9079e074c1d9882098e338fc7208e490b2e0dbc2cd8373002637ec0fc83cf03a60ecc637cc7d18de180c63b4a6998d22e3c2c4836f06d20dcc1b08c7100a6013c7178ac3003600642888e570e2238fc7208e530b2e16241b783610e0238cc15784bf053a29a2638cc69171e31740268c6b0036006463a85131d8a3b2477285970b120dbc0c5818706c20abc25f8e8f053a31c263ac8dd1da931c62518c6d9472016c5b74c6b9cee144c72f4c69971e31960c5818725d5318e0d98ec498c3144c7644c5fa5a6065262ec36f06d20dcc1b08ac30a2638da5c7cb8f18be39cc0298c5c98bf2e3c02b805518b7237472f4b8f971e062c0c3808318b6390c0278c5d91ba3b3a62dc05100ae315e46e8e36971f0fac0c58187000213ac00c80130036237462b8205040e08241128c5b1d9e3c4c70b804f1c864be477c81cd171e065262dc36f0316061c1b9805100ae3a3c71b8ec51c0e3b2497c840703e23afc1ec81cd103a201262bc36f031606140c3837318ae014402b8e8f1c6e3b147038ec901024be40fe81f11d7e02e40e68401103a20141ec4c57831606140c38ecf009e390c04092f9041207f405c840106de0dcc0f88f131c2e3cdc7508ef918ae073440e879e8cf3001c004867898b31b845d24c579e26385c41c8ef898ab05040b387970f1920061b783731001314e0c28187025e3a3a218c10108620d520b4c55b066e05a2628c30d0ddd313e317826c9433062c0c481cb0056012c6fd406384e603aa02fc18b030e017c0318a18989b18e417386d6815f10fc0574c4b850e2e32148c21905211cce27b8456898328a40768a1082070b1426a81030e66032225ec4c10b0612f2623c093066605aa622c2c9049e06e40fc4c43858a1aaa620c56f02f130fe31d8c3f104a09c261fc63b06862b140bb856308c930f627b92a498771a8c34d84ad0d7908862a0851c843f087c110808a8cbf0c6c32f4c39883a0f9261bc24d011530d62de93249867136c35a4c31836200d2617c49b08a530b62af84289853051c0964c27858e009a5e1cbc310dd308e10d820497771bdc37e85810a7e1c5436e497d869615bc0bb49758a7e1bea46cc5b325c123464be80931261231e46889251776231a468c97511a2027c46c497581262eec4ba4c1f840a081c10c82150462022a2bbc21b0aed303621e861e940316b42da93248aef080c10285950aed27562a489d4815f094405780d4934b269450086c313f92ffe36186c713e5273e5ff8c0d12fa18244e74c0d8c0a180c4ba4c058ac21b4c3884c0386920cfc1034bff93b22804303898297fb276449e809511dd2fde27284e110e92fd636c8bf38dba18ac37e4bf18b660cea4eac6d513aa1bea5e7cbcf07c92f762ae836309b2135c43a4bdb87e2159443a84d706c52f3e2d9883307ce0e3426f855f0a7610ec1b1442f8aba10ba5e2c6150bf92eee04b8095123115de10d857717762f140d54b1996321bba5dfc4f325490cee1028203034e06ac5df830f067513a62748858978b0c3c5e24bcb840a080c19dc33b178b093c0454bbf83560b3c0d341eb83d606a25ddc21b0aee0b3c0d548eb8dc21b2a466c8cd11d617cc4724bb9817a00d25d7c54306c52e9e10c820493ab0c54102496392c6273c2f989d4973b0c4c10249e98d361a8c26d86bc933326644f4867714112dce26e885896c7024c4774b1589e62c525afc55f0aca11925adc5111469)) (q (ReplayFast.packedGroup 6 0x4440c58a2b05fe124c0bd8187069e2ed40158247058213bc01e8a75182e1c7c21b8559064a2f643448c190b8e1e041608247005606140c3836906e601640358171020a088c3bf81910af214922acc2c10e8913be24982c1031606140888a2b05fe05ec38c832b0e890d3e0c281bd0222062c515849301fe05ec0c383690b221a0444e834f056e0b1415e8bd918322f441518c17086e1a2401e868f0cde1a2c60985590e16230441f84ef0e13195437e468f830a061c0888689007a062c515843705fe165c0bd868f152e13bc60d86d90c7a3e2437788b70e1220fa344c58906c21a2438a489d837a04440c28187113a0c9c192832b178e2f6401e81f383e620562c48361143907ce0dc858906de0da42c8837306c21bec37e86ad03e61c543498814943b1c545a58712913b06f4088818b030a28ac2cd8373113a092c3118c1693471bbc60d489d837a04440bd868105fe179c22a81bd05fe03fc16f48998b360dcc2f08b028f6b00b40824681830a1c7c38e8c17054630620dec18706d216440c48681172e1bf40de86550ca603aa3a2c02b048e28f20dec59106d2061c3408b970df61bf4315863d030a2d0c194818b143a124c2cd8373172a0b1426a86e716062e4c12584370f6a227417e82fb16ca2da432e85a7037a2d7401585c70d5e226414487450446016406541bd86de0dcc0cd81f3037a081a44ec1870316287412584d5058a1c7431e858902f60d8429a889d15011ed60c38681172e16441b486ed97e61bea373c59106d21bec37e862b0dba1ab62c4836104f21c52340c185030e2d0c194818b143a124c2cd83010d022e5416284d50f6a1b9c2e18a6b0dbe1b6426a82c50e3616240bd83610a6a227435646e78dbe0b1426a87b50db21c6c0c3818b143a16240bd859b06e60d845818b93049614d41ac889d14fe1b9c356c9a30d591b9e45c86df0db203fc37386ed0d4e3df45a5c6310db51b9e0c383730b362c0c5c9889d0316287421b84d5058a1c6c0c28b4302f61b9c2bf8a8d82b20402373c4d50b120d843738a819886268e33787148f6b061c0c280ff0b12166c1b983611f021ed4388803d1502170c58189a2950306140c38b430ab61c6c0c58a1d02f629d45c9824b086e14d4332889d0dce1aba53ac59b06e6188a3dac71b030e062c50e817b0b3619bc3da85c30d5a227429a8a6b8486092c5b28abb17251ed607f8f81030e166c1b98a6a8d031b7c0c3849301fe166c1b986810db23e043da8a6b96063ddc4d1c61517251ed607f8187031628740c28b430f3238ac016802b1712178c5ae479980263a2c0aa8eb88d031b7c2cb858906de0d8434087110d7218ac36d46818dbe06140c38b43092603fc340868916e203b436d8eb881ff16241b086bf0e2603fa3a6c18b030a288c1258bea8de706140c38bed02262dfa268c185030e13422efc185030e06245358113150113be08885391835124e0c2818703122a340888a748547166c1b985df160503fe2c883690d7e1bec0c28187007a13bc6428b7b1ade14e41868be90ab60cdc0c48afb0316290438c858902f6166c1b986231ad6181412584370c06124c6ad82a30842109c04686f30f6a1ea433287450f2e032407f816a8de7132c2698d6307363532151c59106d21afc37d84ef190a166c1b986231ad6180c0c58a4104961814380818517d2061c5bd8d6f0a720c342ad833703122bec38c817b06c22d2c31e8799046e06b43798c670372347c07682b70bce1f5415146f3849600ac16085350e9a22e430a86f28f33062c520859b06e6188c6b5824b030e2dec186818915f606145f489a3116205ec046801b04661e64644861510764b3c9248f1f04f23caa5a5c59106d21afc37d84ef190a356c0c58a410b360dcc3118d6b049606145f4818716f635bc186855b066e062457d89a30e3222c42c4817b190e10a404682330f323224370883b16963c9a644cf431e462a3c0778eac8f3303b415b879902d5321e20e8c870dc239fc0aa8eac990f3a0c0aa8eb089df06140c386c70d8613ba642c185030e1b04268c4d117dd320e0c5818706d20dcc041822299033b3c71b83ef1db930e61fc89bb07ce30e41bc838c98ff0d2411b85bd0e2931f6126822298f745540aa90b898f30b941024c6f8f0e047a636c54102a131ae16986590d79036612b80d88913014c0054483890612241b14c69831e002a53bc40d045229da632c3e708720fa2630c53d07fd31762d9928098b70df4206928694770bc4143826904de168c3308205035209341a082191475315e23380e8971f0bc41024b878ade1c425c2c53d10ea11045ee4b57846a08bc0454ac984de0b1c1384873867206ac5648872946b015c20388a324ce1d823dfc4390c6e163c31b8a350f7e118a594c47520ad29a62a48390943f16d40e2473fa4aa1f74416405f8b6e0f042d585e880bb2e3c02f84eb00ba119c003800925390276964881680bb01741f0818b030e4bac04e83930b2e166c1c583910b560f3c009873e9433083c41a45ef893a05fa04ec09d00ba0f8461c88450e7d027602e83e1108a39040278a1880c3018402680531c6d0186717804f1cbd01760c5818725d6287c030859700be113402e801b0b1212e41b98013013a0dbc00c81f90b360f3c5ab88dd1c0e3a3c1d9849b0bdd287e02e80190026006c04e8c6516ae) (q (ReplayFast.packedGroup 6 0x2d1c35c85d90d06169a0acc1850312061c532859702f61ea43329361056e0b143858b39168e19bc54b41278b220da437e881481d7040c0c38101008a046c0c58185022e284c53a8b45086e092c38f818914ca03fc0bd863d01d62d2429583010dde22dc41f84cf0996135459f8b41168e19642928b37007a0af42be40eb86d2164437d862b01d619742d340eb830e062432880ea82070404022811b030e061408b81890b120da42c883610aa215545a0803d0e2a1c4c34686910b4e1b6c37e865b0cba03aa022c18b030a166c1b981031446011421b862317d5011608085df008a1bcc26a817b030a061c0818b3b0a5a057c093803d0aaa15fc16281150316288c49088b102b1049e08085df008a1bcc26a82c502be06140c3810316760454296818b14462484458817b024e15fc0acc15900461ce20acc52f0209049e08080450de606140c38103167614b42ef855109e22f9c26a81850b120da42c883610e2a1c4c33786910d1a1b6c2d386fd0c7a196c62186a117c901160af8185020604040c38159024e01142a8855517ce149401e415f830a040c0c383690b3616441b9871f0e321c6c5f5803d17de2c0c35686fc824f06140818187167604042ef859706de133c26584d317ca2f9c5ef8525007a049c3a6815f037a1aec35e8c6b0d16194c5e68bd309a20c1c15e83310fed06f6093874d030a2fac0ac818b14460dcc1b085c30bc62ea401582c101961d9c37581db035a18143018bc117c605c605a823682bf06140c58a23030e2cec036838117c1049e2cd8373024d05660c2818b1446166c1b98437086a2fac5ef81278bba2c0a022c101030a061c0818b3b0a5a062c51185df02f6166c1b9883f0f6215fc45b87b926124dd4297804517d62c0c15185dd17522f7c16087b4808b04040c2818702062cec296818b1446177c07f859706de0da42c886130496049c31e86fd0d7a1ae426885c30b6a18742f885f317c205c40ac8be5008a2f3415e87b507022f7a022c185030e2cec186815f00b201120afc36906e6088c2d6819b070217a20acc1850316288c0c38b3b06d20dcc32287f3179a0164111819103362ea401582c103b9049e0c2818716760da42c88c5117de1bf4329847317c9040e093859106d21bb40c581870202044c50b8a7516fa10dc1258185024e00f438c81030aae177c07f817b09a21b642958f810c2a3ddc0ac86f3058a1354332883f0dd2226c35741598316061c50b87991c5600b40158b750bc62d5209cc3690b222fd2093c1870202044c2cd8373024e188c5be41278202044c0c3815f16ce040c0c58a170aae177c2c483690b220d8438a8713027219bc31886f309aa05642958b810dfa18f40938c430d221a4c4488b7916d61e5c0798c4682bf040c08085570226177c2c4818706d216441b983610e2a1c4c337863102721bcc26a81590a562e0437e863d024e310c3488c7f0d2622445bc808d16d61e5c079816a82b304042ef84d5058a062c0c38113142e10dc38f855702f60da42c8883f11361aac31e86fd0db504e62c483610e2a062c0c38113142e10dc125871f0aae177c1b7817b06d216441b986890a4a2dac5bc80ed056e3ab4265861515be1ac437e8eb1156e1342093c18706d21644295852717022ddc32886fc8207062c0c381010226285c2ef818506a20cdc0ad815706660cbc01e8b6716d629d43448b7d0de610dc081802b03e62d52080c1bd0b360dcc2498189037a2bec1a78d6d09aa0b14277818716f6062c520818517d20dbc0bd83690b220dcc1258437024e0bd437d86fd0c5605640808305061204e46868cb30f021974010802b18ce066c07a931b03f505660c48afb031629040c28be9030e0cdc0ad815706660cbc01e810319a2347c356802100563114633410182b210dc125866506b204ec2eb8a7f018e0554080415984960562093c24b09aa0b14186812702b3057c0ac8430824f0c3429c843704961354162866502ae049a1a7c4ef037a062457d818716f6062c520818517d203fc2cb836f02f60da42c88571069e0b0415b82bd18ce347c68682a30d1235ac01e84370ab614cc37e86b90e2e0bd43378d4d0a72134c1dc453383122bec0c38b7b030a2fa40bd863d0cb219546b082f50a66133c58c44ef837a166c1b9871f0927188c6b5434f837a15d42b8834f03122bec0c38b7b031629040c28be901fe165c1b7817b06d216441b9835909fa0d542eb8a7f09de1dbc3758d4d0ab2319c01587651ac2124c37e86bd05ea170c2ee85390c3a07746b58191086e17cc0658cb300b2088a2acc1bd0aea15c41a7818b148203fc1518559086e35aa2bac18517d2061c19b832f007a1a2468f4571830e06f45bd818517d20da42c88305061a343438482f48ab3062457d818716f6062c520818517d2165c0bd835909fa29fc3b784ef1a9a1c5c2498d610a66133c546866489df29fc26987b4892718f432982f50a721bba1a7c18b1482091c1258c67054635aa0dec0ff031606140bd8187092606f408882ff14560d3c2b8857b0aea133c26584d309aa30446098bfb183213bc292803d0ab21a0429a824704962ed444c8c168d03165c0c282c1057a2ed45e886590e2d15662cb836f030a230c45c870b0cde1ae431e8653134514962c483610d0e1c52277c185030e0c941958bd90d1200f21a7c185037a) (ReplayFast.packedGroup 6 0x100443c457d85e60b8a2bdc203044a06ca2bac1cd107206cc2b9c209042515c6288859d0f7e0fa224bc4970365156624b84528aaf13d402b92888a730bc4137453591760f72299c6ff0d9d124e249883a8a5f063c295c4f30075149642c904b09ba0eaa291c4eb07d60f9a0f2c1e52549148602a882689e300343a744ef86fe20a2268c5bb18750c960c18b2a82e30c940b844cf8b6221ca265c3bd159d0c360c6889e81bb0c3406e449386f631a2239c0d90e4910d62d58610886708b44df439d86f60e7215fc5af057d07de31d846483eb07dc1b681f488630f24594442d80ae1d820acc33f02b10f6e2708c6a87a70d2c5c343b9869631021acc4e50e2d0d462258618869f0cfc602432b8a921b52183c63b04e10bd62d9838c85c718ec13742c58a9a1d02151c4eb091e119213cc41104522a3a0fdc2e516ad07ce29185810a410776251839683b71f743d541bd8c5e19a20d3c53f0df105ee0c082bd09f905c617d82b30e79057e86a840721c1056636981458ac21c4a0a1c6151d5905063e3864c827316f42d34131844a02e2092c3e91d9d045e0c58185181229440498cec81ff18cc2b940eb8c5e0a2c13740c583de069a022c437019100f60558125022e06140c38131007a3b7407f8ecf010e03ac0c581391d7e4be471b80510282050c77486db0dbe180442d8861249a49d41ee83db008a286c51f852d06520312022c095008a397c00c8c62828706140c38131007a03fc0438edd1d9e0df44588ba50d7e04940c28187026200f407f80870b120d843898142828300f40c28187026203fc767818b25f238dc0288125010e03ac2c483690b2205640a28a1b147e293429682ff02820ca42ab878d18aa115407680ef05c628dc52586bf0d8e1b1437886fb14c505660928185030e04c401e80ff010e03ac0c48af5161e29bc194852d02b2031617f80c482b30da42c881890d7e1b1437d8b10828b00ac7038013002e314c72f8ec901de213a0a1c4330d821b0c6aa4139832204946418204824f219c3064125824a061c0c48144824b061c2cd859101fe0ffc0c5808104120614098803d1dba045c043836903121bf477086db1dd21b84300885f0fce206c233842d01c5046e57783dc818b0b8c06287e0822f06140c38131007a03fc7678087116216241b7818b06d2166c2c8837306c2188c08b8ee50e2a2fd437d8ee90e02046c770862d158213cc5cc8d711b42378c6f38a5d05fe0ffc29c805924e201540a1411b830a061c098803d1dca1c0407f8ecf06fa021c0758edd1be222c42cb836f031618f43708c590d722e7c6f68de714c635dc17e806b1bde185c35487c4822f166c1b986231dba22c42c4836f06d216441b086310c5218cc37d8ee90e263b8456086e109e637846f38603020719e493840ff830a061c098803d1dba22c41b4859107d2081c102840107ce089410483eb01fe1bf47708103022e046c3188c591dd1046e0c28187026200f4458858906d216441b08ee50e2a0e545fa8ee8822f16241b7836906e60d841bf8ac10c6618dc77287151dd21c043708a0c820706140c38131007a3b741b086db1dd22cbc370810313ea283436389a8820722c462c40ff840a081c2c4818b030e0da42cd837302063b1411984291cbe16fc07f83eb041222c41b7836906e60d8410d85b1002a38dc2d38e070c5a2b041bf883682070dcc1038361035a05c2080c18b030e0da41b980ffa5d6088a075c03d030a061c09880eb020603fc2c883690dfa3b7430a86ad1db1021e0c5818707d6320404392f9190503fe08181010b120d8407f41038272040601e8185030e04c42c483611dd2040438981030d8a1b0c60e410397362fa2080c185030e04c401e8ee90b220da437d858906c2306c5f786c70e263092022c22503160614200804481d700f40c2818702620da42cd859106e603ac37d8ee90c462fac60b86c5184103ae09c810101d600f40c28187026216241b087150c6219b476e81850316166c1b98623145a1bfc0c3860b10ca4bb42fc85fb07d601b410480871c6d0406075803d030a061c09883690b2204045fa859b06e6188c200818b030a28b40818bc9008b02e40224103830a062c5168c170dfe3b7411284010316061c306886525da17e42fd83eb00da0f4c10483e3010e410a080c58906c21b7c08040eb830a061c2cd837301d6188c5a240eb830a061c5a18b3b026200f42c4836101d62d243628ee902031b6407fcb4b0e2903ae0c28187026200f476e86150dce3b62022c0971cbd00f60c281870202011408d811714ea2d140c48a650b120d840758127007a1c5434882790d262d0459c80f11d5a1854754403d824e18f40758103030e0404022811b0316061408b8a1314ea2d1421b824b0e3e062453288fd01fe22c40bd83690b2200f45fa832b0df63e045a486150a560c043778f77116e22e42dc85b7107e14d47988f4d0996134c16082b70249049e07585a50206061c08080450236062c0c28117142629d45a2843704961c7c0c48a6501fe165c1b783690b221bf40938b490db600f429583011f020cac30a81591eee13542da86b9168d03ae08181870202011408d818b030a045c5098a75168a10dc125871f0312299407f859706de0da42c880eb0dfa2d242958301024e00f436c832b1f0218547bb81590996134c26a8b41167a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c11c892d01260ccc11580c1030608544b384331cd642340b5899501da0ad447a83090bcd05ae4b3816712f6063c11c892d01260ccc11580c10396060c05d8e6b02d609844c3830305fb0aec2f3416b92ce059c4bd892d06662b344d082fd02d5059e1af824d16ea059c4fb87670e25156e8d38701235105ae470894f030606340c7816b130e0a1c5bf416786be2dd4126825111c2093c4a7825313da1c7c5c78177125a0cdc4b381670ab623d40768325132a0c0c17e87d5130d156e126825111c2093c4a7825313da1c7c0c1896706da08e4184816b130e08441a982b5132a09841024353831a063c3a34211804200bc82589ac82d708e40c682bb25bd059e2ad833711c2060c4b38239031a063c16088f50612059c4c382bb0bce1cf43cb85790f8605ac0eb80bd0421059e4b3823911c20cdc16088f506121ecc2ad83370306063403582110f7a0d4c3cb84fd02ce0ad408889950fab09844d0430986060c244c387b381b62422160c18d031e00ac160832503ae0c0c17e87b3130e26843ea8261053e26525bacb81159a15b45ba4b81849e09341168b79125a2dec0c6818f16ff2a3c8578b7d82aa443a5bdc28703452de61af931296eb0fa45ba89cc96ef15b44e6860912f6094c30189ec96eb22c451d8661031a063c116919d081a42ba5b9c2f103fd133e267826e96e318b423085af16c91ad61a082530115139627286b496db0b4c35d40ad810610fc0568586890318b42404b6b87ce118c23285430d17135c3454af787662bda5b4c53b09ae15741b14b6596ca0e3a424c8490cd12d9e27986c896cb0e44217846296bb0e3c1c684d7175d2d561fc838c96a313dc4904b3d844a19822d4c24d16790b0e2d482c2969b05540504b4b84122e3a5a4c1ef189527d602a89f4916f063445b4a3f887628fa5a3c37d1075227e02a889e968b0df42cf42ed831e0bb25a1c37b0e7518361be860c94ef015453b4325848e0c9259fcb851065037638d80dc8cdb18cc3364a958b5e2a5259ec135068e08da3b2c153026903f6204876481ef03f407b4b3b888e2aea59cc4eb023d03f607e80e4966f005c7fd4b31a6b2205c22b4b2b90b2162c0a84b2984e603a2540c1ef171929fe53f8a80963f10044264a81a4b249341d88a8103652c6637f869c94a31ddc9678a50962317ac587c25d0c452bee24c8452827318a409c41638c6a058a44dc49b09e6226a3e2d2cf0f891096203842495eb13dc90c4af198061c3a577c51d07cd2b3e926879d0f892b0624e85e28233046439d4ab78e021b22461c49d11852a3e0c7818d22951e4627a879081af096c06b4a8d8ace1c32461c29d11852a1695984529503072c5784119893a046238ac34b0e2904663ba92a3023129fe309860e918713cc58e88c308ad29d602b805321bd22ee0aa81228cf313d445d867894df015462d4a6b89ea47d20cacb1f03291ab635681948f8b073c3e24a658ace1c4a52ecb6d03fd046608c88ac949b014c0aa8a4d0e692486029815512421cd22acc897093a1562528c8ad112e02640054a4da5ba03ea525d28f1483222c58e4a3f8b1a1614220851d07c528f602a8051205128de39580a4945b0554511c701127928760aa880894370cfc38a45778aee086c3734a17881a0d32390c66b0cc60b4c39047a9831e1ea2509c229014d27d620687268a2f145c1f349a9831e06348cd482d845220b24d1c229174520b65e1882c92431e2409148c3a546223245cc49d09dd046608c8456916f083c41b476b880e1daa33cc0570cf11db616686bc8aff0cf40ba40cb847a032c3b6857e913f102444087fc83b718540ed43d789360dec39c859f25aa4a8c3a783d708ad22762d18a9a9137101c963489996621882448c37b150a1d3243cd2d50e9921ce029904490cb1d5c03b485b809a427a427c1cf18be2e8a41fc259160520a612a8222904f14441f442ed86f6104411482ec902b18540e98b8b0ba11fde58f81968fe70dec5a847e1839e1e8c3d787c5832a15cc5d1459d89364b54951859d0e9d1efe1bd84888f6b104404e45dd880217741f347a980a61ce2082c0f701f60adc08247998ffe207c2ec478d89361e343a64795882221ea356c6ad0bf91e3695a84568eff1f4c2fc476f890a0f2c1c5476785e608120f2c4f500ae07923b2c49b09ea4b1a0edc60f03b62e8a3b0c1cf03aa3fd23a7c49b0731177624d85dc813b126c04e8c2e8e9b126c1cb4745843a31e23a0c5810b1612e2392c08b169a165c25c4717839e07347d7470984b2097c04246f38b460bac13886f18682081a377c3e907ca157429e851c8ddb0b4c35e46e985a22dca373c18703160202090c13702410c3e18783068d1f0c6418b868f06ce0c6418b80d701011b663a887a28dab0f942af851c8d8f0ab40e446c5862e0c3c10246c38dc21b32357c1990c021ab63e987a08d5709fc04546a98682009a350c7ff072d1a3e044844501011a3625190bc8d170fa463287948d130d1c0bc46878312061c07146838a7e1bd2340c6ff0d9519e627a83dc8cdb0ab4136465b85ae1af232ac251046d194e93a87908ca30a7458e464d831a20ec3d281cd107215cc3c1462b87d23194999461d893213ba30cc53b0a860f9a30bc253046d18460e785e28c1b015c00545e3853a06d455c88948bbf11dc23045dd89d64b1a2ecc3990b3b) (ReplayFast.packedGroup 6 0xcb406d89870566016401c808d031a063c8d382a10c6a1f6c3e6822b047208fc11e89ed11c2112c50f8b02837f036c02c8039046608d413681b9831a063c31a8639043a05ee8d38adb2351036e13f80db007222c40b9c6c516ad055e175820681b7016401c80db059e22c410382eb14e1036e4ca897b065a02340c6818f129e08ec15a822b0f961bac3ec81d90542006413f828b0cde170c0c6818f0d6e469435389f080b30a1c02c40bf837224b202cc99500720234458817304d20bac05f805911ea036c3e5815712f62d5c0fe82d50345055e458818f0456055c11c808a81b7016447a899504d202fc17989870566063c3ec82a10cde05ec16c80db13e224b433981b987a627da0bdc99504d2261c159932705d605cc458818d011608540bd4059932a09a405f82eb130e0acc0b98039011a22c40c7818100b22d5c045897b04720854115896703460304181825d0bce1c7c4f64059932a09a405f8987056600e4046818d00b21f6c3eb87cd2692055c4bd81fd02f709144b3415786da063c115823b047e08f44a789ed11c207b42258b02817f0bcc1758331065e27dc496856f0e25016617582f1031e036c14f892d01e205d42b489e0807302fc01c8059050605ca02cc0bf050e0162063c63504e1016601c826900b222c4175808b017e031c0fe827d266900e605f80c700b222c41a0819b011609f41648039134203d60fe81a2807301640638341116202fc0cd808b059a27c438e80f5125a09f416588f5130e00e417d832902f6055c3ef82dc83370b945d3417385ca09a20abc92d02fa031c1a080bf00720164458808b056209f416682c9130e27c40b389f302ae0bcc0fe81a50b621bda0abc92d159a26846118111121204fe2a6815081eb0d044588a3b262502fe0c6818f017e42bc07a8173158a0ab40fb89e1211642f424e90b481eb063405f908b017e0634566909f125a399c0c790af1cc603d401c80c700b222c40ab813f01160ac4152899501da23d416c82d105aa27c44c3894f03360bec18189a103fa259a0cdc18d031e1cf427e83550af24d243ec81d904ee1a9c1504167831a29b209fc0bf031a2b3484f892d05ca268408881bf121102fe07a8059116202fc0cd82a501161b1402c80f5116202fc0cd82a501160b9406381b9129e0ab401c8987057604fc17289a105f20634566892d02fa0ca412184fd0fbe059c16f89090d7e0c843878bff13ed090e76081551d29066e07a8039018e0164458818d132a05cc496832f03360b940fe808b12ce0ac406d87db0fae15e49a48243130e0916181827484870ac4197818d031e0b4416982cf11ea27c44a780ed0e3a075c0ec82c10042171c470874313d9066e0b9892d159a03d402c819a843b18d431c870e83372684458818d04e209a431a86390e1e27dc13f808b06320c6c4848bff0222456a0b9c0f500b222c43a3826904fe0a1404540bf81ea016445880bf125a05cc0cd808b043a0bc43cb421d932a06340c7827104d218d431c82d3234e0f4c4f8867313ed066e1728173040a0b944d08365132a06340c78ef11dda03d401c80c71162009c238898682e703d402c88b1031a063c56281f713c2467c0cd808b05ca04fe0b9813e833706340c782a7221e12748d3413f82664c4a05fc18d031e054c56680be81eb031c0c6818f068e08c45668b7f125902fe5be8a8e8073031c02c818d031e00e4470824b13da03d405f8347046224b4857809512ee273205fc03911c2091c4a780c70486259c0fe80f5027e0164458818d031e0dc4045821d04d206e485780bf208d04fe167835e81eb031c01c88e1048e253c02c80f506ba04fa07ac03911c2090c4b38247129e066c10c80c703fa268412589ed00b222c40c7808b0d6a307c1a3834904d624b4582897713ee18e42c689cd0df602545ff90ce8073016418489ed048a09244b3894f01ea086c01c80d081eb031c0fe88b101ea06e4118837104d103d606381fd00b200e40f880f506bf0b24134425f868e4c4a0b8c0ed221d031e4bd80c7047e08f44f6830911c1031e4bd835f00b222c40c6818f04be23843d9892d012608ac3e586eb0fb2031c17282eb01160ac406d899505920b2c4a788f50056075a06dc2b1031e0a7c15080f301da19bc4f088f505b227c433989f70ace286a063c97b031e0d7c12f88e10f6624b4049822b0f921f7c060818300b20a6445889a102ce242406d82c513e61c6c18085e70562031c04540db863a07fa063c97b06be1ecc496818f04be2384049822b0f921f7c4d0816712121f3406081830532031c4ca89a1058a27cc38d830102e2179c4c382b701b623d2063c9a112f6097c47087b3125a024c5668299031e0d1415489f72142433c08880c717fd1ece3a382068f2f0d74989474785e220921afc335064e0ccc4fb89a1125a0bc44be430980b20c2212fc059053225ec12f89ed0613112c311425f8c0a181c4fb89cd18062cba0b5c2f10265059e08882ff05b9031e162890880b30164470825f13da059c4bd835f0c0a181c4fb89cd05322cba02cc16712f60d9c11c818f02d6253c12a825d12ce2dcc4f68b79125a024c199822b0f9e175c063805900d601bc48489b90a9605420b5c35f02d605e41dc8b7713ed05ae1b6821102ce25ec0c6818f125a024c0b590af002a3e92108c02b042223d20b5c16712f6)) (q (ReplayFast.packedGroup 6 0x16417582e511620114116808b054a05cc17982f1007205f428e81d984fe08fa0bec2a50b16163429d853d08520f940f9863b08c208fc25f82d32489011600e817d008a05cc02c82eb05ca22c425c84bf0c760ab433685bd0d3607241698371179505f60b9859308520764101404582e6016417982f105b6063411a817d080206e421e843f003a087402290bd223a45645db8155127a08e63028930843b27ac4bc860513c901160c6821d2116011488f421d831a128c8a691b7145a42c20dcc01d085105f611a818d003a06e20b9c05905d60b9401c88b1031a157c2b085630aba05f411d823d047e05cc00c801d046a0a94045822d037308744e78b21118e42c4346908a82e708e402c80390abe15842b1817d04760bac17882db11622a3c101817303f606e20b9c0590072157c2b085630aba05f411d823d047e0bcc0c6818f054e0b2c887818102e508e602c80390abe158411c423d80b200e42af856105d60b9411e81fd1162273c12c86aa847b09fc02c80390abe15842b1817d04760bac17282f105b622c4045820303f608b40dc8a8e84770a1c17582e5116208fc11c81a30592022c127825d139d08e62c281fd03b32aec4e7417d807215842af858500b205f411c836d04fa4d1c0f681d903fa2c0c4e741d982fa08e402c827d03b209b40be88b10b460cea11cc05902fa0bac17288b1011608545e58b7a83b30bac17288b104c24d1c1648a491795036e17582e5116210cc04582a505d622c406d85a304ca0cec0d481fd03be29c206dc8b105ca0bac136827d01b505f601c855d0ac207640be82358c6a0ab42de86a282fb00e42b181d90ac2016417982f1003a00640c6817d216a45448e591cd145a44520bec019031a05f485e911d0f2a46d20bec0390aba157c2b0818d02fa210410ec9c913d618244bc417d807215742b1856100b20bac17288b1031a07f4116808b05620a944208457125227ac4b28993102e05f438c83370ce649644cc82d305ae0b644c2894b11e60c0c120835301da00c41cb911083b3016417982f1007207cc2b185610abe0b6c458818d031e46a48cf81d9018207ec11a821d234d08d62ae85610c6a0a9c34e82d304d908760c6818f0bde443a060c3e5017203044e741d980b20bc454780390abe0f942b185610b0a0bac16d818d031e42bc0dc88c7040601f43a541b9831a063c8578225046e094c0dc910e82cf24f40b38924837305545db893d02cf180c49840c18406004c03e8350817f1b141714059817e00e410380c102ce06e40ec8059031a063c88786bf06b60d041a4830704e2467c3178635034e469c0c0821d093a267c4f580ed0aba12ec26e88fa83b3081c0dc818d031e02fc0ec91a88467009c3b341d9840e18e40ec834104e107661038167017e01620bdc18d1416266c47b8a0501da076205fc207046208b4458817b01160a9405f41d98ce644720bdc17b0d8a0762115c18d03d6075c505421d95aa247a0ecc207046200e4156874903b23134108c31f18f107661718207046200e41568749052a03040b381b9031a09bc3178b2d03b242fc8ad91cd23ba447c0aa849d166203ea0ecc1d903ff06340f581ff0dc242ec88d8a2d23b507fe0c6911923ae31ec51141eba2aa1b848ab41d9831a081418e831f121e24e450589a70222075e3809158837f09f4152826883730a1c134826f0b4614dc0d441678072081c060816682e724f447d80ef13d505c6563851c82cf08cc4588167037205c40a281810c6a09c4163817282e308d445886390ece309c1384145846a05140b841b991622e9c13e8b5682e324f411988b1031a063c3628b57058e0b444cf817111f5059e11a826f043a18bc2d18c2b0f2609a4119818d031e14dc157836505620b3416581a7037224f450589ab1316256450488fb02fa0ca438d830102ce19041928249234a482c47789a5184607ac1a841b984de168c6158793035206060c6818f0ab5030610380b1018105ee36282688193147429e83e48183081c1a38a7b007102fe13f826880b308dc1268204808b1c044c18b63127900e605f82070072011405f8ba700b222c45ab827d05924d1a05fc04500b200e445882e505d6032405f80c101b710cc04540c985d60b9445882a716ae26fc04540c180b20bac15780bf85e603244bd80c1066a0ccc05f40c180b20b244a780c912f608ec16588f503020b344f8871d056209844c382f3007202340c7822b02ce03044f985e7058a0c1448440c980b20b2413080f5008b016401c88b1031a063c06d804505d60bcc06481fb047a0a9c8d340c980b20114130898705d60b9401c808d116205ec153808b040608e4458818d031e292412b8259129e23844f682bb042210dc0eb80c90bae1ee20bdc04505e60bac06d818d031e08f48d3404581b601640c6818f008a0d041a282ab053205ea022c0db037209bc022805911620b1c0138204808b268401c818d031e036c7788eed00b20234458897b053207fc193823d234e0a9c0df894f047608ac3e780c10bae07644c383170116095c12c88e113da084402241d985f60bf20dfc0db03fe06e4458837104dd036e00c803880b300e400c81bf053201640c6818f01b618d410391a705d608f206dc05901b606fc14c826b05d608f40ec423f8c7609b211ec66f031e06348d4870f15b507664ca81bf12f6) (q (ReplayFast.packedGroup 6 0x22c42dc85bd0b7e1c3c1ed8377037208b404582d1050218840d3816703fe05ea0dcc0c101b605140c68007034a18ec2758465091e05cc02c85bf03720ddc05f830705d616f43878157139e2c8446341b9831a427c85f90b3146a42c205fc0590032063406d81450182070c8a7909f22b602fc00381a50c7613ac232870700b20ab40ab81d7081a24f44c189d9012615940dc843f11dd070e0c680070182036c0a281a50c7613ac232870700b20ab40ab81c709f2444c8598155038624f20e3c18d000e030406d8145034a18ec275846500b20a5424791c3223e42fc0aa80fb25ba1fec3fe801d236d070e27c8701238102fe02c82a9054a22c4116808b05ca063400380c101b6051405f81a58302456c8a884f3229d06069a784f909ee46e20abc0db00b205cc0ab82312625055e06d817302ae4c4a0b9c01900b1051602c8019000e13ac1f48059031e060459785bf0b7a16e42d2814518ca036c06084290b0615b40d28172837f210424d91b4834b01640e3818082e709b45b681728303016400c8059000e13ac1f48c650372001c275814500b2063c1f383e901b6030445885810b0615b42b5841f0836069417281bf011608b453881c9002a098442c8180837f08d4152817305a60b640c0c0e307f205420b9c4eb03ee06340d3818102e6454487f81d7093627aa0b9c18d02e5069602c818f1162081c10281c304d209fc0134181a29a13dc8d64145800e13ac1f4856501b601640c78181034a099c00c817705ca18d4388862f11620f9c0a280c1031a12ec2c584db0df2069c115817389ee44548e581732169069e0c691dd22b6447c85f817382aa05ca0d2c059000e13ac1f4856518ca193c0dc418f85d64d0a0c0c8b1000e13ac1f3814507d2159402c8181034a0b4c163818f165e491425d41a580b206040d288b1000e13ac1f3814507d21594045822d003a081c130818f09710606458800709d60f9c0a2826d055a06020d2c2e50d8a09ba0c7c4db1162001c27583e7028a0fa402c827105d62cbc9228181803a12f20bec1c906e2080a0b9c91b126a19cc49e41458c76051202cc0db0182001c27588b1031a063c54791a909f213dc8ce8059233d051604f858f0d15036e00384eb11622b3406d814502e60d0c3308027171d051613f80db85e2001c2758133159a0304458818d031e0b8c13483430cc20814126831d01160a948d4919f09e646741f4856d161903064588a3b0182051406d827d268e05f416a836504362c8a06dc0db037d05f600384eb01ea03040a2827d000e13ac0c780dd07ce18641ab80e882e7001c2758acd05e222c41348661040a0d1c01341459162030410a821901160bac0ab8341050e09a207ac63b14b5037606e91ff22c213e48f540dd81ba13dc279915e81bb29ac8b540c191622fc204fc63b08c5016631d8b6a808b18643454039887a2c12003c05905e200e400382f302e6011404f88b1179e2c24419409f8a7a0f8428f4045800e05cc02c82f305d60b94178803911620324022808b04fa08fc16480f500b20bac17288b1008a022c01c82f105e605cc064800704fa08fc1658203043631b4071404581ba016417582f102e603040bb80070866085401c809f069e0bcc172818f008903764df80068183001c10a822f0405027e01c805905e20bcc0b980c9000e0bac17288b10182022c10a809f03f6080a04fc00700b20bac17288b100720bc41798173019203040458215013d030613e82a7047d027e101803900b2056417582f102e605dc179800705ca063c0fe80db046e0116127825304a2059c06081a7008a027c4b188cd012a433c86586e11416180c4fe409fa19205548944045831e42848b2809f008a258a060c2890b620692022c0950c062392003c17300b20bac1788039031a063c0228a8f018242bc0bb800702b2027c8878155124a059c30486171231027e49e89d917fa027c32a8982800f01140c6818f221e016416d82f105e605cc02280c108020bac0bb818d031e42bc8d48a8f000e05545db81230f1622a436780dd087a08e206ec05905b60bc41798173008a03041758177031a063c8578a8f02aa46a400381230f1622a42008bb70d9e1e1496180a3044a080c3028abb11a103060c7818d00b20bcc02291a905b603041128145080203748d3818114661b3c453886a81bb05142008059008a0bcc1788039031a063c06e81f3233e10744d4887b221d037602c82e5116203045ab82a7028a00e40ac817301ba08fc280841905a60d8c255869c828b00e402c80c105ca22c45ab82f102e60bcc0648145054e07620a2c18d031e0114060803900b2056417288b116ae05f417991a905b6469c0c0893d028a1b3c11f88a1052a0b2c43e910f11f603bc58e40dd831a063c02280c1007201640ac81fd02fa0bcc8d482f1151e05cc584851f233a1fc42a0853f0a7a123c51a919b096606040a289c31226282c4ef896f131617dc039864501b9032606481f28183063c0c6805905e601148d482f1151e05cc01c80c1161207cc8ce87f1091e28d400d919a818306340c78045007201640ac910f02fa0bcc8d4817305b622c4060841d080210644d4887b233e18ec2808363043a1fe497f86cf030212ac2ef421d8c760e6424785de82fb01643b48038808b016401c876902fa0064022417d80b2056401c4045803a) (ReplayFast.packedGroup 6 0x19747b6468b810609ac12384f51eb9197627c826a8c83126c2bc45578b121644577454d893a15e2264c15518de0ad214cc401050503be01e8589030a061c2c8812d0a39020e0c5818701de38cc04183eb11ba206c74784670ab64bac75286791d41050e2ad84c8821f00f4087851e81df050c72d801b1d3a2374747804f11263a4c00880ef00320dac74c41c18f4a0ac20d0c4671035050e4498143009a3a4c008868704e606643d1881b08fe05cc75241439d26083c756410f830a061c09640ef86f6006c74e40c780560dcc1b08a268057004c00d802a811f0144408402b818e00641b783690b360dcc1b082990d1618c4346802b1d321a740fc8adf0766074c581814318ed00ae3458631143e031c14c802b07661a2c318837b030a00642cb858906de061c1b981f90a9a023c32080ef1dfe003c0d084b903823b642ab82c100ba043c08a8bb48aaf062c0c2924d103a06cc20081308343068424d8ae518e906860c58189034103be318868d0316062443a85b3264a03bc23f8c7509360686518802d155103be31885970b121644077408f8c621a342cb85890316061c2cd8591005e00c413392f910ea0bd42d9932507fe023c077c4b908b21a442ab408f83160624508849b16b631d2015c68b0c621a34063801906de0da42c883730d3a07e432e80ef05e61d9c015869504ce023c37e86d70d264bcc0d087928d2b06140c48aa08057062c0c48a47160200ac639465d8c62165c2c483690b2212e430e86970d2a0bcc2be92ad0dae197437e469d8d1618c450f468d8b2e166c50f83ce8d1700641b78361055e197e31c82f304e1187617983068a233a3c2518ee485330a64063411986fe046214cce9d00323c3c46e82f3053200f4112805d0cbe144479d837f0c3a1ebc0d9889703a607347a48f3f14023bd230ec30d0c39197e01e86538b1216442ad851a818f061400c81871c1e197c0e08e0705e60a6401e80c709d6144470b801b1c260064707822524921ebc20386528cbf17bc70d82f31c06006c709849b0032383c2758207044a2d3c063ce03052a0a740638e268cab073c0c946418316061c0c48a15005a299a30ec8931de9185e23388748c1b0fac17a45ef85e600f22f3ce4100223bd22efc18b030e00340078e5325f23c1a2ebc37b0366493416042678bae099c78f454d9e1e153470745d7839a074c77f457986fe15e22cfd259053d15e6281845689df0dec277455b830e062423f80e48aaf11f454d41c58b7207122a6c3b31e3d151e23f88748a7f02943b981b28a770b6c36145378782415a295c00d0511140e005881e89df002c35040ef830a06240778ae1150603cc58040ef89de348c0778bd489df03c40768bf88053126c2518f68804b16242cd8423030a13bc4018d2f01da301a011c18b031200945178023153900960c581890052009450744ff912a13f644582aa89df10442678f3689c73c4c78c84f51d89045e0c581850ef6045a267c407081a39ba264c589030a061c2c8812f025a0bdc28c449386fe0df47a8448986f60df479b419f86d20dcc0cf4007800e13220b9c00702e511c60038af68897001c30e43d7800e29421cac00714950466003811886d7001c249435f800e14aa1aac00711710d4e0038b4686a3001c442434f800e29321a4c00713e90d160038b448687001c1eb433b800e122219ac0070fe50cce00387be8663001c448432f800e2d0a194c0070aad079600381e4864b001c3064323800e316218fc0070e710c660038a6e8077001c01d430f800e1cfa184c0070e4d0c16003836a85fb001c27742f9800e0e52170c00705c10b9e0038afc83a3001c0e842cd800e1e3a160c0070e590aee0038728856b001c39842b3800e1cd2158c00710750aae003928e854f001c3dd42a5800e4952150c0070b3d0a7e00392e28513001c39d400b800e002a141c007150d0a060038ae284fb001c19141e1800e078213cc00724e109de003929e84eb0a74251827884d7001c490426783aa074c7774249800e20da123c00716a1091627582db007902e605c801b0841090e242848b06c5040e00381028213042407342418c6a09b211ec62f156108ee2d585ea837b12342d781bc84730ab4187866c846715840fb42318b7a1b1a0e4c1c9055a007425f422f8dee1bf42818545013d08ae3f38854843b13742718460843318d4922823503ff136c37640c58b5a03120ecc2e70f25071e0e1916d15ea483a0e1c1b9244613e48b741b989ea13cc8bb41a78f621fa427f418d8c5e0a24267417d84c21d8c04f417b83a60ecc066417386fe1cea0b3c2c70ece1aa414c4157854e09fc136414581c6039c2a38150818316ac1e285e8817f14ec2b0836280b3014c45d40079162016431c82f30182001c14c8ac916ad001e0608059000e13ac17986390dba22c405f814504d60d141028c37040d051602c8299017e016400384eb05e618e436e88b1069208ca06dc2f3160d02fe05f805906ba0db451340bf8182016431c82f3116202fc118822d01160a9413840c180b218e400384eb05e6084436d40bf8532016600388b1031a030406d8059028a069405f823f060e0bac0ab817d017e063400380c101b605140d2830705d60b9411f8059116208b4355415782e602fc0c680070182036c0a281a5060e0bac17284eb013e08fc32f815700b2)))) (q (q (ReplayFast.packedGroup 6 0xf40fb82db00461a2c34680130316061400c84e306de0abc04180290312045408980ef17ae2a2c514802d053a389a020c55b004a061c0c592eb0082394c0438f491dca00ac7c485970b1212fc01185910a3a3da42ab83e909ee016a020c05d0082021c0a1404180c2021c0c3818b25d60174720804f0081017604180610046128c02e8283080200ac2c483e90ab6032202ec18703164bac01580250b2e162404384bf00ba013c08781f71c8901860c3818b25d616241b0802500561c442cb8087097e020c1b78ee91d921444078806100320abc2bc40f1810e3b241bd804180460c7a015c025010e008c0c5818701e24bac020802b1d9214440828299104d041607880250056021c764851106f6061c0c592eb0082008c76a800b0f3100ae0158187031603c49758041004a165c2c48087097e045c0928105023a050e1bf855b1e75047601285970b12021c25f80f1030e062c9758041022e0494082808300460cec40f855b1e7612740d08452820b020c0aa86bf00460dec251811d05820a0c277834f26b2100414d83e909d609ac17f8185031628a40c48a8b005a134c04181050ef2115416f41258106045c0aa8187031603c49758041004a165c2c48087097e008c0c28f491ca60dec08e855b005228a4036806b18022ef4449819e822f020c0c3818b01e24bac0208025010e008c7378e8706f6128c00582830802209c3cc8e76820313ac0fb40f18ca617ba077c023010600a427740c787820e341f083aa81730eac93783e4810f224c00b80250b2e16241b7837306c2156c25d801d055e07c405c80c7010e020a05cc5890b2e12ec00b836f06e60d8415781f10172031e06385ab0b6e0f0434985eb0c5e14dc32c826c818f099c70f8e0b039e383a05cc083030a06240d74087810e03cc07892fa810f020c0c28189155203b45d940258ab60092020c02b00c100960128041010e031c31a8a1f0b2e0dbc2de82ad186a01ec2d981010d7a1a6c0ac8204810f17bc0124041804a16242c8851b0bdd009602092f30ab603bc2c485910a3a020c01185bd0b7616d40438ed51d92126c01282830802101c09240259daa3b2416d85890b22147408b802501723b3c0fe80510dce38da08bc37f01060fa4200809d8b3e1d3a043c5890b2214740c58187010e015c027809d022e4bac0878e40822f0b6c01280b91c8607f4373410f8106126c0c5818725d60fa472b840109ee4b1a04ec36f0316061c1b4837306c23d449758ac2810f008c041808706f60b04159800b24b24a6c406809d1e323d847b682ed1cee03ec7a883e9080211c40098e1a81f7101c216409d81061d3c24d84010e660fa44518f5c810f008c3488f3a8083156c02081870312155c1c380e48083156c24985890b22147c01e85ab0b2e0dbc2d786bd0b4218d41b4837306c2010400d8725056e1a7a020c5890b22147c01e82db00460094144800b115220340208ecf1dd23b54043804b89e60f72020c5af00461a2c7458e7f1d061a3436140258926008c012868b00ae39ca012cecf00aa397a011c0230096061c0c5804125d616242cd88dd004a00f400c82f30dce02740fe801d0846045c2ad8015034a003c12540258082061c0c592eb0ca5008e02086e701f60234025818703164bac42280830b2e16242cd85910312156c0a1851b007a07f415b80230496005c21184b9022e1a1c07283810d2a0bcc1328a1f038e00a401240238b1216440c3818b00824bac0a1855b0a3600f415b804b06de0dcc01081f1021e008a15bc2610d0d092e2c48591030e062c02092eb0a3600f416d8083030a385c70d8e0702aa13d45e38a2b012e2022087c10f008216242c8818703164bac0a1855b0a3600f407d808d108a020c14e881b0d0e0e1c00f82650b4e16ec2ef8e26821f012c777800f1c1d03ee020818703164bac2c48591013a1b9c01580b903fa043a05cc589031606142cd80b8813b012c020818703164bac42283eb0002020c7328e73001e156c6ff8e77002e39bc267874f24ce2ba2025c18703164be4020c0410106165c2c48185030e224c0258011001a382c2ad80171dfa179c25c801301f6126c3438e650496055415b88191d7d012e44980830b2e16241b7818b030a0da41b98361031238ec0078dfb0ab6005c5528015079a2b0c2f384b90026119c71f804b093638bc0e5809d185e22cc24b42b78316061c5b780651471092e041818b030a061c0c480f3041a019426040fb8106165c2c48393093612e434b40419126020c2cb858906de062c0c2836906e60d840c4869d0022003c7248dfb0ab6005c34a8ac30972179c1d6849b0e9a1fd43fd87b725ba010451480fb15160adc12581cf002a38fa125c5d10ba610dc12584d50f01010634e8011001e37ec00b85e706c20dbc1b483730ab62b0c72480830d2a0eb43a687ff259e126c2cb85890972062c0208015002638fc71781cf1746024c518469d81060dbc0c3836906e60d840c48e3d001a382c2ad80171dfa179c34a83ad0e9a1fec94d80e508ce30ba34bc18b030a061c514806516811a560c581891002012a349c5b70b2e0dbc1b986b90bd6005c00e81f08af31c04521405b8106126c0c5818707c215e45c8805b14ad1a461bf831e823b020c15987890239091624d8282823b055408e824509911a3673984f91d151a2e041868b1ea2) (ReplayFast.packedGroup 6 0x2ae05585fa86a7428402b90c2810f021c1a9479583aa1cea3c7c3fd07151e261be82aa8f0b185490d4781826e2ce23bdc715061a1e8a3bcc7a50f891dde1f586788ee72c442f245578aae03a23b4c501018d16462b289528b0f09bc19c8240851f051c2c8812f0b0a15b42c383810755041e14781068e2b075400781968d8f195c0ff44c980a6132201ec057007911c61bd8470890f121c424462b86f61b1a195c057065516c600c862a852716c4149465d86fa197210cc2ad0431091e1bf82468da30dec155452b86f614aa35ec2ff0d790b6624682d882130a3408445ef8a26141a17fc5ab05fd06f614581bc862b0c54368456f8a7a17ba224c56f0e290dae1bd836a86530df419441e586fa079206bc69f0ace1a6a023c449008e035a281c37f0a0500c692c8397249a4d6407c8031036915361078838895b135c2a64373895a031a19ec441057d05de1b9817723ce126c8fe4177893a128c8f0412b8ac60cf409581768ec714f42ae80c686a30dfc1a8475fa2724504204909a8e9722d437641ef8a12031a092c3cd154a2a040f78a92823b04541fa83f7024a04741f44749880e220445147478aba12fc2c5851e82cf18740b3857c89430bc433084a104091cfe27a83188aaf155c230473d88862aea39dc615075a1fbc4a883048e730a9c30a92e883d30e441c6843b0485068604581a103d2068a39ac3b316c21bb2398c63504fd138627084d48e5f0bc4134472d8b6e0f042d585e509c214da1ccc39914651ca620d84170486166c08b83908e4f49345a9472589e60782391c347152113be15f838b0a922a6427787708e3f077496a86ec8e3b103418446d18da225d238dc5850b2612e2389c05104f11c461fa80c68dfb073c3fb46fb86fe0a9a37cc229061d02761bf809c8ddb0dec1504083882e020a375d2d506890cfe34f869b067e2992373c5ab06dd1b7623284630c9712bc23c80c68af315e432546db8b660a1c19c826c8daf16bc1b746c785421044510461b8c360fb42fc46c3864a203220cc41907c91af62d585ea816f15b405b86888d6f18ec1b746b58c6e0dba355c38f0d53168c23046a18ebe028a34ec3f504851a5e28d83e48d2b127454288ac8d270fbc166468d8516313a345c28718551a1e3bb888e8cd313ac44f46598aba147a315c01d0c550e6657683988ca74b5493a85208c8b015458b46278c72179a2f7c55f0872031a2f5c56505310ce619c81ab03520b2409c45038a06114a2f3c2f304c709bc1318270899f18cc23184610a0212ac06342d98c5e16bc33482bf01ce0b6426745e1958e031a1b4c6a716360a7a131c2c706d2081a130c26104c62a8a195c4f904f1034612d80d085270a4c3978629065619aa115c6a7157e08ac2e94489a5c20a4424445df8fda22fa2cdc38d071e10e412145978412212a2c8c1470bda006c539812e8b13101c5b083448af31f1c153457188fe2be22b4c4b32261156e58580e48aaf1ba4072454d89ba039212bc25701a1146e0a380ac85670dfc027800d0565108e2af873707160e4421d85a308461446230850101e1141e0fb8045013d12861378ac9004d0d2e31c84a102ce14e20bac34b02e913be19080e888bb13641cd845c884f157c213421184221bda274c4790722168c52d423d8ac21462011c0230479138e12e85e10c4d13561e4905689a70b6427441758ade05d2267c03f2095132e22080c6898313cc13c44bb8c2a1ab224bc6450d99124e23a80c6891310cc04582ef033d120e1cf845d88760f3a22ac3e501de0f9a217c3f902290fc61bd859f1565087623a84e7043a168c1c7426588fa09921eac04f10b50de65ac82aa86e74484896849922490dc61be829f24b20dac1ea83b086df11fc14d427f951214e4178866104fe0da61028341004d0d8e2d2846086c3158c2b481f6824f1854093829e869f4a9c4dd8467163d0bfe21c82ed878a0e32087c5ab071a0fec08742df86ca0b3c0a242b789e60c22157c05508122c5214dc29b08c106360d992bd0731008e011818c8537008c5b2429980462d72121c0230485099e01186b4808b008c022426580462dc20b3c02302cd02fe01180be8497008c5b4421f804615c2106c023090507ee0118c3883e3008c0fd41af804628ea0d0c023043d067e0118c1e8317008c5ab4189804610ba0c3c023167d06160118a708287008c5e5413980462922092c02317b904760118bda8237008c5f841178046132a08ac023179d009e0118026821f008c283410580461172078c02307e103be011837881ab008c1b840c780460d8a045c0230115021e02a800a80c3008c0418061096d020e1fa83e480c32da41f4405d89e6046a02dc86905f9010606a874b0e4500f627a8278805716bc09c40298b7a4bca012c5ab0b6e031a011c8dd0046020c2cb85890b22009404384bf0056010428f81f700523d247648f37038e3cec02b854c8053020c2c485910056010428f80250b2e021c25f803d03ee0b6c014805b1dd23b947678ed509e605fa02dc5890b2200ac020851f004a165c04384bf007a07dc0418029030a062402d8b25182603b415b8d3880b7010404384890b121644015851f004a165c25f8361007a07dc16d80230d16020c014836f030a061c0c4868d00320abc02d820d16dd016e0208087091216242c8802b0a3e00942cb84bf06c2)) (q (ReplayFast.packedGroup 6 0x20c58784ef0a4a0f941f4801d0ec6092c39688a503e9149625680490e5213be2568049023a16ac00e801703e912e60aa80bd119112b602484bd0e82189c31a87310dde159425c851d07ce0fe413182e502a212b2272c6351511132e834921d039646b450c879f249a06cc1128203166a20a222ed23f0e024902218c93f122a044c4fc41398c7604e413142cf8c2a1a1a0a1c603126504e616782e505d604e40a14187831e022a087ca0d0be22712024c10f086201240c3809e80930124087845d003207d423cc5ab0d6d11760098049821e11fc02440d186fa189c809900d0dc240446198545201501260878049095e12a400b80d1078211741de83a1018e11e425fc54b0a4911e602480d10782043c25784a9077a031c1d0801708ba0e442d184630747150429243598b5e18b43908549148903460688048845748dc91886e12465034643a801720ae018e00e81f480930e8c1ac810f0396189c1be837b242e10c40688aa524220d7425f921505260eb4024847904560b1403144bf8b5e29141c7847b88de293a1aec37d06f6484c31392190dbe1b8490a85af0c5a1c82068c43106fa0dec1ac906721a2484c3139219021e3ff406880bd06ba23b4370826524290d76087862704ca0d7437a85a314d111e61be837b242a485c1e684e509dd10c623f810e8747043c23f837d06f60d6408784b320ce484c3139219095618cc2188aa50746485432d86e10fea16cc23191ab0d06083c50389dd12da190c12a8223062e2622218c37d06f60d6408784b320ce434431986271ffa034405e835d074716bc3fa435d86fa0dec9099219242a1b84476868308c50d66087862706fa0dec1d184b3096212ac90c921321a210c490a86e108f611fc1ae858d0dea0d621aec0c706ba11e42d583ce86b327743e283c508ba011c1ac89d711da18fc04b8723130111ee08784b30c4e12c4255847f06fa0dec909921908624854370863303960014552865b08f616842d98463235613ac34189dd140e190c0cb87a125fe1b2437f869b052a1fdc40d447b86ba20641c744318b5e11f4522835d09960e3a1d1c10f08620e8c23d84be89df151490844bf86f60df490b92130c4e486408784ef09b20f3425f92110b02157413d84e50ba513be0878a95021e2954149447b895212bc1e18479018e11fc3e243a3821e0df41bd8ffd074611ea218c10f004210c4277866308f511e623c878e88f712a4257847f08f61f14063466388620e8c277c021021e189c1be837b2432484c90b921109de13641e7858d07f6291461985d3a42a1bd42e944ef89de043a149c37b06fa484490b92130c4e48646198293242913be1bd837d2422485c9098627243211fc15f84ef186648542e9c6e10a8b1a9c5034431821e16ac1ae8a5508620f14063855d08fe027a1aec479108d05e601688f0821f072c313837d06fe0dec247922f241e043c9168701003a44f433f91ea821f0dfc1be837b241e05e41e08627096a043c1be837b06fe483c1e080170b5648a491782bf071a48ac29b801b0a861efc37085270dea23b20bcc37d06fe0dec90783a302f108361bf837d245a48a4313820d245d05e61bf837d02f248b491392290c4e48bc15f922b18660a4e37086a7140e1bd42a2835c841b2a3430a8701140505e61be837b06fe483c0bc87f306fa0dfc0bc92270396402415f85af06fa0dfc1bd920f096a189c1d683bd041a0dcc1c8825b8c521524331866b0d4a09cc2e988570f4a1c5414991b8849f1854473417986fa0dec1bf920f096a48a4313922f24561b840bc801d074e005c00d81f921be0d9c127825b0dee2604476809713ad0d762a4838a82f30df41bf9229245e48ac370913d06f6483c1ae836505920b5437b899d11f203b449d801b02f1171e2e389fb136617244aa45c78b8e251c2e289508b8f172c2e389b08c7f20ec04a88e90c7e23b241dc9370c7e24ea41bc3bd071d0dce25a8372904f48fc30a923a8ee716dc1e085ab0ee5207609080e8903700548ef4819878e031a388c3c1057d1a1e002820f039e1ab2037c3f70e2101ae037806b00da2582037c90500de23fa293c37d06fe41d480480bd21bd03e607c86870cf9069e29381a6902313d401ec03d101321fc01d480390fe4a92400c2fd10da0fc23e6c2f304e209bc56582950f99151e1d685468fff16cc35a47f58c660dba3f9c3c3057d1496074852501c901fe03f82048ed314143b447e98ec60fa233fc29d15a22ae433f45d183a61742292c2d10a49134e24681bd0516004c073c4d301cd1f7e1e285ab07191f6e3a6886d185d144625086270a3910862d187d9084215fc28884628fb3168c5af457f8c32137c063436186c215fa116c22d05ca022a093c701024d1f5e282850109261fc23eac715027b04f442947cf82b208d23e6c6ff09f9145e1be805505110c86190813f858a145c09f41d9845e0c6c0ec42d985160b623e5c4990f931bb495187328de712643cc4669891e19a2250c5a30de612823e2c3fb0715137626e876280fb01f455647c385a2009a167c2c9059e08fa3dfc44501a51ef626c84b88f77014c18647b985d6055c045405985b613ac02c467b9fca42d430a904d01a6003405e88e7063d13f635384fd0cf50f4e203839c847b0f4c09681350a8208f23d9c61909be107c06347b189ee00ea3cbc6430cf9) (q (ReplayFast.packedGroup 6 0xf841c380790ada107c1fc81f721a601d48b7812f15ae04dc1bf837b03ee41a490e9223058a02348d682870b660dec1bf90690012001499a93470412072c03b84890eaa1c9c8f0408d83ee00241bf837b000a083c03b87570eb21e844308199178a1804139921b0dc2487c15f848d02ca0f34073407587f201e42c0810d00ea0d5c5ce815080eb0e1c1bf837b00f2107c10683e103ee434c90e83f90ada160421c840107d602349118075016644cc24681550dea08ec90f40b3821a0dfc1bd8aa52436156c00a803f2266478443a846c80eb0dfc1bd90d320d23ffc0698075017a2312046c3e100f215ac2b68431083e0e1c1bf837b011a434c3ec86b4811b1afc1fc80790ada15ac2c1854f0b020e1c1f0820d0166044c47e890702aa056c046411386fa0dfc1bd8113125e24ac29684fb10621fb425284c7098a248c1c08926822705540ad8113011a278a059c0b3027624ac08989e2827702cc337837f06f619c433b813b113a1ad4899815504b624da03ac37b06fe41a47ff80d300ea02f408988e282771afc1bf837b09021234834813b052644ca059c66f120e0b3c33b890316262a5c45785d5057d02361bf837b094e177c3854079870e10e403c80b3085101e61c3820d08720f841fc806f07060dfc1bd843524360ee4834921d09860fac1be84bf1ffe12ec8d68bf708520234606861513de279c501893313f6155419b8671094a1e6c41587e513fe01e446081690e16044c35f82c5121512ee002820f03aa12ea25fc387041a0f841fc806f07060dfc1bd843524360f2c00a91e1226611b42d9859a88db0dec1bf9069243a00148d684cb041e12e40ca891701e6253221ac43500dd01d6004837f06f6001405e80a30eba1d4c03a841d8412083c08d91ac877301bc21a8387041a10e41f083f900de0e0c1bd837f20d248741f580052436187c25f83b9235a083c25d43b9870e08341f0806f07060dfc1bd921b08da0ee41e5859a877310e430f8387041a0f84037838306fe0dec90d83b922661bfc90e84011ffe10748f0861513ce24cc30580f310e24b3c53c441d870e0dfc1bd820d08720f841fc806f0706486c23683b92266006420e848922dd12fe1bf837b039612e48d68bf70b8e0f2c7ff81d30b62478225cc37f06f612e2236c20d07c20e1c1fc806f07060dec1bf9069243a0fac2d991ad08da12e60e781d523c212d600a8ffe88db083c00284ba886b16ac1e4859a877302cc1dc441d86fe0dec7ff906901a612e486943fd91ce23542e288e8874b13843b94387883a106c1f08439041a0fe408b806f003a0e0c1c38875002e415c200800906fe30341d290eb20fa47dc80a91c5045202f40e6853e874b0dfc06981f5074a405c87691f920fe02f40e988ca874b00241bf867b0c2a1d844a8438788361a721c1c47508bd0b3e48389150ce22432149c37d06fe0554497892b124e154426284fb08da1fac418425b952e2472125c4ef13fd08ee370893a81db23e4076899c841b0fd41fb802d01e206241f440f9805a062407c83f701e20fa207cc02d01f20dec1be838103120dfc04f920e81f300b41c0838309b222941d0839b01f212bc25f80c681f300b41c08383114a13641d680490c4e0df41bf80f9096a0dcc03785492012489c917922902f2255c12d86e1245505e60e98139803a47aa07cc02d073606241f480f9005a0fac1be837f244e083400e8aaf059d03e61be837f07f2489c30f820c805b01241be837f0272135c2a180c7005a0e941fc80f90c9600741b9922723d648b489e829d0c3e171c5898997131e17244a240f986fa0dfc1bd920f152a12c4149402d8272150c26b80c70ace0e1c2f5824b07d60124313848f07fa192c00e80170b6e017c1b9823b0c262c84352806106fa0dfc917922923d64024916913d053a03e433e802d02f2221c360877e87fb04e41be837f06f60e941fc83a788fe483a1d2c1390a860e1c2f5824b07d20ffa09cd057027221d41f583a5003a0e9c630846f059e118c2d18298859f0df41bf91b92452489c8f582cf20e90e9e1d2801d027221d4313837d06fe123c1fe838f06e6168c2d78017074e118c8dc922723d648b4915913d0ec2178a1d3c55d0a3212a43b143a582720df41bf837b241e0e3c2d185af08c60a4c2558762827304e41fc83f7074a0fa428984dd0ab50e9682b83f707f204e443a83eb0fd201241bf837b09b60e9490e843523590e9626d80490c4e0dfc00e8373002e2a3430f85c7247a40548e2923b23ee1c040e6895a827321d41bf837b027214941d283a723590e962b2806f09b615141fc83eb00920e941d3843586fe0dec00290692436083c2e38613107e1ab44af85cb12d50e9626d80490c4e0dfc1bd843507e60e942da873d244641a49108a8d041e1c044b8454586fe0dec1d3921c8a4b0afc1be813906f60dfc90783a52452189c917887523721594024922b0dc2149406386f509b610d44ab89b5140e172c913452587d60df41bf80050a960ff483a820f16521aba09cc5650a4a04e42c745258aca031c25484ab0a4a1af41c785af052514962b283e108c604e62d1859a809304e402444ef941a180c4eb402d91c600b44d7417982f226da256c5a10b4a0dba1f1c5f112d1047625484af00de047425784a900de105c1cd864b07150476041876907c5012602484ad023a) (ReplayFast.packedGroup 6 0xf8c4b04075804a0dec1bf837d00ea483a084c02506fa0dfc1bd920f044a0024082c3e7062a081a017c47f01820e2c1e1802e804b002400b80bf004a00bc06040bf801202fc20b841b048603e61cf838a805f00bc23f84af07160e441de839b0742168c36e83a3018d0096046802500be0df41bf8073244e4024069c17912a1030623f86a9072101ce1be837f244e18549144025803a0092035c06b11ae231403988ce812702344738093126500961be837f003600940608009002e298406940258092002400b811507ce00940fa40d398ba07d2060d1eb0452437a059c00918b90236004808d0166138c17a80c1002e034a060c0090166138c17a808d06fa0dec06091df0452434400980d3871a16ac0fa40c180120304059c00901660e342d5862104b2084a059c0b307821fba059c00901f2034c00480f9088e02343f78b3b0c4613345bd8709020a02cc1f3410586fe0dec8f0921d20d23ffc8d6820f039a2502046c009011a041407c838500321152082c38d0b5630341f2408d803a002404680d307150236004808d01f30e442d587ee811b0df41bd801d0119034e1be837b0119030612e897707c902fe00483e48173137c26c87f0814b11541c640978a0213a204ac37d06f60dfc9078009148a4854266921110660e2c1c891ab07960f1c2d1921308c61184082804924321a0c00a86e123be073c4ab408d86fe0e9a03ac00907cd00be23a83bf071500b655782f480130df41bf837b00ea02e4017920f21be00748f5822906fa01d4017837f06f6483c016808d003a47ac25b840100121cac1d487ab10de06cc30781cb0c26017a004c07506fa0dfc1bd802f241e02340168537012a12dc05c84270b6e44f4200801721be002405281e70a4e0a3c8bc408d80ea0df41bf837b005e483c00b802f00ea0df41bf9227011a025c05f80c103ea03462d9857681830df403a837f005e0dec00e920e817f00bc03a837d06fe48a4804837b241e05e430a8950812f025430f408d86fa01d41bf802f2012489c05c87bf0a4e023404b825d1579023603a837d06fe0dec017808d241d025e0178075012e0df41bf837b241e00740e5802f00ea0df41bf83ad201202e42938005006a1d443d7800907d641d427882090af647aa04bc0b90f7e00bc03a852711ce0df41bf922706f6483c00e88d507fa172446581f505ae16cc43a81f907b609540d54095805a01d41be837f06f600bc90780b908720fec2218445096e005c91492270a4e093a016c07506fa0dfc1bd802f241e02e4024802d07f6110c222805f002e489c8048527011b05e4465402f817e02340178441078203e404a402f805e023405c807506fa045c02484b3005a0fec221844500be005c06090e520ee30cc04b40c18b5e11f441b4097a466403c05e83fc805f023405f802f012a045a017c049005d0256069844107020efc0f7845e805f18f4046807506fa189c259802d005e1104221805f1866171c115402f8c7a023403a84b3005a16342208443088a005c37a89b500be23b401780d0805b03e41e0802c811b01d41be837b011a09ec90a80950c4e0124089921324321b8431d809f0b1e0e0437a802d136a255c22189ff0b92484412580c107e61a14546409583ee023603a837d01720dec86880bf0a7a1cdc28485152432099490a8109011a111490986830dc2275c4768097012a2604344893a82130df403a837b04ca485405f8515243214f4024818908b2484c341802d0dc2110c22289b513fe255c08485c91ffa2a94908411788fe1aaa089c0b900ea10e42c8802c817301d41be837f06f602e4088c01b241d034e29e854308bd02e600d881306fa02fc05c807506f6004c7fe844101a618ec2c7833d02130dec1be86272432012490992150dea1b8408440b98c76163c05c808c817f02fc31385850c76163c03a851f2609042647689b5005f00bc4ab40d3888a02fe40980b9805a11fc0c4809e811b07dc3f88509092501e631d826280ef18544bf407580ea08341bf83f907ea01dc25b861f00f20e041d585bb002e006c1f480d30166121403780bf0ac6142c05c81091406023408b410986fe209c084811113b61c0422e8615247904463018095127d02e646d88e70c0623c2059c4750ed102364e88933012a239a03cc077041a01d405983c3011a160c2a783f506fe12dc30f83f907d201e42b085630a162754239801b0222092c089866f0b7602e4314812921da43cc37090ee825304a409d812f11b504ee38c837f06f6060c09d89d1138e10dc29884c525e1044e1bf8113022d04ee04a81428253237c4e580951255044e094811313a104a6094812f8c06239a094c095022624ca08bd0f30e0243c2089c37f104e180c4e586770ce2264458989d282230dfc4ed8a03127e23c404a8109a1da185487540b395d60eaa046c06f022e0eac2d08afe80f3141408b8363075501de106807500ee2b641fb83f507f207dc23f8769043a156a03bc3f906fe0dec90e9069083a01dc1fc83f707ea01e4286806f048602340948149040a081c63e85b310ea042424483cb0316007a046c0e509ce14441c7407986fe0dec8b7807709d6487403a83eb00f21afc06489d50ac60234300896d1276217c1ab88a712220444366408d86fe0dec37082d9243d01e61bd837f0c4e488a03bc3e900eb08341f5837f06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x72c2f1917e8133453c8c0915f016a00c404a918122be2a9400b846722da126457d884d102e21f4882829d15ba1562018d1810212039c8bf8fd122be0254018917b03a62b048824031a2be025404c916d093202cc882829d0062033440b83ad0c2e114a04cc5b322be025429b8467003644142ac8695214a127404c85030aee00348214111882208a40c6410f800a07042a641099fa2453c007915f039a02548c080e722fe4414082c49d053a2b443fb87af0f5a4a8c445879715a5039e0de828b091a039a05ad17b039e02d407ac005029502be00281cd0295025604a881322f102568bc8109012a16f431985ff015d02fe42980f4815f025424780af22da45e48a780bf22f6042408282730cd9042605f917b021e45fc002848f021213fc8c04109852a0422087c26522f104268bc823f050e45e411f8273012a123c057916d229e02fc8bd81058faa03d600a8fd081db150428f4095a2f202548a785b30d6d02568bc848f22be02fc8bd80ed012a4604255863b015e45b40e7842b02161e9c1d6879d08fe4c141c5917d0ec628643e29042812b45e431d80f5229e008c8bf8895110616cc3e3829b012a119c42840f5a2f218ec21587ad1116225436b917e81db45e414a823f050e45e4256917901da460405f8295047e1a340ff917f060e18ec34d917d260a001416d84eb0da60a048c140ed891e02fc8bd829522be453c346917f0c22441206cc633143d034e23f8aa4817f16ac35b9178816b0a7488240af803a457c8bc80af102612b42599181220a123c8bd80bf22fe02d42f1914f03a616cc7e885a708b6229205fc4b3095e12a42d7847d06b220dc06340b5891e12cc30891808167072c62540afa2f20f0452a4095847e0ce41714073800a0f4414f9259012a214c0398fca812b126c87f4077800a005c00e801b1f96452c84f807703a6208a03bc5ab22a501ce002914f05424b543fe8013213d01b61f583ad0ed5012600282a0808f057c208840d242101160028782805b10ec2bf40278c66118c0228666804b0ecc63880de80130f742098bbe800b001423f80050c4e027c0368009063625d2004c06d008e00b41be837b000a484c0048073060e0b1c1a0802701660a141334009808e00b41be837b000a1fc49098049004a00244b9898106ba17dc2f885ab12ba25fc59d838880e7011c016837d06f600143f89213013e157431382f103fa147c059858d160901b603680050fe2011c1bd802d06fa189c90c8049242e08fc3838701131901b6002809f0fe218ec1398047005a189c02485390e8d012616c802d06fa011c1bd807323be01b431392192426012400292150dc201dc4ab809508fe001204ac047005a00241be837b10660e448d585ab039e484203bc6f50d0603d2039c04706f600b41be806d0c4e48649098005095615a425880490b7a19b411c81c9055a099400a8019045e485437486890dc203b449d406d800a002406040638d321db43514047800a0024017400580da01dc03184e3008e0012031c009005a0df41bf837b241e298400b82f500c50016016837d06fe00241bd920f14c2489c00b806d00e6149c002813880e700b41be837f00120dec9078a6100e6239a03bc37d005a0dfc03b900906f6483c0048a61005a0df41bf809506f6483c01292270c4205e41298942812b00b41be837f06f6483c02f922700e6034a03bc02d06fa0dfc1bd8017241d0016016802500120df41bf8005010a082410d884f237101b6016837d06fe0dec088406ba59e15d2016c06b005a093403b8009022a088c36283e507ce157c0fe81e90b4609ba035c095017e0dec1bf807720d20024036806b0642025405f837b06fe00b4004921d016600e41f2406b801201aa036c02d00ee002405783e4805b080c004802d099a009403b80b511a6002404a837b06fe02fc03b802d004a41a44b9806d12020c743ef921d157625fc2f8813f130102d606c843f07c900b604a80bf06f60dfc90e8095017e0dec1bf807720d2009400480b512fe00b48d6820f12ba20fc21e83e4816b002401289730be204144c04077937602d405f809506f60dfc03b921d004a10f417f878512fd02d605f809506f60dfc03b921d004a00244dd8115080200e417f91ad2436076c25c861523c206ec4a8407780120f9c04a837b06fe02fc012800902120e3490e85ab1376486c30f855f085202d403b4109817e042408784291375043e004855f07c9042604a837b06fe02fc0048019002647847ff8109083e0f92084c3ad012a0dec1bf80bf004a487440a921b0b560f242f040f19fea40540e78fe481ab18cc267850508c502ce0048113016617cc2fb89bc816700244e085f513fd0256004808d87ce140403ac3e5018211fc078838a804b01d4004808d004a0f9423f809387160e4421d8420811b02cc012837d06f602547fe8093011a46ac03a80090c4a03041c5921100921e52059c47f00e9024e012837d06f6484a046c0b300eb0094004837d06fe0dec9078075022a023203ac075004a0dec1bf837d241e042490e82250012434c1f282070abe05640958429087e024c302810e811b00941bf837b235a01d4275808d243a089400480050032004c8f08fff22660734103820305b6082441c81950f420a5414e92ff2442189c17582412446035436689510be22522089c00912da) (ReplayFast.packedGroup 6 0x8a402240638ac2018a160d17102f2496423f930508c2123c25883970a3e0eb42c7838a82b716bc979412b815e0ad403b863502b60b048c29189039e04ac8c6820d01ea4bfc14a815704e2134416d86ff0d961b848c3412b8256005c7e9412b801e04aa160c635096603fc3f8847500c615840b38b0880ef454c03b914d00464554203858905260ecc84f80131f9501de03b92f2857f0f7c15dc80703ad0ad62d592f3015d0ac6203809c855742b40098fdc854f18d419f8270854b0b6c37f8266854305e45678196800b00142bc4127800a049a14fc0050f750a6600284fc8527001437c428b800a2172144c0050ef5021e00280868503001427f427d800a1ce213bc005050109ae002836884cf00141bc425d800a2a9a12dc0050991001e002800684b300141354255800a0f5a129c0050729093e00287a88497001445b4249800a0cea11dc005064508be002830e845700141824213800a0be2106c005164d07f600282e083f3001417341d1800a07420f7c005061907ae00282c083bb001415d41d7800a0ad20e4c0050561070600282aa832f00141534189800a0a920bcc005053d05a60028288801700140054165800a09220a5c00504f904ae8c2865f05e60a540958c2a8293001418f41078c62179a069c86714fd02be01180af020e4584069916b000a45a4155929b1666127488040d3815e45a403d916701a606248b14107815e034c0d9916922c601ec0c4916681a702bc8b481071f9a005c552915d08ce034c225916081a702bc08380d31f9904fe2338536820f02bc083914a82031d2c13c848f0201041e8b48023020e457437692d507a64402083c00f000a008c150831f0a2e006c1a9410588ce00ea057c0050046189c082919922b2041c8ca813f231e0aac94d81b3231613cc0578fdb002e45d4885849b166502be00282b10f4a2c9c97f8715015e09cc14a8148827f008c23c918b027e001427981cd001e0ac415580af0f4a229c14a819704e6052613482db04ee1b32083c14b020d04fe7ed8aa508ce14ba082c627029204fc01181c1020e04140b28169000a0ac49678ad1084a440a0b4c00505564a6c0e7817922e105968cb917723221264308910c820b04fc0e08105000a0ac4967801702d1041609f81c10c4e0524083802103ea001400781cd089a07cc0118105056213cc05787a5052a05940cb41bd898221fc1af41078c5e16bc24680e7037a0a2c24381070d7507060028149027e189c01181c10392075c0ee84f305564a6c0c181eb1f9d060e0c18aa483d712643a5888908a107768bb81db8b5604220ebc005039a003c08282b1015e1e940cb8273000a0a54155929b09e609a416d83790cee2cca0e4c005002e062c155929b0a6e3ee42338ad280d71e940354105801e07348cb81052219070600285ab029204fc31380230c5e056c155929b031a07041af8b3308ce12645528fce838304248bb414b857e0f340734149800a04fc3138149029606ce017815f8c7611fc0af9304805f18ec017847f260a163c3f884af0a3d052600285ab0366070423c918905620aac15392cf0fce4bb48c386e102923f4c1e68aa5099a119c1f586470bf21a9430985e4829307340a441c1800a070401185ab0c5e07248b7818d1fa60a7c150925924ea148400990a6839318bc2d5847d04f61204552855d091e147c2c78389075a07243a58fce839318bc0c641c1802e11e47e981cd037703d414e9106836716ac35b918c827f189c011915b027e06cc00291530376455c15587e709e62c9c97f87d30d4e3b0475e915503d60a0455f861b16ce191c17d87030e0a11a423587e305b906ee0ad81ba8367456c01181b30e2206ee212914c8367456c0f58789114e075c5b341a780be0c2c3968a5282b7005c073413f8c4e45440ad800522a6456c0d391570d4e0aac3f381eb157e191c1398467047e1fc414a813e834f11f4240827b06b219620adc00522a20a8496a847f14aa14dc1d6815b229906660e7819581ea0a5432f418d800a0ac43d281cd001e02bc5c18196831700143264189800a18e43e6418388ce0d7a0bcc499166505a67ea81cf15a23ee20b2c27304d20b6c1bc86730cee327c6198c9282bf1d1c3f8415b83ba43fa0a5d185039e0ac4967814995a2441a0a1c42b1fa904fe24784fe8277123c09cc3ad0e9504be14a80f4825709cc37e4129a146004c7e7411386864402085c00509320a7c05fd259114502d60e780f4812b0ecc1f84023800a025401180b5003a45b48bd82a125aa441424d80be816b001405a916d05560a8494d92d5220a025461788890e99035e2de869f01ae1c6c3de82988213126440040cd94821fea05ac01d004500c643c86ec8047008c01880998c6a1b6c3454031a20a008c04c917f22be453c018917b039e02547668ed1016a45b406685a122fa001424d863502ae0bf415082ab01ea027423492d52546229c14a874d08ae09c44f483af0aa60b6c37f88eb034d03360029105012a0334233838f075a167c3a640cda20a033404a40b5802e02d204cd10522be453c018917b039e02d404a82bf0fe61a341d6916d052a0262066c49b05f902d68a7802322be3f44018917b016700140e682b101ea1e9414a871504e6090204cc49b021500c62d581630047460404a9105093a0264018915f050e2d249a3802322f6)) (q (ReplayFast.packedGroup 6 0xd5489143cb87de1c4a1e4d04f03a63e4a1e3c29d04a50f0e0e98044877f0034003411d891e204a017c02f010604743eb81f6805f059c01743bd841e07e2119ca8d04661c321ddc2db09d607421dcc00f23510ebe0aa84f914ed0e9e14a825c874b0e9400780111f190e967d2800d204d0e8e14e825c87433fec0069064873709cc55f4397851a2e321cac055081a284a1c4c36304610e1e13f8230870b0d8c0d9438380a2409a1c0c4f906910016139800486fb0f441be43538ae20d4a1bfc08721190df602a835286f7170c39d40f1832203c206cc5b901b10de617287b885bf18d42c342d585aa0b7a0d3c5b7034d025e1fb809682af18d40ab4371853e01221b4c4f9057d00be017836389421ada1aec4f90e390d661738a16860b13e4182434580ae13d415f43419fca0034826433d80a2052213cc03b10fe09e217dc4f500020bea19dc04d20cd0ce61128044866f0bdc0ae85ed1852143c344432385ee05742d481608643194c3d7431f880e1e4218ac1ad003d0c3e96a8852861b11fc982866908c10c2e251829d0f810c16361864485ff13d417dc40706110be62488a9e85c313341708aa485cf49d402442e38ca60122069c4110452034a0f2c057029107360f2846707220fac19440f1835a073407842e188ce1dda16ec2f30f25026e04d81e685af30c40ee40ef81de2d52169c86503ad0b3e0268148858f06d488c42c1809e014c81342b5802e4442155c6ed25464b5424c85d885330554149c41110590986233844f1039070e0da903882eb4b549518174837705a43d141b588220a4a0bacafb10da2aca0a1c593074904161c584eb020901862d585370e520182097c3f913764a9c5aa84190f6503ae1fc89bb07ce16ac077838c81cf013c0a440b3856a01cc2d08023036a03ac20380b3025e13cc073412fa2d616f41639198816703ac0da8023056a08c408580730b4204bc0598143032a0b040e441438726050a097c07301d60e4c0da82b50b4205d2075c023056a08c4085807301d6057c337812f22ee070c2e081d106920b6c3278260825f06d403980eb02be0ad411885bf01ba0d44880412984e61c52075c1b5004608c415a810b00e603ac09785bb0386065c3ce8179249a0d242ba8128825f06b42e0812f233213cc1a4801b215504be0dd81cf02f249345a985a5031a04bc16d82ab09e60742097c1cf0b4a04bc13841bba322230c88440eb84620ad408580730b4a0694167915b22a61c0407582db03a103ae13880eb052a0a648ab41b580460ad4118810b00e645448c2918d03760e4c20382d322c216f48c5870103121f74305861503690b4e8c285a1068a07242c49275075a0e341f58ae9058300043bc41bb821608c48c2915100e645bc16085bb039e06ec8c5415f82be45d42df9168859f45342dd9158858f168408442c1a2c216fc8b742b7802205a43f042b5856e01ca116c3b30b11057e2de85bb22b9042e03980230b7216d42db823102be45a48ae810b22c1057e03985b50462008c2d285b702be0adc11691992316060c0c68fda845b16942da85b702be0ad42db85a522ee08b48b742b78b4a179a0afc5e702bd08c62568072845b060c0c68fce82bf456c15b915880e701cc0af8627030b0ab431a824104e20a9c16982eb045a0614118414382864632157c5ab0051035e2d5862901ad098685190ad084a429a0dad193230e10948b9415f855e189c039802302be006413091752332442c8c581b52155098615a910304c245ba15bd14d084a45420afc627055e057a15ac17924b2101c451839d0932441a157c01d00e5035e35880d6854b11fc2309305091e13ac3a4400588ce0012130c1b906a108fe51286ec8473127459941e3801e052209ec13d1079076624d862a836b126c157419989e60afa089c4f30691041e0e8819705b61e7452e40ff89e60c6206cc2ad04720c1c15382eb0d66022c11681e3046102be0ec857d04c21872039c02300e6452c08380af01b2000402a90a10036044c8ae40d9a2d60364024801703de3f3206cc19522b902be0398107015e03648ae91610c66008c98280ed002613ac0f090a081b301cc057810722c2036407f4195880e0ada083c107015d064e008800682eb1134011914d22b6069420380e786be040c2c4846707d622f2059d19109e6101c01d82b70206119c00083eb07120eb41b840778fa205e2039c077056a02bc01180b301ce041c0bc8197249a1e74009817500e6073c5d181b5044a0a540c9824082eb45c48c887252151050e8bb82b12219039e00b80b3815e18d403b82b5004607d40ba8195047e039c0cc8179249a02cc7ee814309e60a540ab8271054a27a20cad15300e701cc8a64175889a008c0ca823f020e07cc07381790382493494d81cf0c6a055c0598fdd1f72050c279829508ae13440798175176908fe7ea86350319065631a844d22a63f2c0e98195034a456c073820d01ea4bfc14a815704e2134416d85328273147c2c78139071503b6319847f260a11842ab84b101d9056e24780bf817e05e2095c7a5039103fe13284b30c6603fc230847500c62c2203bc2b5015e18d403b812b02b608fc8c29189039e041c8c681c101ea461c45382950dc2055c13889e905b61a0211fc2b5015e18d40b382c1039e065c02280f50f3a089414a823f032709cc1dd8192858b) (q (ReplayFast.packedGroup 6 0xac1c981850d6e128403381b2834b00ac0d283d10506015c1c44283834a08f6036802a834b00ac00c863b05250676251862a82eb0fec176411f880e0f4414182a3057d040e02a8382819b0ccc379404385820f5481e402b8c4e00ac8e680432372445406690b50206467c13a83af239602cc31a84a115120a54190929482070e4c0668377030a44548dc8407239a0e4c8e584bd09461c0451a8db301660bc411e40cda22a46e48e680cd0166035617380fa819b47342038019233e033439891ca819b128c14e80cd0739010e015839307a2035408190b5023e010c8cf85ab04ea058c8e5411f831e061485a8411239a0e4c8e584bd0e1e128c38082f9044a081c330882522a2055460a410381aa0f4401591cd07260064021919f0b56058c8e584a3078d035688a802b8056040c0ba86350936047c45187f9100e0c7c06a411f82ea18d408f8393143e00920bac11f0056040c1e78175080e226c43b92b9235202cc275830b02a7054c566417589360e4c8e18025233a16ac14e8b1d02ea223208fc02b0206047c00c8635055a0f7c54481a510f5047e081802b00320e4c25e83cf09360ac41bb83df033a470c27581a50e022b342248db2820700ac88f911309e60784845911f2226004c7dd822d222e16ac08140318b6a034a015c39307a20ce424d811f00560094018888905f900ae015801907c5047e19c849b07a20e4c3cc92cf075200942d5834f055647748d3811f22b20acc27b8fed10f6004c20890bc823f19845c7822518fa4924362811e87530ea419cc3d107260ce420788210049103e0c2833885671ccc1a7929b05664152202c23718f90ff63308c7d171d0fce317827e8207101c08143e3813a100420883e507d242fc85d83eb09d60f8485c43678b6a17a2081c4f31012040a11bc35b06ce08dc59a43e184ee06dc11d43df880e104485943cfa3ba226c8e043a980320aac24d862b21790d16203834485070a641418407216507ae027800a833b06740f5439987ce053e056855f029e14720f5c1eb21650d86857804d208d0ce6155911c85f3128c1cc42c78eca029a14cc41105050a4e1c9826b8dce00920f5c425217d01b6152847f0b460e44036838e8187003405e80c303d503be12080ef054d06162de8184845f10445734181893218aa0bdc3f90d2d04c6241838a823f0a5439740ef84e61a9432440d584fe02ca064d08b0173167402440a18e624152033c47f0a0e025c211850513760f942ad821d00dd01663b4847701a900961ef8043004a46ac02c80232376019c22683b322261e34313818080b346ec02c80679fc6004c85981d9222501660e983390cc100960218059004a46bc31391d522a6445c24d87c880cb0f9c05280ad0abe053c288402580b20f7c02180250c4e46dc8a684f700ce3f848888013216208a40298155236208bc0a4804908020ea43c589bb0142047c032904880cf45348d881d30c4e46dc27b86150092065c106804501ea4a8c3db92ff044a0a5439985cf040e123c352867505b646d458c86ce804b0f7c02c8043004a004c313844d052602e420084110dde26ec1f2909f211642e4160902707d60fd424d81490c2a07e4020861f00ce296205cc0b9036a027484540b9a232455427b887a804b189c01280b90766074c11580c908021cd2064c627089a26ec1f483e522aa414406483f5009e00342b184730262175a05cce0d1c123f2c7f784f701721004207840507ca3fa41f586d104fa00ec94d86e10dca0be439940b989ee21ec7dd402586c20ecc0e9822b004a42e202cc3df008601648d7862723aa1cc45c791d30cc209fc1048499044a18bc1cc91d10802473c1f283eb04750166313805900261cc43308225008a074c7f78fed024e3fa202ccb8f09421984126823706b60d1c63e8acd01de26ea021c3df00860d8c8d691c500b242d40da91c680b347140098fe50766074c39891cb04fe09ac31791c880870f7c02191ab237646e402c90b3036a46f202cd1ab2376004c88986271fc605ec07691c080870f7c02191ad229a02e48589111041a09743c38295060e016428340b9a29a004c7f0809301724122049c3f908fe024c4dd40b9809e02e2021c3df008645448e282c7216a014c8e3829922290b1e8e282c700263f92163c3b303a608ac8e3404380860f7a05cc00d0291010e13280b90086454c85b8411045201241d481e7222d010e3138043052742fc8ad911f23b2055402982928087010c163908a8087010c2088229036a0f848aa4043a17642e437080790a0e083416d84eb00850d867d281b51fd102e600981f504ca189c05c91d523a2473c0e086e1114e01e43be85068173004c132862701723fbc7f58fe90c2a1b440cb86e1114e4bb413e85990bf502e61d983cf0172074c1d9807906c22eac0bc80f524b203cc42943cf83a608ac88c40b9802602e41e783f508310f8603c850705b613ac5db4025882208a401243dfa33a466c1ef85ef233e0f8c857841107c10f8e8cf91a100263f7c88783b300610f7e8d0919b22960f7c0098fdf221e0ecc1f1919f09361d343fd929b0e66189c8d443e3a342004c7ef817924b2047442943dfa33642bc20883df233e0f8604e910e87bf468410f91a904ca468c8d286150dc209f40e0818907b70fac45387d30b2e17ea11cc239211905ce02b817287af) (ReplayFast.packedGroup 6 0x1b2c37090e480ff00d42f7807e81b300bc86890db043e141c03c83bb21b9035e017827b0e8e1202014c035023a00a205ec2650dce07fa05bc2ad060e1f3c0fb40298c5600a2057c265015d01fe0178066805300d41b1802907a200d4118809500fe00bc02a835d227501fe0148035012a02dc31d827f07a208c4017840d017a003c03f83df05b60c1c1568015200901fe017807e817b00bc1828319244a13ac33685bd055a0a9c06c81f704f607fa05bc03506c600d404a802f00520f441bb8c3f04620554337823300aa00bc2068c0f0e020524007807f802a401a014c035005e01fc04a80b7226218ec017850700f2056489c8235038a19b42de82ad005102de04a807f006a00bc8988035005e141c03c84eb05b6074489d409582ce00d203fc0350c7600bc0b3807f012a485c33685bd055a0a9c23f86e706de1b1c3f84095806a00bc283807909d60b6c04a80790a0e0564289863b005e06b40af9175038a169c33682ad034901fe01a816700fe18ec01781c9016e09241c340b7801e0b0203fc63b005e141c03c827f09d60b6c03f809584b20044007801501263e5a03fc02f03a245da03dc661159a02dc1f4403580fe00d400a800f00f63eb405e900905c616ac7e18127012902f603d800f05463f0c7d6817b07123f4a03dc00f00f60e741d2800f07f20e647d1407b824e189c03d800f000206048088195204501ee313800f00220e4c19982ab1f3d00d601a807f00f602f486f812721e21bb496a83d3212502f609383bd094202f4171913c817b1284024819d25aa49d4290922c812b067491d9019045a48b203dc03500fe0e4c3138333012201ec81580e7214d02461788b8f0cc231f436282e9063a1cbc5d0884280f70e4c19983ae808f109484e4035802a049c03f80350b7201ec0238091012a43f4873889b2135025604383c70c55024603f81db0069011e2dc807b07260ccc15580470172426a023c0b90292013481d403580fe02440238095006a3ed487a822d21cd00d605e80490292145c01a9234812b01fc06b8107012a3edc2128faa820f0ea487040d789320a6402980b309420422023c34b0166035c023805300ae439a023c393066e126c12283310672011c1d98fb481af12640a4805300ae1d9c06b813d21c1035e19d86eb1f55024603f83930c4e0ccc15580911f6a43d411590f881230e4c06b8149009a00d404840d7859e3e7a03fc07f003a003c25a80d7002a003c7d48ffd0226189c80340d7801e00443138333002a3e5a05ed0110226408a03fc07f003a049c313818f0e1e423c86d90dd0e02434c24e84bd017a43542dc82c321b2435c10886e11bb902f624e835103fa13dc35390a307e6436203dc07b055101fe00e80bd00fe021c907407f817a041c00e862700fe18d41568a890216014c0b482ad0c6a2a240e385ab01ae002c0e682711156485429d921282d31cfc90c407f87c616ac0c280ff242e01241aa835102d2119c27581c705e20e4403f8132817b041c15781070b720074313818f0e1e0b0c10992232442487c00a83330e0201247ff9069053e487410880bd22de1b845318257171d084e0838627003a084c2dc82c3002a0844199818f0e1e0bcc89c913720663efc89a8701017a083c3708cc304ae298a179c18f0e1e12f4108833306360524380849d009a377483686e120dd084e19982cf20e506160899130820f041c093c6270309041e179801d0c4e041c911920f244210341a48213167a071a083c2f3003a189c1f18015020e044c90b4107803a189c17983e303921e9407f92111ffa075441e92130412049c112810716e6071a1f1c08724310bce00e862705e50c6e19982cf20e10bce00a833302920724029804d0f4a41ac8208f97169620f2154c63905e6197c55182a917760c6c3c943df89f228721eac2e30b460c321e7c49b0e650f1e24d8499228105ce0b98048877b02cc53a8148875f0bb40a4439d873a3eaa1d4d0f7084a43aa15fc4eb057d0e7e1179140806b012496a8751006902461999084806b07541d9803501220ec20ccc0550812066202cc20f0475009e02c8026873b0ac47d143998bba26ea1c4c62b0002055424d82a307f226ec37683e7015a1e2c3c0413d841204f21c1c407059908ae1d981d504550d3e204842c86773eac7d183d31f690ce60298298866f0e4c8a28fc70ebe11c20b4c1690a2e0cea199c3f906662ec4033433387f226ec00a851b07f226ec00a83988643003c026820f03750c2e8018f97077a400217ec04d00a64102163d0b123563f848888055081a0b1c006800320920cdc8a6879102aa1a82163c73f0166057417b822500aa075c3958319081a13ac16342f99fd2003482842ed809a21ca173c40d21a504ae0958714858300547fe41bb837620f2159c011001e3e5a151c011001e3e6214ec0fb201100ae01591ac82db05b428c429387661d2a141c4eb06a109ae2d2827e847b07ec63e417f852a1b84077416585b605fa082c39f0209030e1f383e907d60fe42009049009a05942b980c282fb18ec1788a890a7205f461485091085086607681b2823f086408f8001047908663138292834b0a9c32b8218805300a436382a6823f189c01581a5023e09ac02a805706c6427a135c02b0c760e4c141826a823f0694149802b0c76047a149c02b0c760e4c13581a50507)))) (q (q (ReplayFast.packedGroup 6 0x402c02f824114c214dc2218abb0e860384245808107fd00f60c58fc0803f009401e801f0026011c1068179100e496400b80a7016a0f4c07d80b3094209ac17192f321e102d617390d3020a0d340e783eb099a486a053d13321260b8c1a784a1220d011e8798055081a0b1416681cf07d6133491e401f804a00f4023801f003608340bc818b100e49647e18fff053a0f4c7e987312031007e0d6801f014e03c41628fad020e43aa053c20d100e29841f5818b142e3eb2023c18b203500f601e8013004a029c279820d002e060c0e081790f0e201c94d924d0c8a011c44d88c31666436c86a8635016a0a540798a8904e202cc16d80570245011e2798645211e425402380fb0856426c059829509c9029e01e8013041a1cac4038017014e4374322839509d6054c0e340a7841a201c06c831f094202ca01ec0a7003600940d680f5041a062c403803d0b4216ac25081f500e60d7c07d832b08ce400480183eb039e0dec1c5403d89e6006c01e80b305e20314085889b04f201447cb410b9f7e3e3c028819481eb062c7e482b1200d029e01280a70216062c7d18fb31136230c1af8fa91f6a1bec23385bb0f8e14dc38b8fb102fe03d2085c0250226029e053818b1f6d029e02a8229041a103439588070f220c240538bad0165041e0e487a5009249d41e1818d107208942d282090cc2080403982db09f210b43048266820b0b1486941038942008a06bd2cf174608943bc80df01ad03de7cd81931f5d03be91c9015021e41f206fc203040e082416d84970ca90366171802b2139035e008800f1f39034e069920e819301440f740c78036203a062c5ed18522b1c0b6408f811e0bd441983c50485009601280030036047c8d8402581560092061c0510a5502ae2d98291050e06ac10a81af268e4ac416a808b05d61bc4134402b82f203140e0402581560f4406181ad005600942d580ab0186047c06391110382222c0b191b5037e1942063d1b70172447a055c0ab09a6000a055c0c30056031c064811f03121f4c8d791ab236613cc370827705b6185405540c982f2496400191b7223e47543a683b300263fba063c0c3018e047c8d540c7823e030c2d580c7236613cc2d5800304ee0f2c1af803d05b64124233810b185217b4423816c818f46dc8e1911f0f1205e4062d29b24b21f6a061c01b000502f628682ef026901f626680c500fa0492022c5370916020c3948044816f003c0dd40af85460d02049c02f0125028631a8378812300bc555407f80da467a038c1ed072d01b600c80288083005c14740038006010404840698a0e01e4275853a8083189c16c800300d2010406490b280d3000c02090b3000642fc85890bb005242bc03090b9216e1b840e0820d04fa18541ed4041800642fc02090b11136422a020c003217e13cc85d8029215e010402b8103213e422c85c88c30dc2070413b90bd0fce0b6c2dd8c290bda29f40774041800642ec2798029000642bc7338e63041a1bec0e4830909824bfc3db92cf0816100c1f5801714c23e9485b80df14f2074c1138607065a18242e885cf04ce2d9c1db82b906021b8c3324003805201b4020919f023e46b400191b9058a01848e281d300d1000e0368041023e46b40018069802e3f92001c08700da010402a8029233e44540018229081a28dc10640418c4e0b640148041023e466c8d48069233a469403091a323421b840cb8615008609f497685fb208e0d84038869080d300a402081132351010602083a70d19016e279800b103e203440183dc8083189c020404586e612da020c0450082015402d8229081a005c7f7911f041a05240018a3680b7044c0204045823e010408991b68083047c02091ab237e470c88991bd03821b8412e83a30fce0a548e085bb01dd010602d804500860102022c22900c201148ea801703a63fba021c3f9137604141f340418422018404180410392012405780690292001c12a80a1008501a6041861f002e0be403f806907920b12034c00d1fd61b8430a827d00d2297a02dc11f005200940759049009a03ac82485ab02c605240068fe1056a0f340df805a815f005c81783bf1f75023e1fa83f704861354063406d82ce00bc03383850c66047c017844d011e11fc35b930508c212842ae848f229a147c02481550a821dd407b40678bde019a01ac155052e0962014c02900da02bc0938034815f00a4226802f0c76047c37391af2362023c30a827f00ce226461f914d06ee46ac0aa840d1815025637684a3061d024685a802f023e42c2047d115005e444203fcfe7001a413a01ac029006a01b608f801d216100d600a80350052047c00e806d2356103402a91b5235a210458a834b236d01b60bd8090806b005401a8029023e00748d6914d236a3f84029806d23560b1c0dc871c80db00a48d686270186098c8db884109d6059201ac6390052047c00e91ad229a46d48db84f706a24442014c0290b7a0ab401a863b060e025419f866d017a02da014c06d00fe035c0148035005e02bc847909d212e101c0c48807085a023c118817d2049035e014909080db01b41b1803480db036406b83d1006a08c402b806c81af0f4401a8231005200bc86d90d7015e437406b84f921b2062437092ff156d036601480350c76036403f90e721c602bc25190e90e02094c0c4829525fe0c1c54482db01ae) (q (ReplayFast.packedGroup 6 0x7040e4878721863e9c94d87a500f2000c38a8273013e433c417879321420df416d805e813f009411c90c4800b0164866863d00d2431c35381970f6e005c7d38005075a173430a90c8800b065c3db90c90c2a2bcc0e581d5000621d4002934680d3020c0704059804a4314860805921860ac48464059804a431403490c0808f00941aa90c48083005c7d3813f078216ac01290c500b20e3400183eb001e19e48508041147a016c31390ce80830f0482b848b0b560e3402385b702ea0dcc25b856f008101a615590cc803b01a42d9801d21de00bc86c90990a8e1c7c3fa90fa803b426400e806980da001c865401d803a029c86c401d800e00748654025813e033c86790c903124bfc01280692195009604f80cf219e0094866862d0a0e0eec131409f8c7603d485090c9013e09cc29c409f819e433c01290cd04ca432c86187890fce1b8404f8abf08ce431c2d5829a81eb043401280cf036500961328633005e43043fa85ab004a11fc861815b08c1033e06787ff0051033e00380f5005e430431b821f019d03d6003821f06a503ce219819b11b2061a078c053169903be10181f1040903ae902820f20c103860d387730c460db40a186b881bf459c8b2823b22d5034e06f800101a5037e890801b06fd034e06f86bf01a5037e2d185b30b5616bc8879129224e44ac02492d503921e9406f912509e609dc16d81952242005c13781291f79037e017847f08c24484247830d10a6036684680d780263ef2069d12f01a6448406b912508fe0e3c1c883ad07d6040206bc1bd225d034e01781bd2249033e15290c2819b0f9c61683e4818b1b541f34067a19647c407f920a80574804190804320c1009e0159122804b18cc3fa930500ce009c2d080630b260092060d1fb017244aa05ec011067902d68f4920d019a433a057c3eb022902b62d185768153312413440a78b6600aa052cac70a31027e3708141032d01e61438079035e01ac2d1826f04da0b940a282cb00c901ae1438079035e0a44035806480f34ac410d87450b4616b40d18595040609b416481a118890196032814480d70a3416a81a880c7160c2ae806280cb2cac841405f815209844054059850e0b7a023c48515fd001e3138006807f0fbc0288382807b31742d981ab06ae4a32018c47f10ea31742d987f5005e004c01e847b006100f623f80970bde156c01e904a8063045c0608441006100f61b2855b02a20b440744031818231840fb4007800e11fc04f86b70c761fc4250855d0062004c2ab85410a3e01e404982e502a100c6003847f013e1fc42ae86b7094200bc03381b30a3e03b42a0853d007d00960378418800f02ac003401f82de02f2003c2d9003e001c02f8031000e006c0128047007a004c0524047a0d2487408780131ffd00f60188007004a05e40e4887d00d6004c7e1901b104240643808ab4800f007c00383f913760f9c023803c800f01640188025000e019400b80a5815e0a840774007814a004400340a5a0fa41fc0da902a800f012415080a5000e43aa052c2a120f9019690d906900220a8202cc01f0b5602941f580eb00c200c401281ad104208dc1fe804900b2488489983a321a5016603280a721de43b402c902a814f0bb41978011206a09d48404065a286490c13a90f280630b64018405f87f226ec1f38013015a1a5c20f8220808f157c023858d019e14740a392ea808f157c3b7824306ea00fe1c5803f01c900f61fc89bb07ce05ec0a74031803e00940d6805f0026005c11b806507fa0314053803109ee011c05c803d0022013c1b5403da06e070c8124031807a072405c9109006240b2053c0a7039202d496780b9228e268c84e40c5954a208423380c50f62034c02492d50172442c117908881a7428c88183a322e9031605380b5055602e48a440b5a1ba41cc008824e814f034c8bb406587f226ec1f380a50abe10a42c6851080bf007c01280a700ca006c06c80b5018a037c1f5805f09ee062c0e4818900760c2c3d292ff0172035c7e240df87ce0f9420c80df083e1444121858b026103661fc89bb07ce04bc056841f01b1019600f80a7004a06b411b806507fa038407883eb00be13dc0c580490392062401d87a525fe035c07b40f187ce0f94052855f0a22162c245813081c3062c0e4901d00623e82032c3f900ca26ea06cc5410a21029e00f80250b5601844108315025e02d406280d901be0fac053805e81bf0f9c1f2841f02e10366159818b009240147e781191f7d031606280b903163f22069c0b9221903160c59006816b19841fe80b105d1029e27b818b0f96407c1f0902080bf062c7ec8fd700b23e42023c0490392062401d87a5259e4bfc02387791746004411280df20dd011e835819321a900f68b890a320820bf415b403180221de200fc2d9003e0094018913d02f249340c590090026437c11483a3174648b491385b50b56005c0694031807a004c0188047002605e49268017014e017c86840a7814e070202fc22907462e8c0ec921710424842023c01321d2005c90c849b0f6a044423381cf154a48da018d091058a05e40e79259227e16ac00b913100620e7a01ec03d008e006c02f818b03823ff4053d29b00560f3c081405f8316404a023c1790316011c92c8fab1ffa10443a7404783163eac0bc924d04520b1412e83a305162e8c0e582952022) (ReplayFast.packedGroup 6 0xc7462b40538c4e0b641088023004202ac01480830036018400b8067000a08dc30f81f500d2014c16d8263040a081c2d1823c80d345948b18fcd0dc218540ea8ca480a713dc029827703c63fda033c4a1171e198400d81fb0809018e2d9801700d500a6001801b005100b64dd83f907ce157c22680630c3200b42888b5480c7189c4dd83f907ce157c953838b0b5612842888a3f0b16031c066403980aa0aea019c02b20b5008601c8033005e47a4010801d0116018a01cc02100ce44bc019802f23d23fec01c9203012a03b4906406780ce00ce010801d23fe02048f4807700e645aa010c02123fe00cc026c0970a0e11fc2f785050ab608740378074804301a48f48b3700664194010801b009a0012019c033012647fa019c44d010a026401991e9010302048ff4085885e46a203dc19f00d9018e0098004806700cc015916a8067018c00280171ff601ec01791ff00a63cbc79981d5016e0a241048303013641948979207041600cc1f583f906520072019c15500a6075c39581dd0362021404480bb026e0b5c01980f10146096c0a583b7076a0af42a984ed064e199204dc321240d026600d91e901030204897408d8eb60f72045c3d500aa10241e881e101ba00ac8328693240d0206040906509361134368809d2536100422b89bb00560372040c0a7235202f405c801c80f700e490140778036001400b802b20ca013602683a1029101ce03991a90b662042039c0570292018e0078b36807301cc7fd803900ee018c8ff916b003a16ac03d83a1039901ee2bb83b90399018e03d9065005e47a403b8063003901ee01c916b00ee007402b80731ff616ac2bb81e3235101de039803900ee47fc0e4809322d641941d081ea80ef00e42d5844d00ee01e695383f90c32031203bc073007245ac83283a101cd01ce01c916b0b562a941e68017099a004c8f483eb000a01cc00e841520ca481c03e91a90022017c107833510c617f43d18613143211fc0e591ff06ce02d2039caa500e611fc8ff407380720b848b5403980e6007401590650072018c8f440398e6216ac01583c1002e16dc1f981a70cc22e3c126803900d6006c11183ab0e460ba2039c07300c247a200fc01f011501ce03391ff00d302e4897406780ce17bc00e4067805e47a4015906500c700fc903405f802207aa025c1f923ed002e005880d0095016e00e80d12336016c02f90c102ce47a4015838122b9017e00981e31fe101761ac90c080b7015c015915c80b30b8c002404f801a2ee2023c3d50039011619e801c807b0344073905a806f189c8ff839305b2008c8fc82110dc206243e992ff23fe00dc41085db23ed00de8ff91fd02ee12f43808af11bb900ae0a382f102d630a42b1820701621a22013c14d06ca009c3479082804f05341b2835b050a038c01b8081062202a2011c02b22ce0d2c905803d23ca00bc8fd84a1004e4694011801d008a001402a801700b6003c7fc4045807a006c8f2403d8056459c1a5920b0046007401e91fb084a1cc4904403d80560d8c8b3402b8046009c8d2802b23f600f47fc800f008a4794313801b00cd011601391a5007a3fe4007802b23f6008c1a2801c807b00ac8fd8023003a44ac0098017000a03f48f2402b8046007402b802f02ce4794905802b1ff2004c002912b08120d3c1b4880507be4b0c04d402b8046059c08680210431009e011801d035e0a1c06d80d122ce482c83080570b6600f404c920500d6005c8fd83ef02ee0172004c4f30011008e01391e5240a00ac8d285b3022a07ec01183eb03f2017c9004027804e0302015c04f23f600ac02c8ff9001e01149048627241644ac1a884f700c6459a022c6272416011c31a87310f16098c8b3912b0dda0b6c8f282470089013e049802b8056009c8fd402ba0c200443139205241644ac031916709ee013c32091e5002e006c7fc800500c200aa031c5ef23f61cc4904912b050601ea02cd12b002e479404980b923f5011e313920b0c6a1cc40ab916704c613dc16d80a1042e080c0778251000a020402981208087092c00240278bde025c049847f0ab602341fa8507043a1da2011c20901d6046c8d2401d803a010c8f5401da3de0b648f8801d23e6008c0e087e700924a8c8f6844d224612741408457052a197c8fa80dd0dc20e6c3974023803a47cc22680230a6e119c1eb401d8086026400e8017004747ac8ef80230942009a00ec635143e3fcc00e82d923e1011600d8004804701248f5802323be4a8c022862723e901161e7912280830104002404386c600bc8ef804323e2120409d8a94808718ec313802f23be18f423f836f0dce4c1423085a10366018c2478138803b47b48f78615233a075409581c1032e08ac00e827325361edc8ef91f30b9e0b7401785bb0c6a190c8fa91eb0a7230f40394041882210348ef4029823e466a012c5b30051007603b8af2800b00740028025218a02e48464005800a430200ec0052182430c846802505624312002d08d000a04fc02380050b56010402290c2800b016401290c505b200748638043205207243d28005219a026400190c9002e083c41e8fa680b30b6400e908d00b2430a02fc04500d1016602c90c7027e0104023c0472199016600290cd0132000c31a80490392005c3d28fa70e2a07bc139853906f9001601290c50cde062402c8005002e))) (q (ReplayFast.packedGroup 5 0x13cc01786e108ce21d400d87bd0936373a001c00b0012411c2d9810920c6000c00b80268063002c004802b208e20cc17a800308ce0eb401383f120c600bc01080179402005a017c01f06be007200bc10d001200c4149849b0035000e00580090026006c05380028017002400f801d0016003c0088017004e004c00d8005093608fa013c02b1f29005e0c8801f0166002400f801d05f6002e0c8801f003a002c0b980b280170d2c0c8801f003a002c00b804902e602cc004801f003a030c00dc02b2061005e0058021003e0074279800903c20362005c01f003a0d0c004c00900360014005801f003a189c08980208017009c1f5801f003a002c004802d00fe005c048862714c244947fa8055004247dc0078761005e458432e81b7016d00be01684a1071a0eb40198b4b106a1b640274027803e00740058009005a01fc00b80911fea285c007801f00720072005c06300130b6400f801d004e416400483ef23c5002600f801d004e4164004800d1fe2004c02e4009803e007401691e100120ca48ae4009803e007401390590012119c028800b02c20bdc0ae802f025a039407483470f85002e00f801d005a4784013905900a2002c0104009803e0074013905900a200b48f080350012008201ac02d23c2007c00e867922ba009c82c805102c20bdc017813309d614d2017c209026e0b4a013c02d23c2008c00f801d23c603448cd8627004213cc370802b22ba07cc0f2800f1fe2004c00280d3004e055401a86f705b6306c12f8206805b00bc01680370076416201bc02d005e007c00e8051006e00340088ff12336004c62e83eb00820b3201ec087000900ee016802f003e016a018d05d0056458a016c01f003a00b41b1823101aa189c010402d805a02b40188005003e011a01bc01f008900b600f801d080e012496a9275017e0ec424783ad08ca13ac30683d8803f007c0268093003f00b401d801f20b6034403f802b006e45848f0801701220dc47fa401f805a00ec00f83eb07ca0f9c2af81e9006e14448f0861901f1007e016803b23f2007c03f803723c2005c00d80431fe9007e016803b015e47e42d9811b0522082410a804b001a00f48b081f923ee01c400f808e8097046c104802d007647e47fa801300fa012a016c02d007703cc036402d8c4e00840558029089a0b6401180530076017c16d82f122ca00b481f820f04ee148c06f405f8c4e098c10282070b46093402f8223005601e202fc35b06ca0c5c054403b8c4e008427b805305b2008c055802900760b6c01686270042072413b805f20bd00ee313802109ee0434055844d04c6081410385a3049a01e4111803b062e) (q (ReplayFast.packedGroup 3 0xb343958495093e14a41f681e70196028a006c01f003a00f4001802d00263fd4001802d001601fc00f801d009207241929161019200ca005c003001200b400f801d01a247e401f905a8007000c0068009003e007417f800a801b002400f801d00ae002e15891008007002c004801f003a000c01485b3002e003415880d700b1005e004801f003a000c00b800500360664010401b8012007c00e8003002e00142048051057e0c8a00bc01f003a014400481950042058417b815d041202c409a812d09d604dc320808d07de44a2001c02b0062002c0118009072600b400f801d208e417c23785b305221dc40018021014a) (ReplayFast.packedGroup 2 0x70006034400080190002000c0028489004a0002002c0010006001400481df268d00260008015000200148418065062601ea002c287000701b4000c2d9000600b4004800b00fe3c5c78d801f003a0034000800f00223fd489280330026458400291f902aa10240c4823f03c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37710 : (runProg 6 (evenMask 217) (s37710,get4 s37710 0) p37710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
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
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s37710 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,Z6850,(R u1 Z4 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4717,Z7620,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1977,Z5279,Z1977,Z1977⟩,⟨(R (R Z2759 u50 50) u53 53),Z5960,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3847,Z7020,(R (R Z294 u66 66) u69 69)⟩,⟨(R u89 Z1337 89),Z4926,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u74 Z2172 74),Z5389,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3026,(R Z6152 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R Z588 u10 10),Z4135,(R Z7294 u75 75),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5015,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,Z5582,Z2326,Z2326⟩,⟨(R u55 Z3222 55),Z6380,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4415,Z7466,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1749 98),Z5146,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2472 112),Z5766,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R Z6686 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z6881,Z141⟩,⟨Z1138,Z4768,Z7780,Z1138⟩,⟨(R Z2024 u119 119),Z5308,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6008,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R Z321 u3 3),Z3867,Z7069,(R Z321 u3 3)⟩,⟨(R Z1382 u25 25),Z4942,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2208,Z5411,Z2208,Z2208⟩,⟨Z3050,(R Z6262 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z643 u9 9),Z4211,(R Z7323 u75 75),(R Z643 u9 9)⟩,⟨(R u96 Z1561 96),Z5035,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,Z5665,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6428,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z927,Z4533,Z7495,Z927⟩,⟨Z1799,Z5193,Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z5810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z6730,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3763,Z6937,(R u67 Z177 67)⟩,⟨(R u32 Z1212 32),Z4854,(R Z7826 u118 118),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z5342,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z6066,Z2959,Z2959⟩⟩,⟨⟨Z359,Z3885,Z7098,Z359⟩,⟨(R u32 Z1430 32),Z4968,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u75 75),Z5505,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3108,Z6295,Z3108,Z3108⟩⟩,⟨⟨(R Z694 u10 10),Z4255,(R Z7375 u75 75),(R Z694 u10 10)⟩,⟨(R u96 Z1603 96),Z5067,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z5702,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z6580,Z3331,Z3331⟩⟩,⟨⟨(R u67 Z972 67),Z4615,Z7544,(R u67 Z972 67)⟩,⟨(R u98 Z1847 98),Z5224,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2626 u119 119),Z5834,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3530,(R Z6771 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z255,Z3816,Z6968,Z255⟩,⟨(R u89 Z1281 89),Z4900,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5365,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2992,Z6112,Z2992,Z2992⟩⟩,⟨⟨(R u74 Z504 74),Z4029,Z7146,(R u74 Z504 74)⟩,⟨(R Z1489 u25 25),Z4992,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2280 112),Z5547,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,Z6338,Z3163,Z3163⟩⟩,⟨⟨Z741,Z4335,Z7416,Z741⟩,⟨(R u96 Z1646 96),Z5086,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z5733,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z6630,Z3385,Z3385⟩⟩,⟨⟨Z1019,Z4673,Z7598,Z1019⟩,⟨Z1899,Z5259,Z1899,Z1899⟩,⟨Z2673,Z5864,Z2673,Z2673⟩,⟨Z3595,Z6797,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,Z6856,(R u1 Z14 1)⟩,⟨Z1095,Z4725,Z7630,Z1095⟩,⟨Z1990,Z5287,Z1990,Z1990⟩,⟨(R u55 Z2807 55),Z5973,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3854,(R Z7053 u75 75),(R (R Z298 u66 66) u69 69)⟩,⟨(R u89 Z1342 89),Z4930,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u98 Z2179 98),Z5394,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3032,Z6164,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z607 74),Z4169,(R Z7301 u75 75),(R u74 Z607 74)⟩,⟨(R u32 Z1533 32),Z5019,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,Z5588,Z2334,Z2334⟩,⟨(R u55 Z3228 55),Z6396,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4463,Z7471,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5152,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2476 112),Z5775,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,Z6710,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z155,Z3722,Z6888,Z155⟩,⟨(R u55 Z1167 55),Z4778,(R Z7798 u118 118),(R u55 Z1167 55)⟩,⟨(R Z2028 u119 119),Z5319,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2921 113),Z6024,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u67 Z331 67),Z3871,Z7076,(R u67 Z331 67)⟩,⟨(R u89 Z1397 89),Z4946,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2217,Z5415,Z2217,Z2217⟩,⟨Z3055,(R Z6270 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z654,Z4229,(R (R Z7327 u75 75) u118 118),Z654⟩,⟨(R u32 Z1575 32),Z5046,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z5669,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,Z6440,Z3317,Z3317⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4547,Z7500,(R (R Z933 u66 66) u81 81)⟩,⟨(R u67 Z1810 67),Z5197,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2550 113),Z5816,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z6739,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z187,Z3769,Z6950,Z187⟩,⟨(R u32 Z1219 32),Z4865,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z5347,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6078,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z3983,(R Z7102 u118 118),Z378⟩,⟨(R u96 Z1444 96),Z4972,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z5524,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6314,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4279,(R Z7397 u75 75),(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z5071,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z5710,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z6594,Z3339,Z3339⟩⟩,⟨⟨(R Z984 u81 81),Z4625,Z7549,(R Z984 u81 81)⟩,⟨(R u98 Z1858 98),Z5231,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2647,Z5852,Z2647,Z2647⟩,⟨Z3538,(R Z6778 u75 75),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z260,Z3821,Z7002,Z260⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4907,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2139,Z5369,Z2139,Z2139⟩,⟨Z2996,Z6116,Z2996,Z2996⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4039,Z7151,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u85 Z1500 85),Z4996,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2287 112),Z5558,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3176,Z6346,Z3176,Z3176⟩⟩,⟨⟨Z748,Z4355,Z7421,Z748⟩,⟨(R u96 Z1650 96),Z5122,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z5742,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,Z6646,Z3395,Z3395⟩⟩,⟨⟨Z1027,Z4681,Z7604,Z1027⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5263,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2677,Z5869,Z2677,Z2677⟩,⟨Z3615,(R Z6801 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3675,Z6861,(R u1 Z41 1)⟩,⟨(R Z1116 u21 21),Z4745,Z7770,(R Z1116 u21 21)⟩,⟨(R u55 Z1996 55),Z5293,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5980,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z304,Z3858,(R Z7060 u75 75),Z304⟩,⟨(R u74 Z1350 74),Z4934,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2191,Z5399,Z2191,Z2191⟩,⟨Z3042,(R Z6236 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z621,Z4183,(R Z7311 u75 75),Z621⟩,⟨(R u96 Z1547 96),Z5027,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z5611,Z2338,Z2338⟩,⟨Z3260,Z6416,Z3260,Z3260⟩⟩,⟨⟨Z883,Z4483,Z7478,Z883⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5178,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u112 Z2480 112),Z5779,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,Z6716,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3737,(R Z6919 u75 75),Z161⟩,⟨(R u85 Z1185 85),Z4793,(R Z7803 u118 118),(R u85 Z1185 85)⟩,⟨(R u48 Z2045 48),Z5332,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),Z6032,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u67 Z343 67),Z3875,Z7086,(R u67 Z343 67)⟩,⟨Z1413,Z4950,Z1413,Z1413⟩,⟨Z2227,Z5454,Z2227,Z2227⟩,⟨Z3080,(R Z6282 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R Z668 u69 69),Z4237,(R Z7362 u75 75),(R Z668 u69 69)⟩,⟨(R u32 Z1579 32),Z5056,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z5683,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z6446,Z3321,Z3321⟩⟩,⟨⟨(R Z957 u3 3),Z4575,(R Z7534 u118 118),(R Z957 u3 3)⟩,⟨Z1826,Z5201,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z5826,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z6743 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R Z6954 u118 118),(R u1 Z201 1)⟩,⟨(R u96 Z1235 96),Z4878,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2105 u9 9),Z5355,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2978,Z6092,Z2978,Z2978⟩⟩,⟨⟨Z400,Z3993,Z7137,Z400⟩,⟨(R u96 Z1451 96),Z4976,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z5537,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z6319,Z3141,Z3141⟩⟩,⟨⟨Z721,Z4299,Z7404,Z721⟩,⟨(R u32 Z1629 32),Z5075,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z5714,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,Z6602,Z3357,Z3357⟩⟩,⟨⟨Z996,Z4635,Z7554,Z996⟩,⟨Z1871,Z5242,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z5856,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3564,Z6785,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z266,Z3825,Z7007,Z266⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4913,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5375,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3005,Z6136,Z3005,Z3005⟩⟩,⟨⟨Z522,Z4047,Z7156,Z522⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5001,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2308,Z5563,Z2308,Z2308⟩,⟨Z3182,Z6351,Z3182,Z3182⟩⟩,⟨⟨(R Z771 u75 75),Z4367,Z7455,(R Z771 u75 75)⟩,⟨(R u96 Z1654 96),Z5133,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z5746,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3425,(R Z6656 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z1036,Z4697,Z7609,Z1036⟩,⟨(R Z1946 u34 34),Z5267,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2748,Z5895,Z2748,Z2748⟩,⟨Z3619,Z6809,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3701,Z6867,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u85 Z1126 85),Z4758,Z7775,(R u85 Z1126 85)⟩,⟨Z2007,Z5304,Z2007,Z2007⟩,⟨(R u55 Z2844 55),Z6000,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z314,Z3862,(R Z7065 u75 75),Z314⟩,⟨Z1377,Z4938,Z1377,Z1377⟩,⟨Z2203,Z5406,Z2203,Z2203⟩,⟨Z3046,(R Z6242 u75 75),Z3046,Z3046⟩⟩,⟨⟨Z633,Z4197,(R (R Z7315 u75 75) u118 118),Z633⟩,⟨(R u96 Z1557 96),Z5031,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z5646,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6422,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z908 u50 50),Z4501,Z7488,(R Z908 u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5186,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),Z5788,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z6724,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3759,(R (R Z6927 u75 75) u118 118),(R u67 Z173 67)⟩,⟨Z1201,Z4843,(R Z7818 u118 118),Z1201⟩,⟨(R u112 Z2058 112),Z5337,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6044,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3879,(R Z7090 u118 118),(R Z350 u69 69)⟩,⟨(R u32 Z1420 32),Z4958,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u75 75),Z5470,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3101,(R Z6290 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z679,Z4245,(R Z7368 u75 75),Z679⟩,⟨(R u96 Z1599 96),Z5061,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z5693,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z6572,Z3325,Z3325⟩⟩,⟨⟨Z967,Z4601,Z7539,Z967⟩,⟨(R Z1839 u34 34),Z5211,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2605 113),Z5830,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3514,(R Z6764 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z247,Z3810,Z6962,Z247⟩,⟨(R u96 Z1242 96),Z4890,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z5359,Z2110,Z2110⟩,⟨Z2988,Z6100,Z2988,Z2988⟩⟩,⟨⟨Z405,Z4017,Z7142,Z405⟩,⟨(R u96 Z1458 96),Z4981,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z5543,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3155 u117 117),Z6326,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z737,Z4309,Z7409,Z737⟩,⟨(R u32 Z1642 32),Z5080,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z5726,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,Z6620,Z3378,Z3378⟩⟩,⟨⟨Z1011,Z4645,(R Z7560 u118 118),Z1011⟩,⟨(R Z1892 u53 53),Z5253,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2668,Z5860,Z2668,Z2668⟩,⟨Z3575,Z6790,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z287,Z3829,Z7014,Z287⟩,⟨(R (R Z1330 u10 10) u25 25),Z4922,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u98 Z2167 98),Z5379,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6144,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4115,(R Z7165 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,Z5006,Z1519,Z1519⟩,⟨Z2315,Z5573,Z2315,Z2315⟩,⟨Z3207,Z6370,Z3207,Z3207⟩⟩,⟨⟨(R Z775 u75 75),Z4397,Z7461,(R Z775 u75 75)⟩,⟨(R u96 Z1658 96),Z5142,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),Z5760,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3432,Z6672,Z3432,Z3432⟩⟩,⟨⟨Z1040,Z4707,(R Z7613 u118 118),Z1040⟩,⟨(R u98 Z1957 98),Z5271,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2755 u50 50) u53 53),Z5950,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3645,Z6815,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3660,(R Z6851 u118 118),(R u1 Z6 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4719,Z7622,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1980 55),Z5283,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2795 55),(R Z5966 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3850,Z7021,(R (R Z295 u66 66) u69 69)⟩,⟨(R u89 Z1338 89),Z4927,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u98 Z2176 98),Z5390,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3028,Z6158,Z3028,Z3028⟩⟩,⟨⟨Z590,Z4143,(R Z7298 u75 75),Z590⟩,⟨(R u32 Z1530 32),Z5016,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z5584,Z2327,Z2327⟩,⟨Z3223,(R Z6384 u118 118),Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4417,Z7467,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1750 98),Z5147,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2473 112),Z5767,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z6688 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z152,Z3710,Z6883,Z152⟩,⟨(R Z1147 u118 118),Z4773,Z7781,(R Z1147 u118 118)⟩,⟨Z2025,Z5309,Z2025,Z2025⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6012 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3868,Z7073,(R Z322 u3 3)⟩,⟨Z1385,Z4943,Z1385,Z1385⟩,⟨Z2209,Z5412,Z2209,Z2209⟩,⟨Z3051,(R Z6264 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R Z644 u9 9),Z4215,(R Z7324 u75 75),(R Z644 u9 9)⟩,⟨Z1572,Z5036,Z1572,Z1572⟩,⟨Z2347,Z5666,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6430 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4535,(R Z7496 u118 118),(R (R Z930 u66 66) u81 81)⟩,⟨(R u67 Z1800 67),Z5194,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2508 113),Z5813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z6732 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z184,Z3764,Z6938,Z184⟩,⟨(R u32 Z1215 32),Z4859,Z7832,(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z5344,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,Z6070,Z2962,Z2962⟩⟩,⟨⟨Z360,Z3886,Z7099,Z360⟩,⟨(R u32 Z1431 32),Z4969,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z5508,Z2242,Z2242⟩,⟨Z3109,Z6296,Z3109,Z3109⟩⟩,⟨⟨Z695,Z4259,(R Z7382 u75 75),Z695⟩,⟨(R u96 Z1604 96),Z5068,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z5704,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z6582 u118 118),Z3333,Z3333⟩⟩,⟨⟨(R u67 Z979 67),Z4617,Z7545,(R u67 Z979 67)⟩,⟨(R u98 Z1848 98),Z5225,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2628,Z5836,Z2628,Z2628⟩,⟨Z3531,(R Z6772 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z256,Z3817,Z6969,Z256⟩,⟨(R u89 Z1284 89),Z4903,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5366,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2993,Z6113,Z2993,Z2993⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4031,(R Z7147 u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1490 u21 21),Z4993,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2281 112),Z5548,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3164,Z6340,Z3164,Z3164⟩⟩,⟨⟨Z742,Z4337,Z7417,Z742⟩,⟨(R u96 Z1647 96),Z5092,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z5738,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,Z6632,Z3388,Z3388⟩⟩,⟨⟨Z1022,Z4675,(R Z7600 u118 118),Z1022⟩,⟨(R (R Z1919 u69 69) u97 97),Z5260,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2674,Z5865,Z2674,Z2674⟩,⟨Z3596,Z6798,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3668,Z6857,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1108,Z4729,Z7631,Z1108⟩,⟨(R u55 Z1991 55),Z5288,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z5974,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z299 u66 66),Z3855,(R Z7054 u75 75),(R Z299 u66 66)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z4931,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5395,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3035,Z6166,Z3035,Z3035⟩⟩,⟨⟨(R Z616 u75 75),Z4175,(R Z7305 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1534 32),Z5020,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,Z5597,Z2335,Z2335⟩,⟨Z3234,Z6398,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4465,Z7472,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5154,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2477 112),Z5776,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,Z6712,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z158,Z3724,Z6894,Z158⟩,⟨(R Z1169 u21 21),Z4779,Z7800,(R Z1169 u21 21)⟩,⟨(R Z2029 u119 119),Z5327,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2924 113),Z6026,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u67 Z332 67),Z3872,Z7080,(R u67 Z332 67)⟩,⟨(R u89 Z1399 89),Z4947,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2218,Z5416,Z2218,Z2218⟩,⟨Z3075,(R Z6272 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z660,Z4231,(R Z7329 u75 75),Z660⟩,⟨(R u32 Z1576 32),Z5049,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z5671,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,Z6442,Z3318,Z3318⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4549,Z7531,(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1812 u97 97),Z5198,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5823,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3771,Z6951,(R Z193 u66 66)⟩,⟨(R u32 Z1221 32),Z4870,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z5349,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6080,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z3987,Z7104,Z379⟩,⟨(R u96 Z1445 96),Z4973,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z5526,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6316,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4289,Z7398,(R u74 Z704 74)⟩,⟨(R u96 Z1608 96),Z5072,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z5711,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z6596,Z3341,Z3341⟩⟩,⟨⟨Z989,Z4627,Z7550,Z989⟩,⟨(R u98 Z1859 98),Z5234,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2648,Z5853,Z2648,Z2648⟩,⟨Z3539,Z6779,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z261,Z3822,Z7003,Z261⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4910,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2142,Z5370,Z2142,Z2142⟩,⟨Z2997,Z6119,Z2997,Z2997⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4041,Z7152,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z4997,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2295,Z5560,Z2295,Z2295⟩,⟨Z3177,Z6348,Z3177,Z3177⟩⟩,⟨⟨Z749,Z4359,Z7422,Z749⟩,⟨(R u96 Z1651 96),Z5127,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z5743,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,Z6648,Z3397,Z3397⟩⟩,⟨⟨Z1029,Z4689,Z7605,Z1029⟩,⟨Z1924,Z5264,Z1924,Z1924⟩,⟨Z2678,Z5870,Z2678,Z2678⟩,⟨Z3616,Z6803,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3677,Z6862,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1121,Z4751,(R Z7771 u118 118),Z1121⟩,⟨(R u55 Z1997 55),Z5298,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2840,Z5994,Z2840,Z2840⟩⟩,⟨⟨Z308,Z3859,(R Z7061 u75 75),Z308⟩,⟨(R u74 Z1353 74),Z4935,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2193,Z5403,Z2193,Z2193⟩,⟨Z3043,(R Z6238 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z622,Z4185,(R Z7312 u75 75),Z622⟩,⟨(R u96 Z1548 96),Z5028,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z5612,Z2339,Z2339⟩,⟨(R Z3261 u119 119),Z6418,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z905 u50 50),Z4489,(R Z7482 u118 118),(R Z905 u50 50)⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z5784,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,Z6717,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3739,(R Z6923 u75 75),(R Z162 u3 3)⟩,⟨(R u85 Z1186 85),Z4821,Z7805,(R u85 Z1186 85)⟩,⟨(R u48 Z2047 48),Z5334,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),(R Z6038 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u67 Z344 67),Z3876,Z7087,(R u67 Z344 67)⟩,⟨(R u32 Z1414 32),Z4951,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z5459,Z2229,Z2229⟩,⟨Z3087,(R Z6284 u75 75),Z3087,Z3087⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4239,(R Z7363 u75 75),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z5057,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z5684,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z6447,Z3322,Z3322⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4579,Z7536,(R (R Z959 u3 3) u51 51)⟩,⟨Z1828,Z5202,Z1828,Z1828⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5827,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3508,Z6745,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3794,Z6956,(R u1 Z205 1)⟩,⟨(R u96 Z1236 96),Z4879,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5356,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,Z6094,Z2984,Z2984⟩⟩,⟨⟨Z401,Z3995,Z7138,Z401⟩,⟨(R u96 Z1452 96),Z4977,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z5540,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,Z6320,Z3147,Z3147⟩⟩,⟨⟨Z724,Z4301,Z7405,Z724⟩,⟨(R u32 Z1632 32),Z5076,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z5715,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,Z6604,Z3372,Z3372⟩⟩,⟨⟨Z999,Z4639,Z7555,Z999⟩,⟨Z1873,Z5247,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),Z5857,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3566,Z6786,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z267,Z3826,Z7008,Z267⟩,⟨Z1307,Z4915,Z1307,Z1307⟩,⟨(R (R Z2162 u10 10) u34 34),Z5376,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3006,Z6138,Z3006,Z3006⟩⟩,⟨⟨Z531,Z4097,Z7157,Z531⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5002,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2312,Z5564,Z2312,Z2312⟩,⟨Z3184,Z6352,Z3184,Z3184⟩⟩,⟨⟨(R Z772 u75 75),Z4387,(R Z7456 u118 118),(R Z772 u75 75)⟩,⟨(R u96 Z1655 96),Z5137,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2459 48),Z5747,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3427,Z6664,Z3427,Z3427⟩⟩,⟨⟨Z1037,Z4701,Z7610,Z1037⟩,⟨(R Z1950 u34 34),Z5268,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2749,Z5930,Z2749,Z2749⟩,⟨Z3620,Z6810,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3703,Z6868,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u85 Z1127 85),Z4759,Z7776,(R u85 Z1127 85)⟩,⟨Z2014,Z5305,Z2014,Z2014⟩,⟨Z2852,Z6002,Z2852,Z2852⟩⟩,⟨⟨Z315,Z3863,(R Z7066 u75 75),Z315⟩,⟨Z1379,Z4939,Z1379,Z1379⟩,⟨Z2204,Z5407,Z2204,Z2204⟩,⟨Z3047,(R Z6244 u75 75),Z3047,Z3047⟩⟩,⟨⟨Z634,Z4205,(R Z7317 u75 75),Z634⟩,⟨(R u96 Z1558 96),Z5032,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,Z5649,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6423,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z4505,Z7492,Z920⟩,⟨Z1796,Z5188,Z1796,Z1796⟩,⟨(R u112 Z2485 112),Z5794,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,Z6725,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3760,(R Z6930 u75 75),(R u67 Z174 67)⟩,⟨(R u32 Z1206 32),Z4846,Z7821,(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z5338,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6046,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z353,Z3880,Z7092,Z353⟩,⟨(R u32 Z1424 32),Z4960,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2238 u75 75),Z5480,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3103,(R Z6292 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z680,Z4247,(R Z7369 u75 75),Z680⟩,⟨(R u96 Z1600 96),Z5062,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z5694,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z6574,Z3326,Z3326⟩⟩,⟨⟨(R u67 Z968 67),Z4605,Z7540,(R u67 Z968 67)⟩,⟨(R Z1844 u34 34),Z5212,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2615 113),Z5831,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3515,(R Z6765 u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z249,Z3811,Z6964,Z249⟩,⟨(R u96 Z1244 96),Z4893,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,Z5360,Z2112,Z2112⟩,⟨Z2989,(R Z6106 u75 75),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z497 74),Z4019,Z7143,(R u74 Z497 74)⟩,⟨Z1466,Z4983,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z5544,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3156 u117 117),Z6328,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z738,Z4311,Z7410,Z738⟩,⟨(R u96 Z1643 96),Z5082,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z5727,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,Z6624,Z3380,Z3380⟩⟩,⟨⟨Z1014,Z4647,Z7564,Z1014⟩,⟨(R Z1894 u53 53),Z5255,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2670,Z5861,Z2670,Z2670⟩,⟨Z3577,Z6791,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z288,Z3830,Z7015,Z288⟩,⟨(R Z1333 u10 10),Z4923,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),Z5380,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6146,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4117,Z7170,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5007,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2316,Z5574,Z2316,Z2316⟩,⟨(R Z3208 u118 118),Z6372,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z777,Z4401,Z7462,Z777⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5143,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2466 48),Z5763,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,(R Z6680 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z1041,Z4711,Z7615,Z1041⟩,⟨(R u98 Z1963 98),Z5272,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2756 u50 50) u53 53),Z5954,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3647,Z6817,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z6854,(R u1 Z7 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4721,(R Z7624 u118 118),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1983 55),Z5284,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 Z2796 55),(R Z5968 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3852,Z7025,(R (R Z296 u66 66) u69 69)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z4928,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5391,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3030,Z6160,Z3030,Z3030⟩⟩,⟨⟨(R Z591 u10 10),Z4155,(R Z7299 u75 75),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5017,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,Z5585,Z2332,Z2332⟩,⟨Z3224,Z6392,Z3224,Z3224⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4445,Z7468,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1752 98),Z5148,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2474 112),Z5771,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3443,Z6704,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z153,Z3716,(R Z6885 u75 75),Z153⟩,⟨Z1148,Z4774,Z7796,Z1148⟩,⟨(R Z2026 u119 119),Z5312,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2891 u119 119),Z6020,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3869,Z7074,(R Z323 u3 3)⟩,⟨(R u89 Z1388 89),Z4944,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2210,Z5413,Z2210,Z2210⟩,⟨Z3052,(R Z6266 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4221,(R Z7325 u75 75),Z647⟩,⟨(R u32 Z1573 32),Z5042,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,Z5667,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6432 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z4537,Z7498,(R Z931 u81 81)⟩,⟨Z1808,Z5195,Z1808,Z1808⟩,⟨(R u113 Z2512 113),Z5814,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z6734,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z185,Z3765,Z6939,Z185⟩,⟨(R u32 Z1216 32),Z4860,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z5345,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,Z6074,Z2965,Z2965⟩⟩,⟨⟨Z366,Z3979,Z7100,Z366⟩,⟨(R u32 Z1432 32),Z4970,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z5511,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z6298,Z3115,Z3115⟩⟩,⟨⟨(R Z697 u10 10),Z4267,(R Z7386 u75 75),(R Z697 u10 10)⟩,⟨(R u96 Z1605 96),Z5069,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z5706,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z6584 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z980,Z4619,Z7546,Z980⟩,⟨(R u98 Z1856 98),Z5227,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2645,Z5837,Z2645,Z2645⟩,⟨Z3533,(R Z6773 u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z258,Z3818,Z6970,Z258⟩,⟨(R u89 Z1287 89),Z4904,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5367,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2994,Z6114,Z2994,Z2994⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4033,Z7149,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z4994,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2285 112),Z5549,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3166,Z6342,Z3166,Z3166⟩⟩,⟨⟨Z743,Z4345,(R Z7418 u118 118),Z743⟩,⟨(R u96 Z1648 96),Z5097,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z5740,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,(R Z6636 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z1024,Z4677,Z7602,Z1024⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5261,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2675,Z5867,Z2675,Z2675⟩,⟨Z3613,Z6799,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R Z6858 u118 118),(R u1 Z36 1)⟩,⟨Z1113,Z4731,Z7632,Z1113⟩,⟨(R u55 Z1993 55),Z5289,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z5975,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z300,Z3856,(R Z7055 u75 75),Z300⟩,⟨(R u74 Z1347 74),Z4932,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5396,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3037,Z6168,Z3037,Z3037⟩⟩,⟨⟨Z618,Z4179,(R Z7306 u75 75),Z618⟩,⟨(R u32 Z1535 32),Z5021,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,Z5603,Z2336,Z2336⟩,⟨(R Z3258 u119 119),Z6400,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4467,Z7473,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5156,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u112 Z2478 112),Z5777,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,Z6713,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z159,Z3733,(R Z6917 u75 75),Z159⟩,⟨(R u85 Z1175 85),Z4780,Z7801,(R u85 Z1175 85)⟩,⟨(R u48 Z2039 48),Z5328,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z6028,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u67 Z333 67),Z3873,Z7081,(R u67 Z333 67)⟩,⟨(R u89 Z1401 89),Z4948,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2223,Z5417,Z2223,Z2223⟩,⟨Z3077,(R (R Z6274 u75 75) u118 118),Z3077,Z3077⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4233,(R Z7330 u75 75),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5053,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z5679,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,Z6444,Z3319,Z3319⟩⟩,⟨⟨Z936,Z4569,Z7532,Z936⟩,⟨Z1818,Z5199,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z5824,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,Z6741,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,Z6952,(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z4871,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,Z5351,Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6082 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z3989,Z7105,Z380⟩,⟨(R u96 Z1446 96),Z4974,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z5529,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6317,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4291,Z7402,(R u74 Z714 74)⟩,⟨Z1624,Z5073,Z1624,Z1624⟩,⟨(R u112 Z2390 112),Z5712,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,Z6598,Z3351,Z3351⟩⟩,⟨⟨Z992,Z4629,Z7551,Z992⟩,⟨(R u98 Z1860 98),Z5236,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5854,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3540,Z6780,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z262,Z3823,(R Z7004 u118 118),Z262⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4911,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5373,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2998,Z6120,Z2998,Z2998⟩⟩,⟨⟨Z518,Z4043,(R Z7153 u118 118),Z518⟩,⟨(R u89 Z1505 89),Z4999,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2302,Z5561,Z2302,Z2302⟩,⟨Z3180,Z6349,Z3180,Z3180⟩⟩,⟨⟨Z765,Z4363,Z7453,Z765⟩,⟨(R u96 Z1652 96),Z5128,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z5744,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z6650,Z3399,Z3399⟩⟩,⟨⟨Z1030,Z4693,Z7606,Z1030⟩,⟨Z1927,Z5265,Z1927,Z1927⟩,⟨Z2679,Z5871,Z2679,Z2679⟩,⟨Z3617,Z6804,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3680,Z6863,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u85 Z1122 85),Z4752,Z7773,(R u85 Z1122 85)⟩,⟨Z1999,Z5302,Z1999,Z1999⟩,⟨(R u55 Z2841 55),Z5996,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z309,Z3860,(R Z7062 u75 75),Z309⟩,⟨Z1360,Z4936,Z1360,Z1360⟩,⟨Z2198,Z5404,Z2198,Z2198⟩,⟨Z3044,(R Z6239 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z627,Z4187,(R Z7313 u75 75),Z627⟩,⟨(R u96 Z1549 96),Z5029,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z5624,Z2340,Z2340⟩,⟨(R Z3262 u119 119),Z6420,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z906 u50 50),Z4493,Z7486,(R Z906 u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5184,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),Z5785,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,Z6718,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3756,(R Z6925 u75 75),(R Z164 u3 3)⟩,⟨(R u85 Z1188 85),Z4822,Z7806,(R u85 Z1188 85)⟩,⟨(R u48 Z2048 48),Z5335,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6040 u75 75),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u67 Z345 67),Z3877,Z7088,(R u67 Z345 67)⟩,⟨(R u32 Z1418 32),Z4952,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2232,Z5466,Z2232,Z2232⟩,⟨Z3099,(R Z6286 u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4241,(R (R Z7365 u75 75) u118 118),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5058,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z5686,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z6448,Z3323,Z3323⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4583,Z7537,(R (R Z960 u3 3) u51 51)⟩,⟨Z1837,Z5203,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z5828,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,Z6746,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3797,Z6957,(R u1 Z207 1)⟩,⟨(R u96 Z1238 96),Z4880,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5357,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,Z6096,Z2985,Z2985⟩⟩,⟨⟨Z403,Z4011,Z7139,Z403⟩,⟨(R u96 Z1456 96),Z4978,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z5541,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u117 117),Z6322,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z735,Z4303,(R Z7406 u118 118),Z735⟩,⟨(R u32 Z1633 32),Z5077,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z5720,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3373,Z6608,Z3373,Z3373⟩⟩,⟨⟨Z1005,Z4641,Z7556,Z1005⟩,⟨Z1875,Z5248,Z1875,Z1875⟩,⟨Z2662,Z5858,Z2662,Z2662⟩,⟨Z3572,Z6787,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z270,Z3827,Z7009,Z270⟩,⟨(R (R Z1328 u10 10) u25 25),Z4916,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u98 Z2164 98),Z5377,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3009,Z6140,Z3009,Z3009⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4101,Z7161,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1511 89),Z5003,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2313,Z5565,Z2313,Z2313⟩,⟨(R Z3205 u118 118),Z6366,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z773 u75 75),Z4389,Z7459,(R Z773 u75 75)⟩,⟨(R u96 Z1656 96),Z5138,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),Z5749,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,Z6668,Z3428,Z3428⟩⟩,⟨⟨Z1038,Z4703,Z7611,Z1038⟩,⟨(R u98 Z1951 98),Z5269,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2750,(R Z5934 u118 118),Z2750,Z2750⟩,⟨Z3642,Z6811,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3704,Z6873,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u85 Z1129 85),Z4763,(R Z7777 u118 118),(R u85 Z1129 85)⟩,⟨Z2016,Z5306,Z2016,Z2016⟩,⟨Z2866,Z6004,Z2866,Z2866⟩⟩,⟨⟨Z316,Z3864,(R Z7067 u75 75),Z316⟩,⟨Z1380,Z4940,Z1380,Z1380⟩,⟨Z2205,Z5408,Z2205,Z2205⟩,⟨Z3048,(R Z6258 u75 75),Z3048,Z3048⟩⟩,⟨⟨(R Z639 u9 9),Z4207,(R Z7318 u75 75),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),Z5033,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z5653,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6424,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z922,Z4507,Z7493,Z922⟩,⟨Z1797,Z5189,Z1797,Z1797⟩,⟨(R u112 Z2487 112),Z5801,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,Z6728,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3761,Z6932,(R u67 Z175 67)⟩,⟨(R u32 Z1209 32),Z4848,Z7822,(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z5339,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z6048,Z2946,Z2946⟩⟩,⟨⟨Z354,Z3881,Z7093,Z354⟩,⟨(R u32 Z1425 32),Z4966,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2239 u75 75),Z5482,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3104,Z6293,Z3104,Z3104⟩⟩,⟨⟨(R Z692 u10 10),Z4249,(R Z7370 u75 75),(R Z692 u10 10)⟩,⟨(R u96 Z1601 96),Z5063,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z5695,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z6576,Z3327,Z3327⟩⟩,⟨⟨Z969,Z4607,(R Z7541 u118 118),Z969⟩,⟨(R u98 Z1845 98),Z5216,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2616 113),Z5832,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3527,(R Z6766 u75 75),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z250,Z3813,Z6965,Z250⟩,⟨(R u96 Z1245 96),Z4897,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2115,Z5362,Z2115,Z2115⟩,⟨Z2990,(R Z6108 u75 75),Z2990,Z2990⟩⟩,⟨⟨(R u74 Z498 74),Z4025,Z7144,(R u74 Z498 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z4985,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2275 112),Z5545,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3157 u117 117),(R Z6330 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z739,Z4315,Z7414,Z739⟩,⟨(R u96 Z1644 96),Z5083,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z5730,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3382,Z6626,Z3382,Z3382⟩⟩,⟨⟨Z1015,Z4667,Z7566,Z1015⟩,⟨(R Z1896 u53 53),Z5257,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2671,Z5862,Z2671,Z2671⟩,⟨Z3589,Z6792,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z289,Z3831,Z7016,Z289⟩,⟨(R u89 Z1335 89),Z4924,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u98 Z2170 98),Z5381,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6148,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4123,Z7172,Z565⟩,⟨(R u32 Z1521 32),Z5013,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,Z5576,Z2318,Z2318⟩,⟨(R Z3210 u118 118),Z6374,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4405,(R Z7463 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5144,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2467 48),Z5764,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z6682 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u85 Z1070 85),Z4713,Z7616,(R u85 Z1070 85)⟩,⟨(R u98 Z1968 98),Z5274,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2757 u50 50) u53 53),Z5956,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3649,Z6848,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z6855,(R u1 Z13 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4723,(R Z7626 u118 118),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1989 55),Z5286,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2797 55),Z5970,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z297 u69 69),Z3853,Z7036,(R Z297 u69 69)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z4929,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u74 Z2178 74),Z5393,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3031,Z6162,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z605 74),Z4167,(R Z7300 u75 75),(R u74 Z605 74)⟩,⟨(R u32 Z1532 32),Z5018,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z5586,Z2333,Z2333⟩,⟨(R u55 Z3225 55),Z6394,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4449,(R Z7469 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1755 98),Z5151,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2475 112),Z5774,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,Z6708,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z154,Z3719,Z6887,Z154⟩,⟨(R u55 Z1155 55),Z4776,Z7797,(R u55 Z1155 55)⟩,⟨(R Z2027 u119 119),Z5317,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2892 u118 118),Z6022,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3870,Z7075,(R Z326 u3 3)⟩,⟨(R u89 Z1390 89),Z4945,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2215,Z5414,Z2215,Z2215⟩,⟨Z3054,(R Z6268 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z648,Z4227,(R Z7326 u75 75),Z648⟩,⟨(R u32 Z1574 32),Z5044,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z5668,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6438,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4545,Z7499,(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1809 67),Z5196,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z5815,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3498,Z6735,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z186,Z3767,Z6946,Z186⟩,⟨(R u32 Z1218 32),Z4862,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z5346,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6076,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z3981,Z7101,Z377⟩,⟨(R u96 Z1440 96),Z4971,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),Z5513,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,Z6300,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z702 74),Z4275,(R Z7387 u75 75),(R u74 Z702 74)⟩,⟨(R u96 Z1606 96),Z5070,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z5707,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z6592,Z3337,Z3337⟩⟩,⟨⟨(R u67 Z982 67),Z4623,(R Z7547 u118 118),(R u67 Z982 67)⟩,⟨(R u98 Z1857 98),Z5230,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2646,Z5849,Z2646,Z2646⟩,⟨Z3536,(R Z6777 u75 75),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z259,Z3820,Z7001,Z259⟩,⟨(R u89 Z1293 89),Z4905,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2136,Z5368,Z2136,Z2136⟩,⟨Z2995,Z6115,Z2995,Z2995⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4035,Z7150,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u89 Z1499 89),Z4995,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),Z5557,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3175,Z6344,Z3175,Z3175⟩⟩,⟨⟨Z747,Z4349,Z7420,Z747⟩,⟨(R u96 Z1649 96),Z5104,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z5741,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,Z6644,Z3394,Z3394⟩⟩,⟨⟨Z1025,Z4679,Z7603,Z1025⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5262,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2676,Z5868,Z2676,Z2676⟩,⟨Z3614,Z6800,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3672,Z6860,(R u1 Z38 1)⟩,⟨Z1114,Z4739,Z7769,Z1114⟩,⟨(R u55 Z1994 55),Z5291,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5978,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z303,Z3857,(R Z7059 u75 75),Z303⟩,⟨(R u74 Z1349 74),Z4933,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2189,Z5397,Z2189,Z2189⟩,⟨Z3041,(R Z6234 u75 75),Z3041,Z3041⟩⟩,⟨⟨Z620,Z4181,(R Z7307 u75 75),Z620⟩,⟨(R u96 Z1546 96),Z5024,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,Z5610,Z2337,Z2337⟩,⟨(R Z3259 u119 119),Z6414,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4475,Z7477,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5164,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u112 Z2479 112),Z5778,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,(R Z6715 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3735,(R Z6918 u75 75),Z160⟩,⟨(R u85 Z1177 85),Z4787,Z7802,(R u85 Z1177 85)⟩,⟨(R u48 Z2044 48),Z5330,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6030,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z336,Z3874,Z7082,Z336⟩,⟨(R Z1411 u75 75),Z4949,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2226,Z5453,Z2226,Z2226⟩,⟨Z3078,(R (R Z6276 u75 75) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4235,(R Z7331 u75 75),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5055,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z5681,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,Z6445,Z3320,Z3320⟩⟩,⟨⟨Z941,Z4571,Z7533,Z941⟩,⟨Z1824,Z5200,Z1824,Z1824⟩,⟨(R u113 (R u98 Z2556 98) 113),Z5825,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3505,Z6742,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3774,Z6953,(R u1 Z199 1)⟩,⟨(R u96 Z1232 96),Z4875,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,Z5353,Z2084,Z2084⟩,⟨Z2976,(R Z6084 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z392,Z3991,Z7106,Z392⟩,⟨(R u96 Z1450 96),Z4975,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z5531,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6318,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4293,Z7403,(R u74 Z715 74)⟩,⟨(R u32 Z1628 32),Z5074,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z5713,Z2401,Z2401⟩,⟨Z3352,Z6600,Z3352,Z3352⟩⟩,⟨⟨Z993,Z4633,(R Z7552 u118 118),Z993⟩,⟨Z1869,Z5237,Z1869,Z1869⟩,⟨(R (R Z2650 u50 50) u51 51),Z5855,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3542,Z6784,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z263,Z3824,Z7006,Z263⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4912,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R Z2159 u10 10),Z5374,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,Z6134,Z2999,Z2999⟩⟩,⟨⟨Z519,Z4045,Z7155,Z519⟩,⟨(R u85 Z1506 85),Z5000,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2303,Z5562,Z2303,Z2303⟩,⟨Z3181,Z6350,Z3181,Z3181⟩⟩,⟨⟨Z766,Z4365,Z7454,Z766⟩,⟨(R u96 Z1653 96),Z5132,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z5745,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,Z6652,Z3424,Z3424⟩⟩,⟨⟨Z1031,Z4695,(R Z7607 u118 118),Z1031⟩,⟨Z1934,Z5266,Z1934,Z1934⟩,⟨Z2680,Z5872,Z2680,Z2680⟩,⟨Z3618,Z6805,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3699,(R Z6864 u118 118),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u85 Z1124 85),Z4757,Z7774,(R u85 Z1124 85)⟩,⟨Z2004,Z5303,Z2004,Z2004⟩,⟨(R u55 Z2843 55),Z5998,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z310,Z3861,(R (R Z7063 u75 75) u118 118),Z310⟩,⟨Z1368,Z4937,Z1368,Z1368⟩,⟨Z2202,Z5405,Z2202,Z2202⟩,⟨Z3045,(R Z6240 u75 75),Z3045,Z3045⟩⟩,⟨⟨Z628,Z4191,(R Z7314 u75 75),Z628⟩,⟨(R u96 Z1556 96),Z5030,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z5643,Z2341,Z2341⟩,⟨Z3264,Z6421,Z3264,Z3264⟩⟩,⟨⟨(R Z907 u50 50),Z4499,Z7487,(R Z907 u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5185,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),Z5787,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z6722,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3758,(R Z6926 u75 75),(R u67 Z172 67)⟩,⟨(R Z1199 u119 119),Z4840,Z7807,(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),Z5336,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z6042,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z346,Z3878,Z7089,Z346⟩,⟨(R u32 Z1419 32),Z4956,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z5467,Z2236,Z2236⟩,⟨Z3100,(R Z6288 u75 75),Z3100,Z3100⟩⟩,⟨⟨Z671,Z4243,(R Z7367 u75 75),Z671⟩,⟨(R u32 Z1582 32),Z5060,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z5692,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z6570,Z3324,Z3324⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4587,Z7538,(R (R Z962 u3 3) u51 51)⟩,⟨Z1838,Z5205,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z5829,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,Z6747,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3800,Z6958,(R u1 Z212 1)⟩,⟨(R u96 Z1241 96),Z4889,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5358,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2987,Z6098,Z2987,Z2987⟩⟩,⟨⟨Z404,Z4015,(R Z7140 u118 118),Z404⟩,⟨(R u96 Z1457 96),Z4979,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z5542,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3153 u117 117),Z6324,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z736,Z4307,Z7408,Z736⟩,⟨(R u32 Z1635 32),Z5078,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2405 48),Z5724,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z6612 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z1010,Z4643,(R Z7559 u118 118),Z1010⟩,⟨Z1886,Z5252,Z1886,Z1886⟩,⟨Z2664,Z5859,Z2664,Z2664⟩,⟨Z3574,(R Z6788 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z272,Z3828,Z7013,Z272⟩,⟨(R Z1329 u25 25),Z4921,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u74 Z2166 74),Z5378,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3018,Z6142,Z3018,Z3018⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4113,Z7162,(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),Z5004,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,Z5572,Z2314,Z2314⟩,⟨(R Z3206 u118 118),Z6368,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z774,Z4391,Z7460,Z774⟩,⟨(R u96 Z1657 96),Z5141,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),Z5752,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,Z6670,Z3430,Z3430⟩⟩,⟨⟨Z1039,Z4705,Z7612,Z1039⟩,⟨(R u98 Z1955 98),Z5270,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2754,Z5942,Z2754,Z2754⟩,⟨Z3644,(R Z6813 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z3706,(R Z6876 u118 118),(R (R u67 Z139 67) u75 75)⟩,⟨Z1133,Z4764,Z7779,Z1133⟩,⟨Z2018,Z5307,Z2018,Z2018⟩,⟨(R (R Z2887 u118 118) u119 119),Z6006,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z320,Z3866,Z7068,Z320⟩,⟨(R Z1381 u25 25),Z4941,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2207,Z5409,Z2207,Z2207⟩,⟨Z3049,(R Z6260 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R Z640 u9 9),Z4209,(R Z7319 u75 75),(R Z640 u9 9)⟩,⟨(R u96 Z1560 96),Z5034,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,Z5658,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6426,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z924,Z4509,Z7494,Z924⟩,⟨(R u67 Z1798 67),Z5192,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z5805,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3489,Z6729,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3762,Z6933,(R u67 Z176 67)⟩,⟨(R u32 Z1210 32),Z4850,(R Z7825 u118 118),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z5340,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z6050,Z2958,Z2958⟩⟩,⟨⟨Z356,Z3883,Z7094,Z356⟩,⟨(R u32 Z1426 32),Z4967,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2240 u75 75),Z5498,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3105,Z6294,Z3105,Z3105⟩⟩,⟨⟨(R Z693 u10 10),Z4251,(R Z7371 u75 75),(R Z693 u10 10)⟩,⟨(R u96 Z1602 96),Z5066,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z5697,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z6578,Z3328,Z3328⟩⟩,⟨⟨(R u67 Z970 67),Z4613,Z7543,(R u67 Z970 67)⟩,⟨(R u98 Z1846 98),Z5217,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2617 113),Z5833,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,(R Z6770 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z251,Z3814,(R Z6966 u118 118),Z251⟩,⟨(R u96 Z1247 96),Z4899,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5363,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2991,Z6110,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z501 74),Z4027,Z7145,(R u74 Z501 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z4991,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2279 112),Z5546,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R Z6332 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z740,Z4331,Z7415,Z740⟩,⟨(R u96 Z1645 96),Z5085,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z5731,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,Z6628,Z3384,Z3384⟩⟩,⟨⟨Z1017,Z4669,Z7597,Z1017⟩,⟨(R Z1897 u53 53),Z5258,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2672,Z5863,Z2672,Z2672⟩,⟨Z3591,Z6793,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z293,Z3842,(R Z7017 u118 118),Z293⟩,⟨(R u89 (R u74 Z1336 74) 89),Z4925,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5388,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6150 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4131,(R Z7293 u75 75),Z573⟩,⟨(R u32 Z1522 32),Z5014,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,Z5581,Z2319,Z2319⟩,⟨Z3211,Z6378,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4407,Z7465,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5145,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2471 48),Z5765,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R Z6684 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4715,Z7617,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1974 u118 118),Z5275,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2758 u53 53),Z5958,(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3651,Z6849,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37710 ok37710)
