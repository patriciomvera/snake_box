import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 74770146443272) (lf 57349) (lf 57349)) (node (lf 16174686381) (lf 3355754532) (lf 16174686381) (lf 16174686381)) (lf 5973385241) (lf 3506497)) (node (node (lf 112161729937549) (lf 1062926485121482764) (lf 112161729937549) (lf 112161729937549)) (node (lf 32439015923739) (lf 1044942872669356074) (lf 32439015923739) (lf 32439015923739)) (lf 16846282987) (lf 3506553)) (node (node (lf 963870386419851410) (lf 1044913186661007374) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1459212463857246212) (lf 891820486144081988) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 68727329169461) (lf 1134999476013858856)) (node (node (lf 1384489) (lf 82468875419670) (lf 1384489) (lf 1384489)) (lf 13758931085) (lf 3326221) (lf 1135024764781297750))) (node (node (node (lf 1006706695) (lf 1107960283043086344) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299813) (lf 7785037860) (lf 64325524299813) (lf 64325524299813)) (lf 138003407790235) (lf 3195211)) (node (node (lf 1187857) (lf 9224254819355742208012) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 135247849734186) (lf 4094074925) (lf 4094074925)) (lf 8855504637150434525356) (lf 837759150552727568)) (node (node (lf 50031738724379) (lf 81369363677204) (lf 50031738724379) (lf 50031738724379)) (node (lf 117661167575234) (lf 909835981883523142) (lf 117661167575234) (lf 117661167575234)) (lf 16712007864) (lf 927848737299611694)) (node (node (lf 1342097980676988938) (lf 1107967979624742934) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 113813078204559) (lf 3424537) (lf 9298113870836938735660))) (node (node (node (lf 110511187435657) (lf 666609713080860684) (lf 110511187435657) (lf 110511187435657)) (node (lf 93696104730989123407855638) (lf 3355787302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376054815) (lf 3359063)) (node (node (lf 29139004497941) (lf 7453160223793056235534) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341807) (lf 1044943972181000242) (lf 4228341807) (lf 4228341807)) (lf 1974385) (lf 1116982327987077144)) (node (node (lf 86322065875085) (lf 81369363791892) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556839325892) (lf 8781695125257353756746) (lf 127556839325892) (lf 127556839325892)) (lf 16980484285) (lf 963877534855512118)) (node (node (lf 129754989985965) (lf 84665751126042) (lf 129754989985965) (lf 129754989985965)) (lf 6107603027) (lf 3260709) (lf 1125984577896005658))) (node (node (node (lf 1155085) (lf 8707556834106585333772) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 7785300006) (lf 8120639513) (lf 8120639513)) (lf 62129453998121) (lf 3178861)) (node (node (lf 954862087519248530) (lf 1044913185855258638) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564849) (lf 135247849734194) (lf 1564849) (lf 1564849)) (lf 958515) (lf 1116982328255512604)) (node (node (lf 270361) (lf 1062930883168321556) (lf 270361) (lf 270361)) (lf 1679437) (lf 3260675) (lf 1117002669690388552)) (node (node (lf 130854635823246) (lf 882790197145141274) (lf 130854635823246) (lf 130854635823246)) (lf 48934106488855) (lf 3326251) (lf 630578717441228808)))) (node (node (node (node (lf 1335443) (lf 882780298319052808) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 107756703268900) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 3195205)) (node (node (lf 43433863536647) (lf 891789696731332620) (lf 43433863536647) (lf 43433863536647)) (node (lf 94905178124558541550665754) (lf 108857154650154) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68727060930637) (lf 3391869)) (node (node (lf 84628054252200188107210760) (lf 675621315750838292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1026937276696404162) (lf 9224281871739832057924) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 140204444672215) (lf 900814494413422636)) (node (node (lf 57727112241189) (lf 82471157121046) (lf 57727112241189) (lf 57727112241189)) (lf 1695823) (lf 3375377) (lf 1135043456478969976))) (node (node (node (lf 1543626759) (lf 909801899304763400) (lf 1543626759) (lf 1543626759)) (node (lf 12349513876) (lf 1062957271447273508) (lf 12349513876) (lf 12349513876)) (lf 1794205) (lf 3342667)) (node (node (lf 82209907429036952849072136) (lf 1062926485121810444) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107757) (lf 129750157590570) (lf 8389107757) (lf 8389107757)) (lf 1648386740367253582) (lf 981874338628845584)) (node (node (lf 10404369013426366930954) (lf 81367216209940) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 48933166964805) (lf 1071965570347974726) (lf 48933166964805) (lf 48933166964805)) (lf 68727731871803) (lf 837768497676632116)) (node (node (lf 26941055131685) (lf 84665751076890) (lf 26941055131685) (lf 26941055131685)) (lf 113813011087502) (lf 3277083) (lf 74775448141832))) (node (node (node (lf 109961364504713) (lf 7231790286609372577804) (lf 109961364504713) (lf 109961364504713)) (node (lf 135252279746710) (lf 111055640870950) (lf 135252279746710) (lf 135252279746710)) (lf 12987084340326780502048) (lf 3318163)) (node (node (lf 10182836931263069331460) (lf 9224065669270903930894) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8523341871) (lf 1107994367903711282) (lf 8523341871) (lf 8523341871)) (lf 111225898279995991998988336) (lf 774708756574732316)) (node (node (lf 12684861589) (lf 81371645493268) (lf 12684861589) (lf 12684861589)) (node (lf 1663051) (lf 1071984262045827154) (lf 1663051) (lf 1663051)) (lf 140204511772862) (lf 927843788759089210)) (node (node (lf 61026184060967) (lf 1125984577425588250) (lf 61026184060967) (lf 61026184060967)) (lf 48933972369477) (lf 3211559) (lf 8657715250))) (node (node (node (lf 24740957921293) (lf 909804095509135372) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 107756703334442) (lf 16711622839) (lf 16711622839)) (lf 1621361843598065704) (lf 3211631)) (node (node (lf 47832447000599) (lf 1107963581577969678) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222612656) (lf 127551134302258) (lf 104466222612656) (lf 104466222612656)) (lf 1007699) (lf 837759151492251678)) (node (node (lf 29140078338053) (lf 1062930883705405460) (lf 29140078338053) (lf 29140078338053)) (lf 59928551710733) (lf 3350935) (lf 963882481382768716)) (node (node (lf 3288703017) (lf 9224263834251578359834) (lf 3288703017) (lf 3288703017)) (lf 65426780905495) (lf 3277107) (lf 666607514057605128)))) (node (node (node (node (lf 2483101701) (lf 882780298319118344) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 7784972324) (lf 1482805) (lf 1482805)) (lf 50033349713947) (lf 3342661)) (node (node (lf 81605370723245044522893318) (lf 1062926485121548300) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 137451705696443) (lf 1044946171204288554) (lf 137451705696443) (lf 137451705696443)) (lf 1639378441600868428) (lf 3506557)) (node (node (lf 101715094446217) (lf 8707556838504631844884) (lf 101715094446217) (lf 101715094446217)) (node (lf 43435608825863) (lf 107759924822084) (lf 43435608825863) (lf 43435608825863)) (lf 136356019486902) (lf 954857689941966892)) (node (node (lf 89464347826477860678565896) (lf 891795195094941718) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 61028197556295) (lf 3277077) (lf 6420223629252828135454))) (node (node (node (lf 4764917767) (lf 1125974681821265928) (lf 4764917767) (lf 4764917767)) (node (lf 31339772698647) (lf 1062960569982205988) (lf 31339772698647) (lf 31339772698647)) (lf 2072781) (lf 3539279)) (node (node (lf 96766755192972) (lf 1062926485658894348) (lf 96766755192972) (lf 96766755192972)) (node (lf 16980091067) (lf 107757643006002) (lf 16980091067) (lf 16980091067)) (lf 140203907735759) (lf 774708756306296856)) (node (node (lf 981886983818403986) (lf 81367216242708) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729259986953) (lf 8781713137456840015942) (lf 57729259986953) (lf 57729259986953)) (lf 1144052860663447738) (lf 954862087988478004)) (node (node (lf 59926403964941) (lf 1062934181702828058) (lf 59926403964941) (lf 59926403964941)) (lf 5436465225) (lf 3440925) (lf 78073983025166))) (node (node (node (lf 2885787659) (lf 666609718449569804) (lf 2885787659) (lf 2885787659)) (node (lf 3825655849) (lf 7785037862) (lf 3825655849) (lf 3825655849)) (lf 1925315) (lf 3473761)) (node (node (lf 99516071190675) (lf 891790796242894862) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819325087) (lf 1071967769371164722) (lf 12819325087) (lf 12819325087)) (lf 132507124990184) (lf 837759151358033948)) (node (node (lf 34636696870927) (lf 882786896328556564) (lf 34636696870927) (lf 34636696870927)) (node (lf 12175256455500821782538) (lf 130849669234770) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1056893) (lf 1080966176089964602)) (node (node (lf 61026049810447) (lf 1044919782925025306) (lf 61026049810447) (lf 61026049810447)) (lf 64327403610181) (lf 3326247) (lf 8657993778))) (node (node (node (lf 42334217805837) (lf 1125976880844144652) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524441) (lf 127550328553514) (lf 12416524441) (lf 12416524441)) (lf 136905372803241) (lf 3408241)) (node (node (lf 10256777044239291965446) (lf 882783600075374606) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 1108015258624950322) (lf 1613893) (lf 1613893)) (lf 8121131093) (lf 774711505823563816)) (node (node (lf 30239724216359) (lf 693636811490279446) (lf 30239724216359) (lf 30239724216359)) (lf 12249124497688531386380) (lf 3547567) (lf 1135019267223158860)) (node (node (lf 7583703081) (lf 1062934181703204890) (lf 7583703081) (lf 7583703081)) (lf 16510542022) (lf 3473719) (lf 666607519426314248)))) (node (node (node (node (lf 4630618117) (lf 1044909887320375304) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 111055640870948) (lf 64324987412501) (lf 64324987412501)) (lf 12765696389844702937114) (lf 3293511)) (node (node (lf 95668115996815) (lf 1125976880844259340) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124085) (lf 127550328815658) (lf 4094124085) (lf 4094124085)) (lf 139104396091565) (lf 3506559)) (node (node (lf 1269787) (lf 81367216193556) (lf 1269787) (lf 1269787)) (node (lf 1468220762355195910) (lf 1062957271984472132) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 113643749955258445145505848) (lf 1135001675037114412)) (node (node (lf 127555698237576) (lf 1044917583902031894) (lf 127555698237576) (lf 127555698237576)) (lf 52232104501263) (lf 3277079) (lf 9150395803058917769260))) (node (node (node (lf 40134926082057) (lf 9224443968341068857352) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258007) (lf 7785300004) (lf 65424633258007) (lf 65424633258007)) (lf 6376087639) (lf 3277139)) (node (node (lf 10403094675) (lf 666610813532012558) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 107759924707378) (lf 12684992669) (lf 12684992669)) (lf 1144046262788374734) (lf 900809545872900120)) (node (node (lf 85835946946058649289785356) (lf 81371645427732) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 111058459705418) (lf 128106595147973) (lf 128106595147973)) (lf 14020102025499227619388) (lf 1116991674574110772)) (node (node (lf 90673421238059478307651596) (lf 909811792090546202) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5436416017) (lf 3490079) (lf 81371645354004))) (node (node (node (lf 5033287691) (lf 693631311247785996) (lf 5033287691) (lf 5033287691)) (node (lf 3825639449) (lf 107759924707366) (lf 3825639449) (lf 3825639449)) (lf 15638241477) (lf 3178857)) (node (node (lf 117110136316053) (lf 882783596854001678) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 127550328815666) (lf 17114325151) (lf 17114325151)) (lf 132506990739632) (lf 954852741669879836)) (node (node (lf 104464276209814) (lf 891794097865015316) (lf 104464276209814) (lf 104464276209814)) (node (lf 981897982156300482) (lf 9224444021117626990696) (lf 981897982156300482) (lf 981897982156300482)) (lf 3195139) (lf 918844286085726280)) (node (node (lf 91277957943850287122169870) (lf 1125984577425653786) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12544308436063486509076) (lf 3162411) (lf 111056177938465))) (node (node (node (lf 95118293082253) (lf 882782497342308364) (lf 95118293082253) (lf 95118293082253)) (node (lf 33539064422427) (lf 135247849472042) (lf 33539064422427) (lf 33539064422427)) (lf 1080992018976014504) (lf 3408249)) (node (node (lf 118209782161559) (lf 909805197839646734) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412128261) (lf 135247850012722) (lf 46734412128261) (lf 46734412128261)) (lf 7852433461) (lf 918826693899681832)) (node (node (lf 1324087980348211239) (lf 82468875354134) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 15906480331) (lf 3326217) (lf 1080980469741125716)) (node (node (lf 11879702673) (lf 1062934182240288794) (lf 11879702673) (lf 11879702673)) (lf 5973401685) (lf 3375425) (lf 8559964864919107715080))))) (node (node (node (node (node (lf 90117) (lf 1071931485487153160) (lf 90117) (lf 90117)) (node (lf 11879653521) (lf 130849265991716) (lf 11879653521) (lf 11879653521)) (lf 8120901705) (lf 3522881)) (node (node (lf 112161730035853) (lf 76973598916620) (lf 112161730035853) (lf 112161730035853)) (node (lf 67623924949035) (lf 1062957271447273514) (lf 67623924949035) (lf 67623924949035)) (lf 16040943819) (lf 3187075)) (node (node (lf 1253401) (lf 9224443971639603740686) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 909834882371895364) (lf 125907840344261) (lf 125907840344261)) (lf 2023543) (lf 783720904101576748)) (node (node (lf 26940786663461) (lf 1044917583901769750) (lf 26940786663461) (lf 26940786663461)) (lf 130305886822541) (lf 3211535) (lf 1117012565295038554))) (node (node (node (lf 1543577607) (lf 882780299258789896) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 137447141163044) (lf 64324987297813) (lf 64324987297813)) (lf 1794261) (lf 3244363)) (node (node (lf 82208726765350394861289480) (lf 909804096046317580) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074909) (lf 1062977062656868394) (lf 4094074909) (lf 4094074909)) (lf 9298226494919463764140) (lf 900809545336029200)) (node (node (lf 50031738740763) (lf 1062930883167944724) (lf 50031738740763) (lf 50031738740763)) (node (lf 117661570228418) (lf 8707773038774536716358) (lf 117661570228418) (lf 117661570228418)) (lf 2056315) (lf 954858789453594670)) (node (node (lf 1342104577746755594) (lf 1125982378402660374) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 131405532717199) (lf 3490073) (lf 8855419034664868462636))) (node (node (node (lf 110512261177481) (lf 666609713215078412) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802102669463) (lf 5503270950) (lf 135802102669463) (lf 135802102669463)) (lf 6375989279) (lf 3424599)) (node (node (lf 46731190542357) (lf 675618014934253582) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 1062958370958917682) (lf 4228341791) (lf 4228341791)) (lf 62129856946281) (lf 1134996726496591896)) (node (node (lf 10537361557) (lf 1044916484390141972) (lf 10537361557) (lf 10537361557)) (node (lf 110514207752328) (lf 1062960570519355466) (lf 110514207752328) (lf 110514207752328)) (lf 2089087) (lf 981884785264377910)) (node (node (lf 129754184654988) (lf 84667898609690) (lf 129754184654988) (lf 129754184654988)) (lf 6107619411) (lf 3309861) (lf 8657453098))) (node (node (node (lf 24740957888523) (lf 9224065668171392303116) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416639157) (lf 137447141425190) (lf 12416639157) (lf 12416639157)) (lf 1621361844068098120) (lf 3244397)) (node (node (lf 954862087519273109) (lf 1062927584633176078) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548473) (lf 137447141425202) (lf 1548473) (lf 1548473)) (lf 1007735) (lf 1134996726765027356)) (node (node (lf 270353) (lf 1071938082557280276) (lf 270353) (lf 270353)) (lf 44535388921925) (lf 3293443) (lf 1135017068199903304)) (node (node (lf 3288719405) (lf 9224254827052323602458) (lf 3288719405) (lf 3288719405)) (lf 65426781003847) (lf 3457325) (lf 639585916695986184)))) (node (node (node (node (lf 1597587) (lf 74772293959688) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 111055640805412) (lf 3959857203) (lf 3959857203)) (lf 52232909905995) (lf 3227973)) (node (node (lf 81604190059559036492267526) (lf 909804095509250060) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 138001394393243) (lf 1071965570347876394) (lf 138001394393243) (lf 138001394393243)) (lf 68727060930605) (lf 3416479)) (node (node (lf 84628054252200188107194376) (lf 693635709831168020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1026937276964839618) (lf 1044942872669470788) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140204310192311) (lf 918828892922937388)) (node (node (lf 57727112241161) (lf 1107967979624480790) (lf 57727112241161) (lf 57727112241161)) (lf 44535523139655) (lf 3408145) (lf 1144052854756982908))) (node (node (node (lf 2617368583) (lf 1062924286098554888) (lf 2617368583) (lf 2617368583)) (node (lf 12617949332) (lf 107759924707364) (lf 12617949332) (lf 12617949332)) (lf 1745101) (lf 3391821)) (node (node (lf 82209907429036952849055752) (lf 1071933684510769164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107741) (lf 137447141703722) (lf 8389107741) (lf 8389107741)) (lf 1648379043718479918) (lf 1116982327450206224)) (node (node (lf 10404369013426501148682) (lf 882786895388786708) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 57729259987013) (lf 108859436449862) (lf 57729259987013) (lf 57729259987013)) (lf 69827243499579) (lf 900818892459933748)) (node (node (lf 33538124898341) (lf 882790193923653658) (lf 33538124898341) (lf 33538124898341)) (lf 130855776895118) (lf 3293467) (lf 76974471331852))) (node (node (node (lf 109962438246537) (lf 7453151215494289850380) (lf 109962438246537) (lf 109962438246537)) (node (lf 135252682399894) (lf 5503336486) (lf 135252682399894) (lf 135252682399894)) (lf 1925349) (lf 3375457)) (node (node (lf 10182981059645284720644) (lf 78068681310222) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8523341855) (lf 111056177938482) (lf 8523341855) (lf 8523341855)) (lf 111225898279995991730552880) (lf 783715955829489692)) (node (node (lf 12684861581) (lf 1107966880112853012) (lf 12684861581) (lf 12684861581)) (node (lf 50033081294923) (lf 127551134302290) (lf 50033081294923) (lf 50033081294923)) (lf 140204511707326) (lf 954865386523361338)) (node (node (lf 34637770743847) (lf 891797393312727066) (lf 34637770743847) (lf 34637770743847)) (lf 64327135158341) (lf 3227943) (lf 130849266090017))) (node (node (node (lf 42333143965709) (lf 76971317166092) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622761) (lf 108856349179946) (lf 12416622761) (lf 12416622761)) (lf 132506789388489) (lf 3285391)) (node (node (lf 10256632915856673923078) (lf 1125977980355887118) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1614019) (lf 1108013059601662002) (lf 1614019) (lf 1614019)) (lf 1007667) (lf 878304192522305566)) (node (node (lf 1315075283132653572) (lf 1107966880113393684) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 59928820162629) (lf 3449251) (lf 981896879892283468)) (node (node (lf 3288702993) (lf 909811792627712026) (lf 3288702993) (lf 3288702993)) (lf 103367511432038939215151126) (lf 3309875) (lf 666607514997129224)))) (node (node (node (node (lf 4630585349) (lf 891787497708077064) (lf 4630585349) (lf 4630585349)) (node (lf 33538661834789) (lf 137447141097508) (lf 33538661834789) (lf 33538661834789)) (lf 67626072694811) (lf 3162439)) (node (node (lf 96217938927759) (lf 1071933684510507020) (lf 96217938927759) (lf 96217938927759)) (node (lf 137451571470490) (lf 1062960569982205994) (lf 137451571470490) (lf 137451571470490)) (lf 1639378441600868396) (lf 3539325)) (node (node (lf 84122707067016) (lf 693635714260353044) (lf 84122707067016) (lf 84122707067016)) (node (lf 47833655336967) (lf 1107993268392181828) (lf 47833655336967) (lf 47833655336967)) (lf 139654554370230) (lf 981879287706239020)) (node (node (lf 101166882300040) (lf 8560181045397803286550) (lf 101166882300040) (lf 101166882300040)) (lf 43435743043599) (lf 3293461) (lf 7600833264370896437278))) (node (node (node (lf 4765048839) (lf 8707908112678497615880) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680295) (lf 111058459639844) (lf 34638307680295) (lf 34638307680295)) (lf 1679517) (lf 3162451)) (node (node (lf 96766755192968) (lf 9224434963340837355532) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685058221) (lf 1044942872669356082) (lf 12685058221) (lf 12685058221)) (lf 140203907735727) (lf 810737553325326360)) (node (node (lf 981886983952621714) (lf 882786895388819476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 57729259970569) (lf 1062958371496099910) (lf 57729259970569) (lf 57729259970569)) (lf 1135045110511911098) (lf 963869287243235380)) (node (node (lf 59926672416805) (lf 84670180261914) (lf 59926672416805) (lf 59926672416805)) (lf 5436448841) (lf 3473693) (lf 882783600947789838))) (node (node (node (lf 5033271307) (lf 675616913275142156) (lf 5033271307) (lf 5033271307)) (node (lf 3825655833) (lf 137447141163046) (lf 3825655833) (lf 3825655833)) (lf 1925283) (lf 3490145)) (node (node (lf 117108257235091) (lf 78070828843022) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 111058459639858) (lf 17114325179) (lf 17114325179)) (lf 1085498367919587504) (lf 900809546141335580)) (node (node (lf 86441664369572614550765582) (lf 8707745989688981749780) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486230763086635018) (lf 135247850012754) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1056889) (lf 1116994973108994106)) (node (node (lf 34637770711055) (lf 1062934181702942746) (lf 34637770711055) (lf 34637770711055)) (lf 48933972254741) (lf 3408169) (lf 137447141163041))) (node (node (node (lf 80999653353768227677749252) (lf 1062926485121449996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622825) (lf 129749620244522) (lf 16711622825) (lf 16711622825)) (lf 132506789159081) (lf 3457393)) (node (node (lf 118207768879251) (lf 891790797048430606) (lf 118207768879251) (lf 118207768879251)) (node (lf 46734412161093) (lf 1126029657402867762) (lf 46734412161093) (lf 46734412161093)) (lf 8121131061) (lf 810740302842593320)) (node (node (lf 25841275035655) (lf 82466727821334) (lf 25841275035655) (lf 25841275035655)) (lf 12249124497688531337228) (lf 3178761) (lf 981897979403911246)) (node (node (lf 7583703057) (lf 84670180638746) (lf 7583703057) (lf 7583703057)) (lf 14430027926) (lf 3506487) (lf 675614714251886600)))) (node (node (node (node (lf 2483200005) (lf 1062924286098292744) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 5503336484) (lf 31339638464533) (lf 31339638464533)) (lf 16846119115) (lf 3342663)) (node (node (lf 113260302041231) (lf 882782498282045452) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124077) (lf 129749620506666) (lf 4094124077) (lf 4094124077)) (lf 132507057627309) (lf 734172510832263184)) (node (node (lf 32437673631771) (lf 882786895388770324) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762757849094) (lf 9224434994127162933316) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 113643749955257345633878072) (lf 1144008874291871788)) (node (node (lf 32438747504683) (lf 1062931982679949334) (lf 32438747504683) (lf 32438747504683)) (lf 61028197523471) (lf 3293463) (lf 9297969755648862617644))) (node (node (node (lf 79791760605864921497911300) (lf 639588115719241740) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638307581975) (lf 137447141425188) (lf 34638307581975) (lf 34638307581975)) (lf 6376087631) (lf 3342675)) (node (node (lf 10403111059) (lf 666610815679496206) (lf 10403111059) (lf 10403111059)) (node (lf 16980091053) (lf 1107993268392067122) (lf 16980091053) (lf 16980091053)) (lf 1144046262788374702) (lf 918823944382414872)) (node (node (lf 10478020867438799962132) (lf 882786895388885012) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 110514274869385) (lf 1107996566927065162) (lf 110514274869385) (lf 110514274869385)) (lf 14020102025499227553852) (lf 1135006073083625524)) (node (node (lf 130304007577741) (lf 84667898576922) (lf 130304007577741) (lf 130304007577741)) (lf 7583965201) (lf 3178789) (lf 81372518449172))) (node (node (node (lf 2885902347) (lf 693631311784656908) (lf 2885902347) (lf 2885902347)) (node (lf 8120639541) (lf 111056177938470) (lf 8120639541) (lf 8120639541)) (lf 15906676933) (lf 3211625)) (node (node (lf 810733705035423890) (lf 891790796242960398) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 96718788214909369626001440) (lf 129749620506674) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 974965) (lf 963859940924637212)) (node (node (lf 104464276209806) (lf 909808494092828692) (lf 104464276209806) (lf 104464276209806)) (node (lf 1053955576194228418) (lf 1071986461471785068) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3219847) (lf 918844288233209928)) (node (node (lf 104465417232526) (lf 7453367395972985421850) (lf 104465417232526) (lf 104465417232526)) (lf 14295802005) (lf 3195179) (lf 111059332120650))) (node (node (node (lf 112711552868493) (lf 909804095509184524) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 137447141163050) (lf 34638576115755) (lf 34638576115755)) (lf 16040960235) (lf 3424633)) (node (node (lf 819742003801809042) (lf 1044913185855520782) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1459212463857270853) (lf 137447141703730) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 68727597867093) (lf 927833893154439208)) (node (node (lf 1324083581899038726) (lf 882787994900512790) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 13758980237) (lf 3178765) (lf 1117009266760155220)) (node (node (lf 16174686383) (lf 9224434971037418749978) (lf 16174686383) (lf 16174686383)) (lf 5973401673) (lf 3408193) (lf 9224065665972369047560))))) (node (node (node (node (node (lf 90119) (lf 74774575628296) (lf 90119) (lf 90119)) (node (lf 16174686377) (lf 7784939556) (lf 16174686377) (lf 16174686377)) (lf 5973286937) (lf 3547567)) (node (node (lf 1171471) (lf 1125976880844193804) (lf 1171471) (lf 1171471)) (node (lf 67623924949019) (lf 107759924707370) (lf 67623924949019) (lf 67623924949019)) (lf 16846250187) (lf 3219847)) (node (node (lf 13745439023113) (lf 675621311321653268) (lf 13745439023113) (lf 13745439023113)) (node (lf 954875284611965122) (lf 8707773037675025088580) (lf 954875284611965122) (lf 954875284611965122)) (lf 8121147447) (lf 810742501865848876)) (node (node (lf 31338833174565) (lf 1062931982679687190) (lf 31338833174565) (lf 31338833174565)) (lf 15906480269) (lf 3244303) (lf 1135026963804553306))) (node (node (node (lf 2617319431) (lf 882780301540491272) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 909834881834975268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1794253) (lf 3260747)) (node (node (lf 82209907356971112272592904) (lf 8707773006888699510796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107765) (lf 1071984262045827114) (lf 8389107765) (lf 8389107765)) (lf 1957999) (lf 918823943845543952)) (node (node (lf 10404224882845128286218) (lf 81371645378580) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1646665) (lf 909835984165224518) (lf 1646665) (lf 1646665)) (lf 69827377979483) (lf 1135002774548742190)) (node (node (lf 1342104577880973322) (lf 8781695096670051434518) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 131405532684431) (lf 3522841) (lf 9298276000423524368428))) (node (node (node (lf 110512261243017) (lf 666609713483513868) (lf 110512261243017) (lf 110512261243017)) (node (lf 104465954168982) (lf 7784972326) (lf 104465954168982) (lf 104465954168982)) (lf 8523603999) (lf 3359067)) (node (node (lf 46732801155093) (lf 693632411296284686) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 1071965570347876402) (lf 4228309039) (lf 4228309039)) (lf 111225898279995991999184976) (lf 734173611149213724)) (node (node (lf 10537361549) (lf 1062930883168059412) (lf 10537361549) (lf 10537361549)) (node (lf 1044945627757707400) (lf 1107996566927343690) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 115457138711704186634616894) (lf 1135007172595253302)) (node (node (lf 129754989961356) (lf 1062934181702877210) (lf 129754989961356) (lf 129754989961356)) (lf 1522266157846528083) (lf 3326245) (lf 7784972321))) (node (node (node (lf 42333143932939) (lf 76969169682444) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416639145) (lf 1071984262045827110) (lf 12416639145) (lf 12416639145)) (lf 1621361844068098088) (lf 3309933)) (node (node (lf 1237015) (lf 1071934784022134798) (lf 1237015) (lf 1237015)) (node (lf 1548465) (lf 1062977062656868402) (lf 1548465) (lf 1548465)) (lf 974931) (lf 774708756708950046)) (node (node (lf 29140078370853) (lf 81371645755412) (lf 29140078370853) (lf 29140078370853)) (lf 59928551710789) (lf 3318163) (lf 927853684363739212)) (node (node (lf 3288719401) (lf 7453376403172240179226) (lf 3288719401) (lf 3288719401)) (lf 47834326425623) (lf 3457327) (lf 639585917232857096)))) (node (node (node (node (lf 13020446866) (lf 1044909887320309768) (lf 13020446866) (lf 13020446866)) (node (lf 3959873587) (lf 5503270948) (lf 3959873587) (lf 3959873587)) (lf 52232909840411) (lf 3260741)) (node (node (lf 81605370651179753903570950) (lf 76971317280780) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 138001528610971) (lf 108859436351530) (lf 138001528610971) (lf 138001528610971)) (lf 62129722466349) (lf 3441021)) (node (node (lf 84122774184073) (lf 7231817312605183361044) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 1062957271447388228) (lf 1630279) (lf 1630279)) (lf 139654621749462) (lf 918841537910636588)) (node (node (lf 57727112224777) (lf 1125982378402398230) (lf 57727112224777) (lf 57727112224777)) (lf 44535523139599) (lf 3457297) (lf 8855193843688383250456))) (node (node (node (lf 4764852231) (lf 1071931485487513608) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 108859436351524) (lf 1499191) (lf 1499191)) (lf 2072789) (lf 3457357)) (node (node (lf 79724190736521) (lf 76973599244300) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 891820483057057842) (lf 12685107381) (lf 12685107381)) (lf 13503584177088541343790) (lf 1134996725959720976)) (node (node (lf 837756402579759250) (lf 81369363693588) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 40136939708425) (lf 1126008766681727046) (lf 40136939708425) (lf 40136939708425)) (lf 140204713140411) (lf 918833290969448500)) (node (node (lf 24741897609229) (lf 909811792090529818) (lf 24741897609229) (lf 24741897609229)) (lf 1071970524325265550) (lf 3375389) (lf 76974471659532))) (node (node (node (lf 109962438312073) (lf 666609716167868428) (lf 109962438312073) (lf 109962438312073)) (node (lf 1515577) (lf 129749620244518) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3408225)) (node (node (lf 10182981059645553156100) (lf 78068681359374) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819325111) (lf 1044946171204288562) (lf 12819325111) (lf 12819325111)) (lf 111225898279994892218925104) (lf 810737553593761820)) (node (node (lf 1302559) (lf 1125981278890770452) (lf 1302559) (lf 1302559)) (node (lf 43435877294091) (lf 129750157590610) (lf 43435877294091) (lf 43435877294091)) (lf 140204243271870) (lf 963872585778118714)) (node (node (lf 25841409253391) (lf 909811792090644506) (lf 25841409253391) (lf 25841409253391)) (lf 46734814781461) (lf 3260711) (lf 130850541649970))) (node (node (node (lf 42334217707533) (lf 1062926485121433612) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622745) (lf 111055640870954) (lf 12416622745) (lf 12416622745)) (lf 128108474212521) (lf 3309935)) (node (node (lf 10256777031044749778950) (lf 882783597793673230) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1630403) (lf 1071986461069115442) (lf 1630403) (lf 1630403)) (lf 679987) (lf 918823944785068062)) (node (node (lf 1315079681179164676) (lf 1125981278891311124) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 59928820162573) (lf 3482023) (lf 1080976071694614604)) (node (node (lf 7583703085) (lf 909811794909413402) (lf 7583703085) (lf 7583703085)) (lf 103367511432038939215052822) (lf 3391797) (lf 666607517144612872)))) (node (node (node (node (lf 1409392645) (lf 909801896485994504) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 107756703334436) (lf 29140480991253) (lf 29140480991253)) (lf 67626072629275) (lf 3211591)) (node (node (lf 113810124972175) (lf 76973598982156) (lf 113810124972175) (lf 113810124972175)) (node (lf 137451705688218) (lf 1071967769371164714) (lf 137451705688218) (lf 137451705688218)) (lf 1639371844329504812) (lf 3383707)) (node (node (lf 101165338640532) (lf 9224065672569438814228) (lf 101165338640532) (lf 101165338640532)) (node (lf 47834057990151) (lf 1126007667170099268) (lf 47834057990151) (lf 47834057990151)) (lf 113643749955258445950943288) (lf 1080958479508570156)) (node (node (lf 127555698294953) (lf 909809593604456470) (lf 127555698294953) (lf 127555698294953)) (lf 52232104534031) (lf 3326229) (lf 8855364983772758523934))) (node (node (node (lf 1122313) (lf 8781695088973470040072) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 1126010965704917028) (lf 30239992635415) (lf 30239992635415)) (lf 2072733) (lf 3195219)) (node (node (lf 96766755176584) (lf 1125976880844800012) (lf 96766755176584) (lf 96766755176584)) (node (lf 12685058205) (lf 1062957271447273522) (lf 12685058205) (lf 12685058205)) (lf 132507191861423) (lf 837759151089598488)) (node (node (lf 1286173) (lf 81369363726356) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485877768) (lf 1062960569982271562) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1144052309766652090) (lf 981883685752750132)) (node (node (lf 59927477723173) (lf 1125984577425539098) (lf 59927477723173) (lf 59927477723173)) (lf 7583965261) (lf 3490077) (lf 882786895388745748))) (node (node (node (lf 1812062219) (lf 7453160222693544607756) (lf 1812062219) (lf 1812062219)) (node (lf 8120639543) (lf 107757643005990) (lf 8120639543) (lf 8120639543)) (lf 128658162860194) (lf 3514795)) (node (node (lf 117108525670547) (lf 1044913185855193102) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292319) (lf 1107996566926999602) (lf 12819292319) (lf 12819292319)) (lf 132507124990128) (lf 918823944650850332)) (node (node (lf 87421577519247) (lf 882786898610257940) (lf 87421577519247) (lf 87421577519247)) (node (lf 1486237360156401674) (lf 137447141703762) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1056881) (lf 1135009371618508858)) (node (node (lf 61027123585063) (lf 1071941381091901466) (lf 61027123585063) (lf 61027123585063)) (lf 64327135043605) (lf 3424553) (lf 107757643005985))) (node (node (node (lf 81000834017446539126980612) (lf 76973598883852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622809) (lf 130849266090026) (lf 16711622809) (lf 16711622809)) (lf 136904835670185) (lf 3482023)) (node (node (lf 100615985504407) (lf 891790799330131982) (lf 100615985504407) (lf 100615985504407)) (node (lf 42336097181701) (lf 130849669234738) (lf 42336097181701) (lf 42336097181701)) (lf 8389566549) (lf 837761900606865448)) (node (node (lf 30239321546759) (lf 82466727837718) (lf 30239321546759) (lf 30239321546759)) (lf 13758980293) (lf 3211529) (lf 1135020366734786638)) (node (node (lf 11879702701) (lf 1125984577425915930) (lf 11879702701) (lf 11879702701)) (lf 16510541974) (lf 3359035) (lf 7453160220494521352200)))) (node (node (node (node (lf 4630683653) (lf 1071931485487251464) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 129749620244516) (lf 64325255864357) (lf 64325255864357)) (lf 14698504347) (lf 3424585)) (node (node (lf 113261375783055) (lf 8707745985290935238668) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124061) (lf 130849266352170) (lf 4094124061) (lf 4094124061)) (lf 9298240007368016167116) (lf 774708755769425936)) (node (node (lf 50029859676187) (lf 891794094777729044) (lf 50029859676187) (lf 50029859676187)) (node (lf 118211393167559) (lf 1071964471239229508) (lf 118211393167559) (lf 118211393167559)) (lf 136905775456441) (lf 810743601377476654)) (node (node (lf 25841543503883) (lf 1071939182068908054) (lf 25841543503883) (lf 25841543503883)) (lf 100949364644900102929465358) (lf 3375385) (lf 7822338316140471222316))) (node (node (node (lf 79791760605869319544422404) (lf 8707502790911056789516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65424633159703) (lf 129750157590564) (lf 65424633159703) (lf 65424633159703)) (lf 6376087583) (lf 3391829)) (node (node (lf 84672462880915) (lf 666610817961197582) (lf 84672462880915) (lf 84672462880915)) (node (lf 1564735) (lf 909835981346619442) (lf 1564735) (lf 1564735)) (lf 1080995317913600174) (lf 954852741401444376)) (node (node (lf 10478020867438799962124) (lf 891794094777843732) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 128106595147913) (lf 1126010965704982602) (lf 128106595147913) (lf 128106595147913)) (lf 14020102025498824900668) (lf 1144013272338382900)) (node (node (lf 130304812884109) (lf 84670180278298) (lf 130304812884109) (lf 130304812884109)) (lf 50033618231379) (lf 3195173) (lf 84671052791834))) (node (node (node (lf 5033385995) (lf 7231817308207136849932) (lf 5033385995) (lf 5033385995)) (node (lf 3825541145) (lf 111058459639846) (lf 3825541145) (lf 3825541145)) (lf 129757943210180) (lf 3309929)) (node (node (lf 954848893111279762) (lf 909805195020877838) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564861) (lf 130849266352178) (lf 1564861) (lf 1564861)) (lf 1007733) (lf 981874339434151964)) (node (node (lf 270367) (lf 909808496374530068) (lf 270367) (lf 270367)) (node (lf 1053962173263995074) (lf 1126029657402933356) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3227907) (lf 954873083104755784)) (node (node (lf 130854635831471) (lf 882790194863439898) (lf 130854635831471) (lf 130854635831471)) (lf 14295793812) (lf 3244331) (lf 7785300001))) (node (node (node (lf 94568470151309) (lf 76971317215244) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638576050203) (lf 909834881834975274) (lf 34638576050203) (lf 34638576050203)) (lf 16846266603) (lf 3449251)) (node (node (lf 963857191877664914) (lf 78073110872078) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1459208065542299652) (lf 1126035154961088562) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 68727597867061) (lf 954855490918711336)) (node (node (lf 1324087979945549830) (lf 891795194289471510) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 130305886871693) (lf 3244301) (lf 1135023665269669972)) (node (node (lf 11879686313) (lf 9224443978236673507354) (lf 11879686313) (lf 11879686313)) (lf 5973385289) (lf 3440961) (lf 74770146426888))))) (node (node (node (node (node (lf 141837671120900) (lf 74770146476040) (lf 141837671120900) (lf 141837671120900)) (node (lf 16174686353) (lf 3355787300) (lf 16174686353) (lf 16174686353)) (lf 8120901657) (lf 3178821)) (node (node (lf 25840603766799) (lf 882782497342373900) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924883483) (lf 909835981346619434) (lf 67623924883483) (lf 67623924883483)) (lf 1941613) (lf 3375485)) (node (node (lf 84628054252200188107210772) (lf 675621313469136916) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1026932878649893058) (lf 909834884653596740) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 69826975031351) (lf 837764099630121004)) (node (node (lf 22542605918217) (lf 1071939182068645910) (lf 22542605918217) (lf 22542605918217)) (lf 1062962225558880396) (lf 3293455) (lf 1135039058432458864))) (node (node (node (lf 4764803079) (lf 909801897023062024) (lf 4764803079) (lf 4764803079)) (node (lf 12617973941) (lf 107757643005988) (lf 12617973941) (lf 12617973941)) (lf 2072795) (lf 3293515)) (node (node (lf 82209907429036952849072140) (lf 909804098328018956) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 127551134302250) (lf 4094009373) (lf 4094009373)) (lf 62129856700463) (lf 954852740864573456)) (node (node (lf 10404368998033204142090) (lf 1125981278890655764) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 44535120453701) (lf 9224281872839343685702) (lf 44535120453701) (lf 44535120453701)) (lf 8389615675) (lf 819754099167117364)) (node (node (lf 1417261) (lf 84665214205978) (lf 1417261) (lf 1417261)) (lf 130855776895174) (lf 3244315) (lf 74770146402312))) (node (node (node (lf 92369178460297) (lf 666609714020384780) (lf 92369178460297) (lf 92369178460297)) (node (lf 135252682408119) (lf 107756703334438) (lf 135252682408119) (lf 135252682408119)) (lf 729169) (lf 3391835)) (node (node (lf 46732801187861) (lf 693632413443768334) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 108859436351538) (lf 4228309023) (lf 4228309023)) (lf 111225898279995991999184944) (lf 756694358065217564)) (node (node (lf 10537312397) (lf 1071938082557018132) (lf 10537312397) (lf 10537312397)) (node (lf 127556839309448) (lf 1126010965705261130) (lf 127556839309448) (lf 127556839309448)) (lf 140204578889967) (lf 918836589504331834)) (node (node (lf 1433647) (lf 84670180311066) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 3162407) (lf 5503336481))) (node (node (node (lf 42334217674763) (lf 882782497342259212) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416639129) (lf 129750157590566) (lf 12416639129) (lf 12416639129)) (lf 1621357445551554600) (lf 3342701)) (node (node (lf 30238650343447) (lf 78073110609934) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515697) (lf 1071984262045827122) (lf 1515697) (lf 1515697)) (lf 974899) (lf 810737553727979550)) (node (node (lf 24741763391493) (lf 1044916485195890708) (lf 24741763391493) (lf 24741763391493)) (lf 42336231399437) (lf 3326211) (lf 954875282128011340)) (node (node (lf 7583703087) (lf 891797394118197274) (lf 7583703087) (lf 7583703087)) (lf 52232641372183) (lf 3195187) (lf 639585919380340744)))) (node (node (node (node (lf 1409359877) (lf 74774575661064) (lf 1409359877) (lf 1409359877)) (node (lf 1378133375436881971) (lf 129749620178980) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 67626072694859) (lf 3293509)) (node (node (lf 81605370723237347941498886) (lf 1044912086343630860) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 104466222637210) (lf 111056177938474) (lf 104466222637210) (lf 104466222637210)) (lf 68726792233005) (lf 3473789)) (node (node (lf 101715094462613) (lf 693635711978651668) (lf 101715094462613) (lf 101715094462613)) (node (lf 47834058006599) (lf 1071964470836346948) (lf 47834058006599) (lf 47834058006599)) (lf 139654621749430) (lf 927836092177694764)) (node (node (lf 89464347826477860678582280) (lf 882787995840184342) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 52232104534087) (lf 3178773) (lf 7822194192156302082076))) (node (node (node (lf 2617434119) (lf 74774575988744) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796967) (lf 111056177938468) (lf 31339772796967) (lf 31339772796967)) (lf 1745053) (lf 3359055)) (node (node (lf 97316510998665) (lf 1044912087149379596) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107373) (lf 909834881834975282) (lf 12685107373) (lf 12685107373)) (lf 1648386740299874350) (lf 734172511369134104)) (node (node (lf 981871590655615122) (lf 81371645394964) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 57729796874311) (lf 8781695123058330501190) (lf 57729796874311) (lf 57729796874311)) (lf 1144052860663447770) (lf 927840490224205876)) (node (node (lf 59926403964965) (lf 84667898560538) (lf 59926403964965) (lf 59926403964965)) (lf 5436465229) (lf 3391773) (lf 78068681285646))) (node (node (node (lf 1812045835) (lf 8707529812508821061644) (lf 1812045835) (lf 1812045835)) (node (lf 3825655861) (lf 130849266090022) (lf 3825655861) (lf 3825655861)) (lf 1876131) (lf 3440993)) (node (node (lf 86321931657363) (lf 882783596853936142) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819325103) (lf 1062960569982206002) (lf 12819325103) (lf 12819325103)) (lf 132507192107241) (lf 819744752848519196)) (node (node (lf 17044242358287) (lf 7453367392674450538516) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081278475) (lf 1108015258624950354) (lf 50033081278475) (lf 50033081278475)) (lf 1056895) (lf 981886984287633466)) (node (node (lf 61026049810471) (lf 84667898675226) (lf 61026049810471) (lf 61026049810471)) (lf 64327135158293) (lf 3309863) (lf 7785037857))) (node (node (node (lf 42333143932933) (lf 76973598867468) (lf 42333143932933) (lf 42333143932933)) (node (lf 16711622837) (lf 5503336490) (lf 16711622837) (lf 16711622837)) (lf 136905372803273) (lf 3342703)) (node (node (lf 10256777044238889312262) (lf 8707745986390446866446) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1663171) (lf 129750157590578) (lf 1663171) (lf 1663171)) (lf 8389599349) (lf 981874339568369694)) (node (node (lf 1315079681447600132) (lf 693636809342795798) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 59928551661581) (lf 3514795) (lf 1117004868713644108)) (node (node (lf 3288670225) (lf 9224281848650087874586) (lf 3288670225) (lf 3288670225)) (lf 135804116066455) (lf 3359031) (lf 8559955857719852957704)))) (node (node (node (node (lf 2483134469) (lf 74772294025224) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 108856349179940) (lf 64324987412517) (lf 64324987412517)) (lf 12765696389844703002650) (lf 3227975)) (node (node (lf 113811198713999) (lf 1107962482066341900) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548349) (lf 111058459639850) (lf 1548349) (lf 1548349)) (lf 1639378441399271468) (lf 3473791)) (node (node (lf 101165338624136) (lf 81366679322644) (lf 101165338624136) (lf 101165338624136)) (node (lf 1468216364308684806) (lf 8781695121958818873412) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 113643749955258445950812216) (lf 1116987276527599660)) (node (node (lf 127555161366664) (lf 8560199059796312801302) (lf 127555161366664) (lf 127555161366664)) (lf 61028197556239) (lf 3211543) (lf 7822230229749414133804))) (node (node (node (lf 40134925950983) (lf 1044909888126124040) (lf 40134925950983) (lf 40134925950983)) (node (lf 65424633258023) (lf 129749620506660) (lf 65424633258023) (lf 65424633258023)) (lf 1135026967093543068) (lf 3227987)) (node (node (lf 10134659219) (lf 666610812995141646) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 1071964470836232242) (lf 16980091061) (lf 16980091061)) (lf 140203773255855) (lf 878304192119652376)) (node (node (lf 15944730714125) (lf 1062930883167993876) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135754527527676485861384) (lf 1071967769371230282) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727732084845) (lf 1080962877555081268)) (node (node (lf 59926403915789) (lf 84665751093274) (lf 59926403915789) (lf 59926403915789)) (lf 5436448785) (lf 3522845) (lf 81369363652628))) (node (node (node (lf 2885804043) (lf 693631310845132812) (lf 2885804043) (lf 2885804043)) (node (lf 3825639465) (lf 1062957271447273510) (lf 3825639465) (lf 3825639465)) (lf 15906709733) (lf 3539297)) (node (node (lf 99516339658901) (lf 1071934784022069262) (lf 99516339658901) (lf 99516339658901)) (node (lf 17114325175) (lf 1126010965704917042) (lf 17114325175) (lf 17114325175)) (lf 132507124957360) (lf 927831143905607708)) (node (node (lf 87421510402190) (lf 891794095583313940) (lf 87421510402190) (lf 87421510402190)) (node (lf 1486237360290619402) (lf 1126035154961088594) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3162371) (lf 1144016570873266234)) (node (node (lf 61026049777679) (lf 84670180376602) (lf 61026049777679) (lf 61026049777679)) (lf 12544308436063486623764) (lf 3457321) (lf 107759924707361))) (node (node (node (lf 81000834017453136196747268) (lf 76969169731596) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1531963) (lf 7785037866) (lf 1531963) (lf 1531963)) (lf 1117024664621449416) (lf 3252619)) (node (node (lf 118208171548823) (lf 909805195557945358) (lf 118208171548823) (lf 118208171548823)) (node (lf 46734143692805) (lf 1126030756914511922) (lf 46734143692805) (lf 46734143692805)) (lf 8389566517) (lf 900827139132686376)) (node (node (lf 30239724199943) (lf 82466727870486) (lf 30239724199943) (lf 30239724199943)) (lf 112713566560397) (lf 3293449) (lf 981901277938794580)) (node (node (lf 11879702697) (lf 9224416956638909235226) (lf 11879702697) (lf 11879702697)) (lf 135254360244374) (lf 3350935) (lf 675614716399370248)))) (node (node (node (node (lf 4630814725) (lf 74774575726600) (lf 4630814725) (lf 4630814725)) (node (lf 33538661720085) (lf 130849266090020) (lf 33538661720085) (lf 33538661720085)) (lf 16846119067) (lf 3162443)) (node (node (lf 113261375897743) (lf 882782500563746828) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107771) (lf 7785300010) (lf 8389107771) (lf 8389107771)) (lf 9298240007368016167084) (lf 810737552788455440)) (node (node (lf 50029725442059) (lf 909808493555646484) (lf 50029725442059) (lf 50029725442059)) (node (lf 113263121064130) (lf 1126007667170377796) (lf 113263121064130) (lf 113263121064130)) (lf 16712122552) (lf 837765199141748782)) (node (node (lf 10994520702001000833034) (lf 82471157383190) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 131405532717255) (lf 3408153) (lf 9150539918246993887276))) (node (node (node (lf 92919001391241) (lf 639588120685297676) (lf 92919001391241) (lf 92919001391241)) (node (lf 93696104730989123407855654) (lf 137447141703716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6376054863) (lf 3539285)) (node (node (lf 1220629) (lf 675618012249899022) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 108857154650162) (lf 4228341815) (lf 4228341815)) (lf 1144045712696787118) (lf 981874339165716504)) (node (node (lf 10478020867438799912972) (lf 909808493555761172) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 128106595131529) (lf 8707908148962381332554) (lf 128106595131529) (lf 128106595131529)) (lf 16980599021) (lf 837769597188259894)) (node (node (lf 103365905588364) (lf 1125984577425555482) (lf 103365905588364) (lf 103365905588364)) (lf 5839167571) (lf 3227941) (lf 1125984577425514522))) (node (node (node (lf 5033517067) (lf 693631313932140556) (lf 5033517067) (lf 5033517067)) (node (lf 8120639529) (lf 1126010965704917030) (lf 8120639529) (lf 8120639529)) (lf 1908841) (lf 3342697)) (node (node (lf 954862087250813074) (lf 78070828908558) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564857) (lf 7785300018) (lf 1564857) (lf 1564857)) (lf 958547) (lf 1080953531236483100)) (node (node (lf 270365) (lf 1044916484390404116) (lf 270365) (lf 270365)) (lf 1053962173398212802) (lf 3252619) (lf 981894680869027912)) (node (node (lf 130853696299150) (lf 8707745992987516633114) (lf 130853696299150) (lf 130853696299150)) (lf 1761367) (lf 3309867) (lf 8657993810))) (node (node (node (lf 112160656195725) (lf 1044912086343565324) (lf 112160656195725) (lf 112160656195725)) (node (lf 67624193450027) (lf 107757643005994) (lf 67624193450027) (lf 67624193450027)) (lf 15906726091) (lf 3473785)) (node (node (lf 963870386017198226) (lf 8781695092272004923406) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1459212463588810756) (lf 891820483862380612) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 66528305913909) (lf 981877088682983464)) (node (node (lf 1324087980348203014) (lf 909809593067388950) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 15906480325) (lf 3293453) (lf 981902377450422358)) (node (node (lf 11879686289) (lf 1125984577426194458) (lf 11879686289) (lf 11879686289)) (lf 8120901717) (lf 3473729) (lf 74774575611912))))))
set_option maxRecDepth 524288 in
private def p22731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x302228dc5530a3514662a985188a2b154c28a413d82be04f209dc15f027504fe0af813e8a8b153c2a240a382c6028a052c1630149145e2a985168157058c05544c78aaa131a262c555098913362aa84cc82170584085410782c2041a084c161021114e62a885388a7b154429e453b8aa214ea264c555099116de30285b68b7319542dc45678bee159a2cac5f70b2916062fb85808af317dc2bc45ab8c9216aa2cdc6490b35164e32485928aff19242bf45778c9215da316c6750c59179633a85e48bc719d42f146438cfa190a30ec67d0c39191e34586468c571a2c31546458d2a19122d4c66b0b51164633585908caf19dc331457d8cee15f2328c6850cb515d634285748c9f1a0c32c44498cae1122326c6510891180632784488bff193422442db8c020b6a2abc5ff05b5001e2ab80068acf159c00345598ab2001a054c1630151054e0ae815297f70a9461a40a782c6029a5f9c555181519ee1758bfa8c070bac5f945fd84d62fb2183c2eb060d0d6e177835a860b0bac182430b85d60c2a190c2ed06410c7e176831e86bf0bbc1af435985de0d621aec2ef06b917e61758c168bab063c16d85fd0cfa17522fac2db089219ec301428985b60a242fa85f898cb0b6c302860296af055404d4afd815a0202099c0bb02aa04ca271c00102d507860f084e315fa13b45ab44e389d213ac57041e189ca139c2718ae283bf077c17081e0973701545cd4c6396de16f22e8c0330ba12e260168b8898c32e141ab45618ac2001a607cc0f062d317e00f82fe97b32f640bf45878c92161a60ac01f1829317600f830098b706bc0d14c5996ce182262bc17f0ac7001c2b185ce98ab005c0b54c5387ca00c46274c51817605540804c4f8636185600386150d0a1562626c155013d19a6342866898970e241ab4c4987be0c6a5c8c05f1721311e1b481b1178d311619582fc978f2f1c0d14b9b829e00a42c2c091000e2e6c2c2425d82be030c12e810a988707fc05841e783ce1322620c2ab0a75305e22c8c1681f303e461fc267022930f617983b306e530ee0af829d024204ea61cc16300d604fa61bc15f054e01a409f4c358aa2140429e4c33842e088c49e4c318396132a2e8c5d102f916be2d782fe985f0ddc03f40a783e60eec0534c2d9812309c29e4c2b85da0cec1834c29855614f409d8c278d2216d632a85b497972f2c2664c25855614e460385169847096c0af84070182041a2ebc6750bad167e0b0859e98430b6c08485fd0b4319f42d04bff97fe0b6a2f7c6950bdd10f60af811d087a2fd65fa813c983f1a042d1c6550b4530760f384cc983702e40064c09855604fa2c6c4fd181115b62b6858c8b3f042c2cf813e9833183c17e4c17867e0c1a60ac3010c1f183c0b64c1385fa16be307816a8b3f16bc345859e8ce715b43394c1181760032607c2ff181b181c3094c0b83e60eec2664c09854a14f2603c6790d131a2c344463d89f60ffc28d83d70c7a19e2602c2fb003e18445d7816e977f2f040be460f8b861716324860e8b4b007c2e28bbf060115c62b885a4980701641a94bb78076171c2b9c6830ae517462e88bb706312dc61118b70980311c42904bff8ad617f25fecbf5027d194e329844887b3112432983d897f7108c212830a8bf717ec16d4bf9898612aa5fbc4ed12150c2617583088cf715c432b456b8ad619ea5fac4490b5e1a2c326413997ce04e2329c64d0c7b1a2c31e456f8ade194c22445978d0a165a51aca3b082228d2191c2ed064517b634585ec8b4f19dc2d34bf388b20c2223ac4750a412fc623e845b08a92fbe23e845708a92fb6159822697d711f422a4be987260c5a5f3c5b505b615bc3004be5948229162708a44859b0b341474be385da00325c8c3531722068a5f0c39315fd160e2c186850c412f7e31186368c2f2f5430b4bdd85d600325edcb670c412f3e1558bce97b302445ebc5cb17ab19dc2c24bd38a8e144a2fac6950be92f462408454979f154416d813f0bf62f3634585ae899715542658bcb85b619cc33a85fe979315442aa84928c97112432286950c95190634a86408c5f1a5431746618d0619825e3cb91172d2f165cc85da8b3319ac2cc46198c9218625cecb9d06ad15762ae80069787015c0e681a4978316ec2e345e1829a04aa2b4c5690bc12efe2b48610977b177c2b2c0070ac715942b14bbb8ad217425dcc5d106362ede2b4861a976b1a142c14bb38c3219242e74bb18c2a1a1431a46238cee188a2eec01f02dd157e2ee816b0abe16fa5d7c5690b892eb6177837706152eae0b785bb0bb118ce303863296eb001c5ba816e8b1f1a0c2c74ba9809e04dc09446398cd618e25d3c03302f92e960e781a0974700ac0eb817e974304dc00a80cc8b771a0c2dd457b8d0615ea2f4c66b0bd12e7e1aa8b9d800e188c5cdc6770ab92e665b3817a972f017c1aa4b95803e05aa5c9c62706ad2dfe5bf82fc9723177c313c6490c4d2e3e1b28354971b01741ab4b8b87222e261ab8b8786362e165b7862097070d545c0c30116ff187c303c6830c0d2df600e830096f702b404e4b7982da2dde0038b758b761a0c2ab4b7386ca0c025b8c01b02dd17260bf8b690349156e2ad85c902fd2dbe342861496db19dc2ee4b6b839e2d940bf8b698bb62d9e34285c896cb016c0e781a496c70e441ab4b61806605fa5afc3df0789) (q (ReplayFast.packedGroup 6 0xd6a6cac1cf19c9364e211842b06b9364602e85669b1f0cac63f4d8d820600f26c5c33d06412e7e208805d173d362602e868298b3316417f4d87861e0d5a6c2c1890656183a6c1c35d06c231726c0c32d030e183a6bfc389038e12fa6bec42506bd35ee227844d0019357e1b0835c9abb03345b88135034e020a6a1c361064a322a342c0590d09089614f82248baf15542eb426182c20982335c1630cd5005600a8d429a6b016469a4ce780ae339a666c02f19992fce0b18bf29aaf0ec46ab4d39803e34e25c3c059170d196615586589a1f005c6af465580623572154c2a91a1d06662a88654832f066417381968973120425c4d0588f63412685c2671a1535e6019817a980309cc6004d7784ea14826bac01306660bfa6b9c271022935c61958cf498430b8417382448bdf07d40ed459d8bde16725f9c29b03d631925e5c3ef064109862038261184119ae0f983bb1795175e1dd866b17e506462ab85d7032135be23d84cf097535161d18d449adb11fc1be835c9ad7069c03e4d69977a33126b3c5470a3d31a6634851a8c87121422a46018bde09021f5c6010c860faa6b2c56d0aad358e6a780330c360c5a6b0cd61124a0f345154d6187960f3c48d4d5f835a05aa63ac05718e935760b0815d07ca03b2656c15f02ba32b26adc1d10955356600b801f06e5355e1fd843f0891355613785209aa701542b34d5180b6159a6a7c0330acd160e1cb81d70b052eae5d581a281d700040a780ea9a9b0aec0fa81be99cf339c0d2464b80be192a623c051188d352e19d83209a4b004c6924d498c520d5a6a3c1c30e153516241835e9a8706b45d0816f176316442e04005800a2ec26a0c1b718a92ec618d8bb1078912e62a384b881370e8404d4d3f978205aa69ec32d1827061c6094d3b855614e269cc6070b760bfc062816c9a6f0cb467c41c5867a0c7a0e1c1c305ca071269ac02d0726313a699c2eb05da0d021d4c2ed05de0ea2698c3a106b534be24183a306b534b62ca86109a5734ac696839707362af2696cad107262b12695c8e511b60e4446e409783f2025c05841fb83f6127a694c4bf03f61362693c4c30929334666885388af315e43084d25865a0bf2691c105007934861cb835684d309a4290458386ae160c0484d1f83fa0abc1744d1d87aa0bfa18ec31d0751346e02b85669a330cac23383171a2f186432e4d1588960e046154d138a8e1432688c365199d16be00f85ae999b08d4666447584e611d2687c071091e343609e8c270a75342e07a81148a17096c27e851685af0b5c28585489a1309d408b45ed840e02d2112c5ed0d12089414285389a0f0fbc1914d05899e12f2059c08300fe07fc0594c1d899e128214ac029176a165c0488c1d01e10a4e1418287121508ae14982dd052908a611582e30451340e204838906bd34061b085f387120d6a2dcc5b90be5183e00f860f05fd33fe056804899fb04f4053856d0b6533ee1ef822d0ba133e61f4823d0ba133de0d783651825338600d8ce084bf097c28d4cf5803e0bf2679c45f08b92f1e02f8bc699e305040414cef80ae023a676c21119d7050405c80e099d3195c24a4ce7990e024234cc37706b511b6023846d00910b262b782c90d3215125fac15f054e01c45fa4ce5831205ea671c36119093386111816c99bf181c2ec4c13803e304a642c05f1909337623d8454990b32141a94cdb829e024266cc1891945335e0eb802b02f5335602a856499a716ec5ca4cd18d1217fa5c9cb930bbd333e02f8352999b158c0be4ccb8af2186a664c5c309f205ba663c47f06fa0d6a662c0510341330e6068316998311ec25c4cbf808a09c408b4cbd8c2a0c5a65dc32508f132e664081a0996f0e441a94cb58722313a659c6890bf532c65de81a2995f00a464c4cad8ac216a40934cab977a0682654c36906ca221a653c3cb125d192e003860716e5105e3258416994b13042334685805a1a12651c02f02f931be0128c6e9943188c1aa4c7b803a31ec5be4c9f864a0f7c1904c85990a18a264ec5690cdd326e00980230ab932662ae8c8b0c4630d264bcb7702d531ae63585328d0b0e4c342424b96da068a124c24b05be0922342c685062d325603f81f505720702649c45906720c1a648cc7b060130d61928c34991f03040854c8d94aa07344764c8b98f60bf2644c4c308cd321e2c385de8c070cfc30145818b0218425bfc32306420e241928b7f06a532162b481a0984b061c6124c8383a20682640c353094e1252605c011181505fe0e6802b02fd31fe019831898fb0bac22c845498f7181c0034c7996da068263bc1af02dd31d60e681a098e70cc418c4b87805a0e4c5c3835298e300842b24c6f801e159a636c28b051a0ba2635c277034531a633c86890a71319e1c0830a989706bc6144c4180620c6261ac68b063d2df61b283cd16f930b60c0816a98530634612c01102d530761ef8c1787120c8a605c0230ac9302618f832505f92ff60e381a0979f0f1c18244c98ce6132234ac10d01b91a2e1c483528d0b0d4c1928361060d1a0e2ac8b6f063119f605c8141026119de1b483528ceb12fc2048c4a8cd719cc326466382be2ff209cc15f0271196e2a88c248cb3057c616465582be30a231ec5510c7919260af8bce84bb100412e41e78aaa079a302c551188116362a9858c8bef155460e454f82be) (ReplayFast.packedGroup 6 0x360c5854c5b86fa0e6471d4c0595de28840d78c7514a10df662d83991ada331c62d8399001600241be8c1b016e29bc4e789810062354430883991616375c1b08d25102d0df66638c5b0732375c5858a6f15be286c4a0881706c20df411183d5065a301456d4cc798b60e646638d6d803e286a663cc5b0732002c0048cc7183635b453789cf1436177c7138ad908ae2b6c0d78c751495331e1cc8c5b15be00b42258a6f1a36392c22f8cc71b822482725c0570aca170c56c8a1b1282115c5b88e49835e2b6a2f9c05b089635442f94e4788420d7262dcc5b16160df41b08dd70732138451c8a9f105e2d3400f8027065a3494645861100b62ebc722c9f3185e35ae05c8964811735ac0454c5b8732002c0048e45183602dc2708c5a9adb00b466a856500ae270a62dc02d14722a7c4f9899f003e015c1408cd5029e15742ef85a7025610246b68c5b169939161cc84e1005a112c51c8a9f12ca38f410a80571a362dd40d78b4d08ae390e6e08b4a9c83006c49d4e3f92aa006c5154d6b814204d46b54e3d803e00744924e3b89c22c426fecdfd162138e627089ce9c6f32442b085c306c216446ae4e3596aa2b7c26e8ae296ab13842758b549c6713844b24e31803608540b64e2f835e016c1408baa9bab00446ea4e2d804e322a715c1af175538a60c080a10095389e195802d0896015471185f39916186c1b085f3062d3706195861b0c220c5c6808d7087330e6426f84ed08960ddc1ae84e91b8138962ef8c749bf706bc63a4dd1871237421ccc4df09da0e6455c4cd5805a33526dcc22316e931de0d78b70985f006c10a8c76815f0ddc6dc8dfb1b26051c6178083015e038a66cc23519b1388e0168d529c43112c6488d01189d387e26f8e069c3b13b470cc4df15d137865b78dce92e7246405b89728733112c1cc835d09da13a426f8dc188362bea681c4ed1827137c4a44449920a02ec48543c98502068a002c3e500090e666098df506c200b400f839907920f3462e86110ace015422480bb17ef137c27689d68893137c276898887930e6400f8361005a0f2402a85670c2231741e584ed1c0d0f261e480b701762fda1e4c00b0012378460d84ed12dd0e6600f8361005a112c005800907ca00141e683cb0792112460d8571065a0c9c27687cf0fa20e644eb45719b8233d2224c4ed12910e6602a814f189e15841cc8599089203b407885711c3100160028d030c65386e05080489c33094c0854c89991226a270bc9d50176261a70ac189174d38464c180b7128538164ba80b7125137be05b89469a2f251405b8984982737d4585837d06c2375c26f8d171a3a13b46094d17865a345a609ca5115de304c6d2c1af14ed347626f8d1789da207a644c0bb12e52c2e7028def08960d6c1d183891bae34747088df91c2a2c2c0138b4b16222d440c6833108b60c5c6448b4c9617112c1ad83a30712345c22d8b0b1b4a2ac268bc4e1004e2b7456d8d1715b1385622c8b1108b237f2709c81109c2209268ec44b06b60e24227844d1bf2007c7088027065a0c5c309861b0ae616ec7048d1d1836384c27089f31aa22a7a709c9cf1aa229ba68ec02708960d6c1c4832d062e184c3038d1d09c2298268ec9291a3a2942708c8171c1f13844174e0d89c2286a705c4e5157538166f7844b06b60e8c1c48dd71c0a37d427684df15ea207c55c802708b2116c5748aef1a2f0cc40c683171913345c6444e0588960d6c1c4835d1c0a007c27684e909be2bec40f8421004e0cb44eb83170c36354453b4e09830e3094040803a9bcb009c6f24e07929202dc4c44e0589da1ff45108027065a004c1e58c0e9c0713b446d4495892a11845ca4da5842e0634198802700223692700cb2b09c22afa6ffc4ed158d37f62708ab09bf7033c0698c2f00820c12651cbc1194537e650d8df789c228e26f5c01b04460f3c6f54df589be13b45104def9bda37ca6ebcdd71bde37ce46f8df189c223f26f7cdd71bdb137c27688e69baf112c1bd80ad1bae0d726f5c0cb176233826f4c4df16493476007832d1a39379e26f8a329ae702b46b94de5865a0c5a6f1c3d51699378626f89089bbf137c4ae4ddd80ba10446c88d489053137c4144d7399fe35cc0254ddb87ca362264ac0ad192a2bf26ecc01b04460f540658d2d18b933a6674860a99870cac6618d709baf10a403f4dd5804615e65bb8c4a8667007c0c68023020a0ccc6ba8579007937360178dcc9ba71254230816a9ba3071c5bd4d298896151c69484b88c67317431983c49a4700c400d8331031a348a6e7c3e500620c6a6e6c1cf1955372e1f28031000902060d380a10101360e1bb837d08b935761118d5c800b007c627831b000a184c20486071b05331e178801d07aa11741958cc70712303a650c41116fa01741b28ca10c15372620883c51b2218ea6e3c3cd0656371600e8dc385fe37066068dbf87ca3102478c8f109be23b26dec07d086602026ddc365193136e60a380b29b6f080410380809b6b0cf402640af815e36ce15981c09b63089c15a80dc9b5f06bc02d8b749b5b15dc2e14dab806215926d4c26d01b9369e0a380dc9b4b05b463183169b470e140a380829b1300c46c44da1828e03826cfcd9f117a08544734c05835e30120ddc1bd03760ba26cfc217044622e26cec5470a1d366e20883549b330e7c6cbc35f084a))) (q (ReplayFast.packedGroup 6 0x34fe1b08afc887f10fc69f84ed1cc5399605d898e9a7f138469f4dcb9b9625e26b5c98f016e254269fcd3f1cca085400d84ed1ad627cc733ce2f153d39963e88d3f89da34fc21f8e6389c2349269fc4e11a7d396649680b9137534fe0188e59042a006c69f804f1cc306bc02f8b749cbf13b45814e59809e39640d784ed12ca02e44f983c90bb62d9c66c8a609cbb130425c4e1b864a386a72cc43f06db13b41b647d189da1f42710c999016e257a6b5c0bb133d348e05f8e5c8ca71384054443f89da37dc6e9801f0ca600142768d231ad6389c71084e100e60cac3ee87df087e00cc530443f80be001c6a88c8b0c0e186c273836305fe0f4c21f4e2189da348c7294d6b803e06bc61785c30b7e16ec2e2862716da0f244f5805f06ca344472c800693d727ac05d8994887f0c5c18c83eb887e0faa1e4c05b0791348e329801f1ba635ac02f8031042a2dd42b3861b000e181c2b98d6d09da38841958d23188a0c5c1b084e10726069c456882f15fa23f272ec1190179194e27686531cb738cc05b84e1133d396618882fc9c53256c05b89948ca713b400f8dd3006238841958e2900be001c2b38c8b09c2181c30d836305fe0c641f383e10ca5395e4ad80b913d538862768e210062007c6e981af1ad6017c1054e55865636fa4cdc961016e266a729c4e1180939162708a969c8727cc4cf805d1b223624645861107ce0f841b1865305fd38a60028e2789c22ce2710c4e100e5185601886151b7d374e2768cc69b9702dc49a465387ae1f7c3ee86529b7318a465b4d6b89c234fa696c36f17432e8469683009a7f00145d4c4ed167115fe2768964815f13b451c404f89da2a7a002c0af009e001450d40af89c200140278a38815335ac4f9404f815202bc002804f1b7222340d68051002e34fc2258c491b82372c09b85c30afe16ac03b836106ba10245d4828708362b8a6e0c981016e25026dcc4e11a7d16062c080769a7f001456f804f01520014057899f115a02dc05d801700a206b44b2821517560a044f94c05980a267a3e8c99f016e2592027c0a9000a02bc0188d3f009e223400b80510fa215942e18d0f0312292a031c01b1b71013e0318d3f00620014057804e80c734fc01880a9000a02bc0318895002e01443e885650b86343c6d5c18914a101d6577845715d1018e00f8d3f006202a4002844b00c601442b38e43003e15942e1845700e935b600b8051035a2dd269fc4e1006202a400280af115a005c02881ad041736ac1058b749a4b2d3422d8b108417177c10581a298ab116c56d4c49930202ec4e74c05817627ca4b8c0b7133d241e48380b9016e25c2483c9070176243a054c005015229ba3e8cab108b22b623e7c38918911a6666c81890afb171c2dd8e3086db2c4422c8b4a809f013c44640a989c2001454f40739696115c5a64063800a02bc456404f803e001422580730b8602a46e085950ace013c0f783d500c501ce00f85930b8a1594027807303df1a644a04073803e088c03940a9815207bc1adc45715b107be4e7804f00eb007c00386070aba15f456d836f036e322c692807518aa0c947148816815302e44a08ad91c4e115c56d407387aa03340328300800b37d4728835b000a13b405784df112a2ae422c845b1312381c57481371c421f443e78aef035a014400b855d000e2dd42be8b6d0b76087c10d807700e606840d18d0f189630141b681ef01520b046b2479d8a8e14d21adc35b08b200143c7c4ed0be7137c55c435b800a13b426f835b08b62ae22b8c1891a1d0d6e6fa84df1ca200c41f284ed015e112c5778e1d112a005c02885650ace313c2e186650c360e246df835b06c206dc6e943dd831234fc672400589da00141ee80bf1c3d0f7600280b909da15c2002c4ed015e39440028e450be6115c26f8e071ada0bc41ee81c31bea262457781ad026e0dbc3c784330f39392e1118aee8be713b40028e450032394426f8e1d13120cac2f98e21806629426e5c1ad16e135b61e683cb1c0d001672884ed07ca00c400280510032372c6b68e209b9700c41f2801d079a38822b8c0311b960064729845709be2bbc51089d706de06dc02785710aba1594192832d0afa170c725881e9ca700640188e1d065636fc30d84df0ace013c4eb4e5189da393e26f8a769baf137c4c4cdd7131135b61e58948800b02bc6b6844b0062137c002886e9c9b25dc05d89c09c9701d4714816a9c8b13b46e5c0af1a03137c44a48af89be22ba002cdcb1a0200126e2c3cd1b89018e1118b7100c60332713c1b716e1375e05d89d686fb0df429d4377879a0dda6c1c3cd079625a26b6c3cd0796214262dc4e1113d2c2e27088b0927308544284645842e085449c4399809e15921bec6870c8a10621bbc3cb127102be1cc8c5b14360df422584591616021422d80af06ee006c1cc894118b70e646fb844b07320df422c845b161602141bb801b015e38ca34cc00b0012306c4e7437786fa1164585802d08961a641c4845b07320ddc62d80571a36186c3338adf08c315942e18a1b15b62b640d7816f02d60c5c27b84610925316e1bb839914dd0dde225837d06ee0d742048459161600b422d839918b6015c2b2855d0bbe169c6b68281025204d404181a7034535b62b285c309c228e47228b4c998f138454f4c5b89c20e6454f437d98b60df41cc8ab09617) (q (ReplayFast.packedGroup 6 0x73467244ad87be305c5c6442181722522129cc270c09089611284ed065d01d65b2865f00ea174c11fc9cb1bd903b62a184ac80eb174c6fa80290cbe112c03a84c909be13a42768029089629dc4eb8afb00ae10846af8c9080eb0f341e583c70052089427684e5077e0f0403a89490172275c0a780550aba15942ac85a70b86165c095812701e203b409a82bf0206094c071821102da06240c6825d0b3a08fa2e9c4ed0f29160626f8dfe88bb13b403a42258b020d941128b7d0c16188c3088baf079a0074276848705e2001422e85d318ee192c68880230712137c0e2881e98ef281c53b8ce11bb2060408181051b6a201a2e9ca6b158e31dc50b458189da174c3ca4301803a0dbc09b8581060113262648055193f18ec3088c9105fe0d84192835d064210245af4c618ac633922e9c4df09da31844e588e7089631846cc8225079a00742768c9f0ba60e246cb45d3805229dc68d80570cde32442e9848d1ab5327e0148a1f14ea293c0d78057192d31862768c60992f15947124c9599d20c02630c005158d0bee1b2841104d2187c31286070c720bec64f83c49397112c1f34225890e0bc46798224811700bc0a78c75039a022c09340cf819e01f224ac60719ea19842dd84948c1b18344e54b8f815a01fa4c4c539184e153a278c41b09e1193601789888ba700a40e88caa844b13b432683651a0602e46fa801f171e017420884df04d22e7c53b861f0c5200bc01181af0b7619842b48bc702d605bc24b81a1031f079412b82250ba6063a5c7c4df13ad1936276864d1a0602e45b284ed0f2a13b426f89d7089636645108a7715ea06bc02d8dcd14a12d9600f8df48cbf13b4326c0050c67137c563460d817224f22cac059195d14361408b6489e30dec1ae44c98052354a231c235174511260d783c887cf34c41d08d7c87c301742088b8e865f137c577426980ba366a002c269000a0cbc50d42699bea001613483e1000a0cbc56d845715be2b641f38dc104460f546c28a4a800b0f841348004862b182c308860d0c4618e418a4005992a0cbc002801f0a1a0f343ca844906560bfc30586110c1a188c31c8dd7062b0f3402e8411062a159a224c44908ae3872224c50d079a0cbc0028acf130a02ec4e9805d0822137c03a832b05fe182c308860d0c46159c31c8315878a0c541ab42c9859211221f0c26918c20f841978adb07cf116c55843e1803e31846fb803104d20cbc1f083e7065618cc1ea822306660bfc6078611072616545d78567019a2dc402f8053026a069c43b807d1be602b440b43e7865e0d6e1ad8ada87c3007c01880e5065e07bc3e4805d1b22186c308865f192e2b6c22b8ad9065635c46c4831705fe0d8c1f383e107220d2c2788cad08c611a432681f10991325e19781ef023201d41958e4298c331841348c95865e137c55c845b15dd31866308df7003e0cac6e38ddb0c2a137c02f832f129202e44e04c6184d20cbc3c9c4df00e911861a78a1a84d309a41978a1b04d237d21a7c4df144109a6134834f065e00146e0801b15962b7c111832f14de39840198a4a869f09a41a78459065e387423087930036367402e84df14ee06bc64b8a5092df01741c98e231a911e5626f8ad28f2709a4286c32f1c3d134e4bf80b7127d11861978dd6887f25fc05d89cc859302e405b896e84d310fc197834f18c20b2400880171bc23324319811901ca121c18688df111a205c0568a6f035e137426d8ae315c209a456e839109a602640ac83f308c1134e0e38ce3192909a622c854707e6144c134850c88c30b5416c8512887f33240a78de107260214197834f08b231841648ad9002201743198119006203942438005061a205c26e84db15c62b840ab8a6f035e10fc56e83ad09861e543c9820109a510fe1c98459087e10241ab8b890c420f7c5b78bb51a260c5c0468d771c350b26630832f0f9233246f0834f08b231843198e5d0062017426d84dd0aca177c6c886670c36121c197844b0f8e2b8c57082c915ba151c53781af08c235fc0d04e5d865e2b626f0ce6318c333241a7845909be121c197800515a601742088c6109ca13a41c4839115f22bec6948af4999300c419780050a6a33240f7801b1cde2b7a664c4df000a0cbc1a784590a6a00c457489d70172252400d8cc9035e017c2b285c31b5605aa29ace6d15a50d3e197834f0a6a39ac197834f0a6a2ae264bc0331313062464b45358a6a262426f801f065e37041ea8b730c222ebc5b881af14dd26260028535065e39b229ac535065e26246648adf06ca007c1978411173e2e5c019861f0c0e2df47024cc9865e29da4c4c32f131112464c180bb13a10d3e197834f1cd637821a7c32f1bee0d3c00f836509be00c4737805d1b22159464886290cce137426d8cc909ea0d4c65b81af09220e2453a8a7b1cba29e2737c1ef044639845374e6d89be2b2a735c4df156137866f0832f157131866308dce97130e4c5c44de19bee0d3e1a78633865e2b7a1a7c365003e00c419783e5173e275c05c8949079a2df463d86330c120d3c6f04e69939a02e449f4e63865e00145654df7865e00145658d9d89be14d6002832f15a512a62768df685930e440188d91189e0f9c1f082c8887f151c22585350a5e0ac414782cd05be14846ce432f89c213b421f8a388593130c30d866f062e2fe4254832f0591) (ReplayFast.packedGroup 6 0x245e84d2d80be3932658c05b14922b5c0178287196123164bb80b7126122e645c80b9118916561b28047003e1652644c0550052053c64485609437015c50d43999bde261a00cc019073127564a380b913a932262cc80f0949f24a405c89b6940301d40058009140213b422a848114a528062768a4e808f011c6fc84ed1401287e2748919931a02ec4ec48bf89da13a44c680b7129922de45b80b7117d232e2748a7a8c9701d4005800909da137c2748455090a2bea321c00b001218965e88ad08843137c067c42113ad022e4a680b913b1011e03a8df90c86011c6fc80750952287c005800909d211542408a22808f192c6fc804709da25ca023c64b1bf2011c27689a901722462023cdf909da28646fc83e10c5215a431285a90c422d9c5da802f073e006402e80230822046401780e5017a281c3fe8865039e0684045817b034e232c0c080ad019e011a325cd530c95190e005800909da13a4321464b9a5a37e42768c89005e0f3400e8a190c96281a696cd2d1aa737e427684e900ea002c00486438c86288a696cdf9079a00740798de68047004c011496392c602dc4ce49a39892002c00484eb08aa12144fa80bb1345348e7138aca86b30dec20e8358993f0cf46b94c97874a071217ec36500ba0bf2637c02f073d008e011839e98af270c61ac0bb12f1305e02f805911a530265218a5b1a220d946044b83890636625bfc0750016002422a42fd986a0bf25b5c281050a284a3e8c7d115912646017899096a701d4005800908aa12145aa4ac995c2136c56f4a2d926a02e44e14991850208d45b548e995aa136c56947df805e08d462b47d189ce13845a9479387de02f21adc991016e255a199c9910176279a064c4e5159101d600280c900ea0bee3198abe847f086451640f3882201741b28b828193001403a84ed195901d606480750fa2032403a834f019203cc02a833281e70bec11f80f301921e4a17dc0f3079a032417d835b13962dfc26f88e7005629421adc0c90f29098627288e8847f03cc064860f047e03cc130801f019200ac26f856514ee173c264423f81e6032411f835b0c1f137c528435b81e60f346918261003e03240c48c1709be239c5698411170613941b08367103e2be444a8bcb064a2bf40d385ae81e7348c130801f0192183c56f835b15b20f541118d2d111a1f7c525802b004a37cc07988168c1f348c0648adf1496098411183d50192062430784db064a2f2c5704c17879a35d4637861096ff098400f844b0ace327a2a1c1890056150a50dc02b192d1f7e1ea801f182d1f4670f8dc0869f375c624426181920d3c0648a1a824b01741b28b7e819313b406480751ca5032627087d109c201d4276801d1ba602bc10a8e2f00e6354c140805d09ce2eac0d381ab035a06a469187df115a2d4c1f78bcb16fe0c941b08083026a298410a81891c6216f42e185c10ca2164c2d585650bd211a40648125004a083c16382609aff139c5504d7d89ce2d4a17dc3cd05f5354e2768d5309c213b46e9828100b6007459c8a39042a112c5d581ad115a13c45aa4d5f842a399a6aec05b050200ac5de8bc29aa701d472d47d180ea1f426a4c4ed14c111b62a5851281e702b46c580f308d92ea62708ba8892714e42494bf384a22fca69fc4e1149934a626d88e89a072d0c2708ace964b2c942708abc99e713845034ce989c22a32671cd2907e930261c48c08852b0a5454f407580ea338a14ac4e114dd01d614a80751c19338e03a8295147132b62708b2a8b1f007c11183d50b1d305e2b28e36974306bc0d04b9b834e34fa2c7c36717410cce02d8cad1396233214ac33319c601d40028abf052a015402e8c16852b33a40178075000a338c55f8295003e15942b385c30c22163c46f89cb159632641b0836506ce2b6c446845715b20624326816d034e13e457e8d75102d163e2e785c319d200bc03a800519c62afc199801f14de07345cd8ce507122b640e28457102e2b6c0d78c248667338c14a807519d200bc0f7858f000a2afc2258a6f00ae017c1994ce980ea338c525458f87aa088c00f8565000e2dd464885c30b1e0d840668d5d00e22232671c4e1052933261ea8934995f18742d84cad80ba016c5364cab86ca167263bc05d18152d961b08cf48c7f16dc31f429580ea0a5456f465f80aa150e2b18cd6852b150c00f80750cbe08d414a8189199a016c54f4295805e007c03a800500e62cac14a8b39073f01746dd4295800a01d4595802f003e272c47e8055029e15842ac82950b32075c07883df06460e7c5a845438a8601d432f8c7716ca00bc1b2801f000a2cac64c805f153d31de05c807312ca1a6456f4c179596272c46f4b6580ea2b7c03a865f005e112c59c80a9042a2d5427888ad1ada2a7a32fc07514c116762e28627186a33d22a1c07513e512b60028b2a87cf272c47e433395960f9c46f40759bea137c03a4225938202e44984075803e01d400284ed158e2944017822513ae01742568b9f0aca15642a1836106ce0bcc2e18575103e382444a422589da089422b8e1d00ea10841e68333103e150c2cbc05f14ed150e11284ed14a200bc0028ac708ae38742a18ded003e01d43268c99034e0d841b38afd1129150e6fa84df005201d402c801f0aca173c112845709da38745288ce5039a29da256c4110ace372431484ac8993)))) (q (q (ReplayFast.packedGroup 6 0x24ae58a8415160522fe4f189dd081e276a3fac7f5136a26bc20789ac8feb28d420a8413145d04960928a631376105452d4125824a104c20789b8824b04944df466b936214dc4d946598cb2295452c83cf1255196632c8ca7125919661ea83cd14c1007600e8573030e34e401e4655820a003c06542f988ae0be2325c3cd0e21190e16882908c6f08ac14882d1025d18d6184842b060d18561e58cc88baf07340eb8a748bab0534048459980b22e220b1c1630bad165e2aa866a8b0701642c1454d9c7a38fa249ce6513b911fe2a88658809702b40254421864a2d9218ac06d00750c4e5bb8c248623085c54b42f78fea09e2018c4ed00620bdc6eb42f9899e11da17bc8c100ea13b417c864b05ee0c4c18a801d079a03cc3218a1900b60c44524431589da00c4210864b09da00c4189805b05ee230403a849286270bdc32582f909da00c44628a6d003a265a17bc64b05f213b401888bf05ee328455e431180662ef46ba42f989da00c4460807505f2268c2cb8313003a0c42189c5230016002423f845486230c541e6841100b60bfc2a68d5106220c4c42a8bdf0789165e005800917d6345a2a6c63b0c52361c1e24493801600242698e050822353c5e8862916c60e62210c01f003a25ca17cc4ed118201d4005800917d629ca17bc97d016e24f213cc03316de2d9c18b854d1af100c62768031003a09e4210403184f213b432589a307ca00c44608b7f09020bdc734822513aa017c65a42f7934623045bf847d090200c41f2864b09be13b45698597189e31ec1c88aec85eb1214723427991822dfc24282790002268c1f284ed09be2b4c17a82f705f236fc5c2826884f3268c4608b7f090a137c24982791465124e01883e5173e37241798dda84f3137c4d1803111822dfc23e84850a4618d402d8d510ac2001c2ae86150cce16642dd8b6d06560cb41938655168606bc6d781a303422f245ca827904fa079412b85d50bf6073c34484cb092518d64608485152d0bd620883c50c6a18dc5b7862306320bd413449d189be2a9a4d1c4df09da22fc56348c189d213b44604997862a2df24c6c6890a7924662098b269207173c66b48eb80563772465cb990ab1232602d805f13dd230626f8afa917f01d41cf84e90012002c22a84df117e11f457d48bf80460e7c577447f917e11f423f8ad6917f2bcc2428ace90ab10445c6483993a602e44a247fb928602e44e84479899e11e22a6c18119750b6616c854c8feb1304255464d8a5e14cc169828e8c4b158c5d1461f8ac605fa2cac2371745156e0158d1a8907066c0b7439f80ea0e7c0f083a189da2d521cfc4ed004613845a6435986f20d72180c367035a2f1a0f0c00b00122faa0c7c177034904962088a5e808f088c56f40238046002403a800b08aa121402381e0811707fc6d94047804601d4004800b08aa1214092839f060204940118047003e06bc50d808b00b6063c26e828709d2068c2ef85d90aca16ec017802502d6062456c8359074223f21accd07038a1fda0c7c08b00b6011c180801f035e286c011800900ea002c22a84850906063c0178dcd0c9a15944818b590b860e840e28c251071063e0238301003e06bc50d81250046002403a800b08aa12144c688eb0742341a045c125011613742748ade81170c0403a8023024a063c01780e5008e007c0d78a1b0012002c22a84850906022c05f8359119227f44fa83a1039e37341e6831f07ba014419289f710c616bc64f81870ff50d6650d8af711d637341d0805106b222621cfc8cb14dd0c06092830109d2292a180c07500460494004800b08aa1214529418f8012002c22a8485143e268a092c4ed16a6008e0118125031e2b2a17ecbff0a2d063e01181250ab6011c00f839f00ba0bf45d78569031e29bc0d7817382d605cc0d0418f824a292c011c55b024a008c24a8047035e156c02d801f031e0c046e68125004601d400580090c4a32c2180c047031e007c0d78a1b0ab6016c092802309ca13a403a84d315aa02fc1e683010b2a35d43218ad68b2b011c00f85df0bb217142b285bb05fe00940b5832503122f2c4cb88c110aa327c3fa449589be2a5a0c7c55b024a2924011c047003e01d4005800905fa03cc2b483cd004631bc45f8bd1118a35d41cc4023808e01746558665003e03cc1e683e10c3e0bf42b48baf0822137c70280231c9e01741b2801f035e2f1c0b781a1092a05ac0c78496824b13b42ad8047003e04945478e2f0892016c10a85df1c5217143138565005e3022092c4ed09ce156c023801f024a0bf42b484490b2a31bc4bc83ef154116562ad8047003e0bf42b484491489156e500855b0b2a2b2c1b28047003e31240178c9900be29ba2cac55b0f2a28042ad8595005e137c023801f06ca165c64c459589d2011c03a800b00122464164843f17a22df470b8e4d0c1606bc02f81cf18f1156e50089eb046a00bc27684eb008e01d400580090b2a395c59e8bd1151e2cdc61781cf0ab616f22cac02f008e007c1b285951932014c02f823501ca13b4469887d145a02fc34c8a99193e202c0c38ca31c6127ae27689eb09da241c0238d8518ad28065218a491496293c5be860b0cae188c5b684e906ca011c5008a41035e017c65c4a43808e13b452d8e5914863616617805f1956170a6bac1cf035e016c0d042fd8c2218a417e4d538016) (q (ReplayFast.packedGroup 6 0xf2c1fa41758efa1d2c61d852904a5047e0048039045203741368227055a10240988453052214cc17282dd012e07b415b811f0e221df43a581210a520eaa08fc26d0a3e114c11382ad052210242998097023e1c643aa812107ea0eac1de852b0f0214243c5411f84da147c2298227055a0a44204853300120b9416e8229012e0b5c38383a3023e047433f815902b6043407b80f50326144c3a6873f0dea152c1de8d450fea04940b3818702e205d44dd880a87470eac292866b0eae0a7428485370e9a0ef44f842d789ea106215bc009081204c4229853301ba1b2437186d90da214a41d581230d8a056408680f703261b6c36383bd14c628ec0c3883083db002401c822901ba09b411382ad081204c405f8291056e07b437086e309f61b620f6c03905220ab41af8453081214cc14b82e505ba025c0af8121187616c42da856b07461c643c4877d0aa60ffc1d5852b0f16152428183f5077a1e0416b874504aa0afc16d851903da117c26c878687eb27d44e143ab93f626d40d789c8874714a44fd89b5139206bc38884fb0e2d0d7e3aa875309f61d2a15bc009007208a406e826d044e0ab4204813108a60a442998437052e0b9416e8097056e0dec1fa84190e0e1d543a9874b0aa20ffc1af87570a4a0eaa1afc45308120d7c2a583a3096202c40ad87510d421ba41dd80690879106609089ff138e0a0c4eb43f588a6102429986c90dc61b4429483ab96ba28fc0db88b4856f0024204813108a614cc06e87f5024a0acc15386c90dc61b442948b5d035e2aaa153c0bf00120474090867f02b2043407b80f503260a9a159c9ed13e6103c4ff42a78eaa1d4c3a5874d0e7e1bd41de8255031218f214ec9f9035e271a148c03900120adc21a82291b52089a131c6d905e61b520b0c161036e06b44e2416190c206bc42c4045808a064a083c3651091039e38880710ecd0366034806b0e15025e1598039001208a45f682e704da369c0df4065889e114c03281c28073113c229842b085a0a9c01c8061012e070c1598065893a08040df403980ca00e2045c0090d7e1b0c155853d0d2216d409e811902420a3c35a4065885e10ac24380650116070a01cc22901b202fc21182a7085e10b421584531b26002422788ef094612741598bed0bfa080416f824d04de098c0df807f007203a407386bf0d86153c2da86910c0a148c29482910d6903a63c187890a9e16d434886050a4614a4148875281cf057c00484530aa6101c07387710f0a1c0408385230a5e14cc1478119025e03a41a38774820f1e14004829102621d543fa8125053a061c2cf40e780120aac2a7859f0b6216d42d08691020e18140728523052204c40ac81610e86039c37741618a4614a43fa8125030e1bd201cc00908a61b7437186d50d5e1b1c37086cf0aa205842038a4500721a3429d829f0da20a3c1488119025e14bc07486d7068f025425883aa81d310ec1d784188073101c2b585a10216041c01a803901ca03a436986db068e0fd422f85030a312916291852905221b4225ac4b503b923be217842b13fa022e03f808b01050a9e1ed8228812f0a9c21786c908561c2c035869d00ca108c3898453089e10b42518083001229141b3834b14ae2a0c38780970e06073447780950dca04bc08e89de948b114c6c9844f085a10ac2518d0300cb08a421782a70d9210b438c842308561c2c04184531b2608441ed806500de0d94520c89f09be226a037c8a309da222a032c45300ca0dbc1b4806f144a2c1c53e8e2b0a6e09dc2998b08854f10bc2158083084610b42298d9304520f6c1538a41148706c40db89e49483290443584ed10c929060d7887d09da21da153c453089e128c04182a70daa27f451aca1f035a28a654983671505287e514836714610a9e11480bf08a6113c2518083054e287c4fe80710ed628d451b8a310822103c129813a946b06b455484df1535287e3b8807113f92806371848f0da927f645484ed112103f60aa80fc8fff02dc08680fc8ffb2d0c10b8a308fd327dc3fe87ff04321fa24fbc9f7103e088c3f549f7842e08543f8479d89021e722afc55f034527d64fa8283139d27ae01581cd19cd27a6009832d1b85279e5dc8d788eb71d643ad845493cb33cc50849db86c22e7a4e9c3e5189d26ee5de81a493730d9c5cb467780a619da4d7c187176e05f24d6c0330ac635e24d4c39710a916e62dc82408fbb1f745e149a3803e05b24cbc3c716bd2466008818716f11f765b4817e8faf0bb45e847d5972606823e2c1cd07b91ede0168be88b4b2dc41ea85a48627009418947b5839a35e235bc1cf07223212323c20301690b561438283135103fe16a80ff02ad144628885488bff17fc4f28919164117fe2ff8b2d082a279a2ffc411081e27a220cc34b0bfe191c20c46b58d6a1adc00646eb857206fa33fc6e90dd600322f1cc070a35049e20881268a0b14143ea87b707aa1f72282c5050f6a0f3c3eb450587960f343dc4469803e15620f3c4df0f89019e0198189003e0cac6618d19132e0c5c60783b50c26186c2dd864f177605b4234817d02f60a8412a83ff09fe358c03381b90cfe141428b41b983da178c33981b9039e079a4cbccc3091a346230fc02b0c3d25ce0e7817a8aef15dc2e2803d05fe040c1e380de925b00440c3816d12572f046bc48bf917e24ac20884131611) (ReplayFast.packedGroup 6 0x21ca01bc039006e043c096811f14a104b600480e1125d047e140810f125e046e21184531b26043c1ed8a5914c2297420886dd0f0a0c0423f410f89c2137c5254037807200242298037021e046c0e1812d00ca0abc08f84230a6604c44df89b70506085c394411f8072002422780e10616047a096c039001210ac1bf80e1023f196449482170e61046e01c844f08a6046c0d687050e32085c2808a4d0e2210ac251411b80720024227845310e6210c251842b01c1043e69f80390012113c2298385010612740d381bd040213844db892919d6036c1ed8d930846291c524812f0262017c168827703460ba45b6810f022225d464d8800806f113c2298a6702360e1404181a7037a00dc6db849c806f24bc01c800908a6036c07083db078e364c2118a59137a29740978131003e017c168827703460ba42ef81110b8a1594402803705fd046e49780390012113c22980e10856108c4de84a3026203d6157806481bb1c040cc86c681af13b440340b5943a13b451b408780c2021c0b081b1134d02c66138d3a81372ad41b38ace812f025c44c828110c5025e143828310b501be03681af10f20d9443d406d90ce0d9443440398522025c01c844f08a608a405f806d056a10cc2148143028e035c11384a306ba0b7c126826f04d60a3c299806f0e321c4c35887110e0e1c5c37881250fea14a4200829f09f60624634406f88a614cc1ae844f0616037403780b5013602c43468a350b421d9c3b586bb0df204943fa8401030e042a05ac45306ba1dc43c28a35036e1fd2037c45306ba05d412f80b50ee21e1445f836500dd02d624780b481bb113c185874705860d7c51a88b08137114c1ae829b013602c451a853b016b14a43b540b188a60d740db848f0fea1daa04dc29b02ea04b429b825e80db08a405f8291012e00e4004844f08a60374136822705ba0b9414b82ad00da057c04d85330a62109404184a301621c643be87710eaa01c4129813f091a16d43c384d50966151c39282470336078c160874517ca1eac43b822f05b502c604b8453007208a400480dd04da089c1568291013614cc2128083083e01b414b82e505ba02fc05886910b6a153c09d80d9023e01c43a386a5023602d407a86ec823f1c1c34e811b016a1b9407ac10d02b102c6229844f012e0a4401c8229001203741368227055a026c2998425094614c4291806d05ca181469d80b10e161c4424484fb0e2a1c5c6b384d48163123c24587670eda13ec26a8d670edd026e036811f007208a400480dd04da089c156829705ca0b7405f8291012e113c04d867b18ce0c2c1bf878502621c4c3a7855101621aa40348c3702ea16d412f8691054d026e036815f023e00e4114800901ba09b411382ad052e0b9416e80bf0522025c04d84250f0a04c438987770e9e154407a8061070a01f409f85b703d21bbc08d83f5075619ac14e83cb0a6e277a0f4c15902b6025408680f706461dcc3bf83431aae1d7a07ac551017e02c4354806903d630dc2da8691025a07a408d86ef02b2043407a81930e861bfc15f82510c9107a642e83cb10bd02c60af80bf016a043401f824502b21bfc3a186ef03d20afc128811b05b616d409d409b80da00e4114800901ba09b411382ad052e02fc1488097086e020c04d80b105860adc03881b703621dc4508853714250ade09f825f0b6a1a4415b42c38eaa123c3a342b7854e1dc415b81af0506219215bc87910ee0d94142887b083a2162153c5370259097e43881af110904b629c888305062252058c09b08a6113c04b82910946020c03680390452002406e826d044e0ab414b82e5017e1c2c38c87110e0e122438a84d909aa117c058813f0b6215ac09682f30e12011423786f10e2e0ffc27d825e825b227c29b88a081631c2c035836f06d21a740588d2f0a4e2c2204dc453089e025c14884a3010601b401c8229001203741368227055a0b9404d870b0e221c1c0ba806b0d3a02d4020870905e62c6c54182831569026e229844f012e0a442518083007201b4114800901ba09b411382ad052e0b9416e812d0e8e1d2c038809a825b02fc0ba806900e21a943b880b1016a01042a8812d021a046408d81590dd904b6229844f0eb6057c004813b010e16dc096809502aa0c7c3b283f31aae1da20bac8b311220a0c440406d823e00e4114800901ba09b411382ad052e0b9416e8291012e113c22986c90dba1b8c36c86d1084a19ec2a8808309461b54500825300da021c20e817480db04640364253889e19ec20d8175946a026e458889d079622a2043c161136101b636a800901ba021c13186d300da28d445982851121021e58d8285156901b61a486d508a6011436381e902ea1b140ae82c3010e043402082450d361b3c1db806d04a20dc43168556810f1b1405a83430d36026c03681db107a021c365417582b2056c0868d310685047e01c8229001203741368227055a0a5c17282dd0522025c2298409086e14cc098811f090e368c1ac837f0fea22fc0ba86c90dc61b6436882530aa214a4091853b0d8a1a4c0ac810d01ea064c05a86cf0d8e1a6c15f8bf282eb00e4004840908a609b411382ad052214cc1ac81250fea025c227849f0452368c24382e505ba02fc0ba81ed0e0e094c08e82a70cfe355428f8159099e03dc07a846c84a70acc1e589c3035a217a0f6c1210832))) (q (ReplayFast.packedGroup 6 0x4e407ac28f023207a201bc0930032108c21584531b2600542278037030606140c4816501ea128c38c86c90e161c4c2a882a502be07ec169817505ca04e41478523023214ec34886930b6a319409e81cb00d61c0c0fc869c83f71c4c38c84530e3614bc292822b15e6046410a8217033105d6152855105a605d425281fb0e2a12cc25887030e1e07340e5843b075e0d2c6328631073907ee25282a5076a131c265867103961a24381853d096e085c387834b159d05d626a81dd0e2a1c0c1da81cf186103d6004844f08a60abc032813900c201fc291852f03fe0b4c0e082e9051e127408c812f01ea085410b821302ea04f423f85ad0b621dc43c2862f0ad607ec26b82d90a06147428a878883f7129425984b10e4a07ec3ba417588a6113c24e86e30daa1b7429d86870d1a18bc2b5817509ae129425984b10d961b5c0fdc1cd03f505d626782d90a06147428a86e081eb114c227849d01ea1b8c36a86dd0aa20a9429d868902ea133c0ee86cb039e072c3e585fa82eb135c56684b106961b5a07ac453089e12740af82a3027a16d45e686910c0a1dc43c280f5099e12c4566834b0ee903d60ee8725039e072c3e685fa806f114c38086c7054a00dc07a811f055e04e4291852f0a760b4c348828f0b6a046409e4139801218da08fc44f08a6128c041889081eb01840d680f50de1024e00c8423002a00e400484530a6604c404986f30e021b1c37a86ff024214a44ec8037842a085c01b40938012108c09884530a6610ac01c844f0306061404984a30106047c0b287190d921c1c3898229024214a410a89d8823f1ca438281ad02e9024e0c28183084600e408f80930e761b3439482ab044e09ec09c4093823e10ac2118183030a08a43aa86d10e9e1d1c15284f702be1544004853d08fe0664349806100d6047463286a10cfe072c62180930e3d08a600484230262114c29982990272085c140828313fd04e6004813108a614cc0dd81390aa2089c36e85290a761f4c65942278aa2057c2fd8689179a1814143813a82731b8c3c2815f024230ec3de8be6823f10ac2118183030a047c004813108a614cc01c81390e761b8c3aa87850446106209cc185030600242118131085600e42a8813902be0aac11387290e6a0484294860513b21a4c13d8c64844f15440c4818503060854111853d0d0e1a3c349862f0ce631940e581bb0e9e1d1c38f81370bde07d42528085098e1d4425a874903f710ec1d7834b073906ee13e827f13b104e621180390d9a1b4436e8215044614a457d411f88a614cc01c82bd05ba0194030811f027215440dd86cd0da21b741528215044614a43e98cb30a7906ee2a8803902be0aac2fd8689179a14f4302813d04460a1c3944139801204c401c873b0dc61d543c282a3042a057c09087bd17ce04f208fc0090262114c2998039023e1cec37187550f0a0a8c09081390f820a0c3de411f801204c401c85510c921b3436886dd054a14a429d869318ca1f4c14087be803300e400c811f0efa13dc398412d857a192208fc11f003200e400480e1025a25140ac819f92760f2c4a04159889e0dfc185412d89c2006208fc0190072088c39d84f50e61006600a80390032047c37986c7018e1bf208fc039001203840c181850312047c07c873b018e1df207cc15f00721544155853d0d0e1a3c34986410ce6319415e81cb02b204b410a823304f61cc4393820f0186179c3598b6701f2099c6858c3f16c21ccc12386e701ca11041fc850307d904b6227845315de2ba409681dd026e07ea0acc71d018e1c8a09bc1f503b904b625284cf098e1cdc0638778823f06240c380390012038436686d9042a27dc57486031572046e1e68ade803300e400480e1002a1ee44b489490f7600dc0c18185030e1fc400c86cd0dc61b640b2821317f61b243498c65057a072c13d86cb0da217bc0fa82af037e043e1c28b8e803300e40c387f10312259c3018955030a060c3dd894912d21ee400c873b0efa05941098719021e04ec2d885b50b420b6c12e82bd0466072c13d86c30e8a1c943aa826703ea0abc0dd81be821f04641408755055e0a3c16682cf0e8a05c439240198f761ee40cc847f0556016c14081ad0a7a1a4c63282330396067c2ed85df16ce00645b0802f09ce2564484896b067a2f2a01bc7010d8e037423f8119050201840d686f50de20abc14782e1037d005601c80150de61c0436380370dfa031c280812c806f00e400a86f3021e08bc01c80150de61c04152810f0a7a1a442da84230dfe1b1c06e811f1876046c4944015807200dc09b82230e761b3411483c70846089c39a8119002a04840ac8728845302fc01c873109f6030c39c86b31a1235dc3018658844f00e439d800908a610ac21187350452089c211842b00721b3400482af00ca01840ac812f03d2190a114c44f08a6020c2518705035a21ca0f4c0390e5a1cec155852305160aa430287050d2201942da8061027904de01b813703d210ac2118229045f0854528422980720024229873b0d9a1cd4155853d0d2216d409e8061035a1c1403282af044f14cc39481310a5226fa0f4c0bf0072299c52882150e6205841bf865882c3113c1858658826f00dc05f8039089e0464528821505021b34394813702b21cc443a8c670cb10566115844f08a610ac211852f05a60a3c15780830946) (q (ReplayFast.packedGroup 6 0xdc00c80150072114c04d81bb03f2364c21583db0182025c10b87fd163222c40d683671a8d0306138808300fe07f401f8192813700e4004844f08a6127424f842b084a0e141bc81fd037e03841578533026207a414981cb0eaa1d2c3a785010565022e00a8271008a00dc00c844f08a602fc10a82230436031c65f8117007e022c6bb845f03f2294424e842b0efa1a9c3bc81f301f1025e44881ad0136351a045c44f08a611dc0ca81f903fa127a022c03700320054102808b012e09c40228193032a1d8c01f845f08e21ab43c483b90806030410a8223018e1df4215877100fe01ac44a40c184b61ab415180c10a3619e45e6813f187230dc03087710e32126c0e140c18aa61ab41518453042e13fc3be8d930856108c3b8807f0f0a01ac44586630816223204bc0370032022c00a82050d86096406080970326065401a845f08e21e24203810b0b461a0428c84db0a35025e01b808b00321b0c0608259001200e406d801504ca09cc3a28789080e13cc4a4892f046a08dc6118c1f0a2d022e00a8205006e006401c8009089e114c04b845f032a136416f82e304e609c406d808b024a13f4280877b0856108c251810901d1049623f8199129201840d68119050206fc14787068117113c22982230182031c35e842b0846128c045810980c2019204bc015040a00e40048097032a09c406d80a5814a08541118ae8814b259c10b8942812f154400a8205006e0a8c00c803908e211cc04b8761014a0424346868f0d22168431685b5024a1dbc21581bb0ef6126c0638717035a04fa092c5b50546057c1d9856f024a0dc409e8c3d081a1dec2118782824b018403586ab0c8e00d401f86c104b2323a084c2a3089e114c5fd86050a7a1dec29182171b2610ac21183070ede1e0c294875302720abc251809b023d029601b82a3003200540c0844707fa10143bd86c1084610ac13887830ede064c01a803f0d5601ac05286050a7a148c29482170ea6047c062c2af02710296035868f0d2215b431685b5014a02ac6ac813d00ae07ac090855e812f0a8c2c684fd024a1a44201840707fe16d435c875d04e210ac0c98759007e01fc351806b1872085444a4037802a00e43668037012e1b8c062845f08e211cc37086d308060492062c015006e025c06284230dba10ac01c86cd0dc60a940dc82050012113c2298195032e136416f824d04ca09cc13880350946291436786e101b61abc032853b09fa101c03f80ad0d1a076c6cf856b0b421b2c2858109039a08e452840c58dc6081401c86cd0db230045fd86e10d1a096c1ff85a1024a117c0ca819704e200d435780c50215025e00a8037037200e43668009084e10b421881ed01c2020c36481fb035a04e409880970da106e610280390d9a0024171819508be11c423986e10da6100c09286e3085a15040dc412584b6163427e85e2806f00e436680150012113c22980370dc6049424e849f085610941bc838503fa1b6436e81bf0a020abc29981310da20acc294828115f5049601c86cd006e1b8c15286df002a114c0dd8d930856108c36a81250dba0ed416e82e505c6064c0ca85f908be07dc33886890a7614f429482170da2026c157811e83ef13142fb84a503ba1b2a0ddc009037303840fc412580721b3401b86e3054a1b7c00a80090372036c070827108461b7409281390da214a4579821716b9049636a83b50dc6114c29185330a5e14ec16981250d1d06e601c81f90d99049668f82e901061b240fb81ad0d9606e4439403780721b3400a8009085a03840fd81f9089e10b4218830b0db200e400480e1084e1b74229835d0d9a06042a084a1027219640d381fd026206fc45f807f003e098c5ca80a10da616f402185750fd2009401d4015807200242278453002a109c216843106ba038418580190d9a1b6436386d50dba07ec0b282570d920aec09c81310da2049414c8183031200dc0f686df0aaa06ec33985050aad07b615d8499040207020ddc3b5099900de13d81ba8033113c2168431061600e400480e1084e07b4398873500320b8417282e7044e14fc01b828f0a5a04bc39e822901861acc08a8d0b01ee1c9c39985130a0e0ef45a7422992a6360c4b04037884e00e439a842d0e62113c218830b001203840988729024200da113c42700721cd42168731089e10c4185800908a60d7409c813101261ca20f6c039001210b4070842703f607b4158813883db00e4004842d01c207ec213813103d907ee29f81f983f2085472541f9928a085c4b441ed889e10b4218830b08a6109c1ae817503d20a4c0e5874b0e9e0acc48683cb121d07a64a6821712d9072e149874f082a104c4ad4175842a088c0638ad315f6275c20a877681470a1c3a54019889e10b4218830b007200240708453084e0d743988735003204c43948121006e024e0f688be806f14fc4fc89df07aa244200cc039085a1cc400480e1084e10c415881390a7e07040418705035a213c45883cf1151005601c8009089e114c00a80191b2610ac211809304ee00dc39d86cd0de61cb439a82ab02be060c0c28187031205d40e5822b0272046409782af029a128c0418705035a229409e834b0b6627ac397856d014620f404a869e839700e439d855108a6148c297853b05a61a3c349867318ca072c38e81dd094a12cc263873682eb00e436682e105ca) (ReplayFast.packedGroup 6 0x2bec084c4150211024e21a808300fe0aec049410b81f2113c1858015012e088c55c836502361d9a07cc015090e0d8421884330856025c10f801b04462b7c53b8a51035e286c05981c300c201ec1c08ab9079a03cc64a86a719fa1b62059c711018e1b22051c0970446005424380a308562b7c53b8ad3035e0dd41bd8ab90386192a051c0970446005424380b301f201fc04181ff03820abc0514109850e1d3a051c223017e113c2298a7715a6364c5d680f506ba2ae457d841d15be010c1e680a281f3114c214835d15a502ce04b8223002a121c227845314ee2b4c44a81af1b26351c185836f1571025e00a80390012113c2298097016603840a38149086610a4032830b06ba03e46548aaf06de222a07cc7710ece1c2c2808da48167113c04b8015090e24c44a481af016614dc28081e90e22070c633893b01ea24fc07c8365084a1d9a07ac45309e102ce2278949090e1df438c81c318ce067a04bc01508a60f1c6c9842b0846025c0598931127e031449d80f5128214dc2078784818b017c0d7836501821dc43b5860b0a52092a059c523084610bc21584531b26005400483db016614dc3b88785021229b456581af08261c644e680c5026104261b2840f156102ce55c8ad315be0d94207876a812f114c6c980b315a603d421183c7002a114c53b8ab9012e2bea07cc4531262253449d8097835e025a07ac3db129102ce05980dd89be2502060c01f16e502ce00a8045035e108c2298d93078e0f6c26f8ae315962ac404bc53300be007c13b81a319be2dca04ac07f012707fc0e0404589be29ba00ac0390012113c229801517ca00dc0228d93085610b42178423012e02fc1ed80db0182085c5398a6d14d229bc24e84a304020374208840f138229ec098812f18da024c138811100fe02cc4038095030e1bec1a586f881bb114c22784a3093a080410e821717ca1b743c2876b09fa0d9c3c18877180209d40de86ff05d2060c09640c1817e2a5c5428a9f01822aac207876b06ce03d2060c453089e2aa4251849d040202fc5f285330a5e0abc04982d301820ba414781110232203c0c380dc812f005401b8645012d03d636e847f0f09025e00a8097006d026e1118a76808b005401b80450c8a025e53b82231261011600a803700720024227845301c2051c0a48433086a01942518a73042e2aa201bc0390012113c2298045006e03840a38149086610a421a80650e5a0c2c1ae84a31452220201bc03700720114398807902b22a6c1e7893680f3185453f83cf1265011601c844f08a610ac216842f08461cb4366803f01d21c14251808300e2220201fc7350d9a1cec00484530e5214cc09881210a52272201bca9f155200e42278453006e364c215842d085e108c54b84a30d9a1cd420780e90a662aaa01bc0390e62056400cc3771509005601c844f08a6005409a842f086610a421a830b06ba006424e84a30402069c3758061028e01e40a280370e621cd401f854d008a025c1e6895d0822244a04bcb0708222782022cadf167227cc140805f175500fe00a8433007204d42178429086a113c22980190946069c24e82010dd601840a38079028a00dc396869f076e0c2c39886590e7613ec39c8c010de6060c0c381890156162c3158c3d06e61cac1e583d508de257a01bc45306ba113c18580370446085c4a0893b127e242c20883cb0eed00de229835d007e010c01b8adf042a259201bc411006d010e489821513ad00fe4ae821515a500de3c287770ed61aa4152853d076e1a3c316837106e6017c1e6894912260f2414085df0b5604a200cc0150866114c214835d085e113c185801903f2050c0a381c3012e085c3fe8b4d116227e40d684110e25006600a843308a610a41ae842f089e0c2c01c87310e6a006401b82291b06378a01bc0150072051c0e18705035a27f200ccb0d16322c141e7841112a6050c4ef4015807200242278015006e0064022803f01ea038439880f903fa070c0e08c6705c60abc0c9809b084a1cb403f80c100861acc39580c305e6254a07cc039008a03d4398800901c2113c01b8019007e1cec00a8705035a03e45a688b112d20f346338b1881f31cc422784fb0e7211d4184822907aa0f3c58640f5807e00dc00c8039008a10ac211809b01d21c1404181ad1616047a04dc7350e76002422987290a6604c4090852913f500fe02280370032113c229803f0856108c251809b01d3114c15781390a5e0b4c07a409b8072011401b801908a6113c01f842b093a0054600873908461cd439d80090e5214cc09884ef083100fe01b80190072011439d8015089e114c0ac8731007e07f407481bf01360b74171819501f212743968c0108e6133c39c872b03ba13ec179871d14b2073c58e40f9807210941bc808a81d300e4398844f0e76114c0308385093a030460080e8807f00e40228731089e00dc00c873b002a114c24f8705007e30040d680e98d661ce406184fb08fd026e0fe8092807f00e402280150012038465f872b04e2045c01f869f077200d4398844f006e006439d82ab08a6127c3828c01035a06a439c80ab09f626342c54093855e06fa045c7350012114c39485330262024a022c03700320054004844f08a60114045849d093e10ac212838506f207f40df82af013614cc09881748117002401c808b01b607e2045c08b008a))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc214830b06ba1cd404b81430292021e32687f4808300e403d8731089e005400480e1016601ec04580c50a4600e400480e10d9a1cc4227873b002a1cd421b809706fe0e0418481c30e0a01a406186b3008204bc373811d010e215a020c0150072342c0208727049a09d439c84fb07fe196c5028237144101a649181b11081010600a8039022a045c07b80410e661a7c1de806910d5031601c800901c21cc439d80150456031439a8437027204bc04b82dd05c60dfc06c8927147e0f3c51d40d98072002407086cd0e620054292873d01b21acc06189250a6e248a06cc115022e342c07b86030a421442062c015089e02ca045c039001201ec0708731089e005404580b38cf6025a058c2d50129025e6b08a2714720f54490409594462dac4da408b80721ca4366873b002a00242298735026214cc0908529136901ee00a80390012114c211842f00de1ca407c81310a660a0414189b480df00e421786cd0856108c39d844f08a601bc24380e9094501be01c842f0d9a10ac3968015009e1c14041848f00e221b2027c1c3055e0252021c00908a604c429987f4802b00e4004844f08a600542438097008601bc39d804f035e1c140e1807b084610ac2178d930e6a1cb403f848903fe1cdc0e084d9055e1ca4098853305020a0c46489ef137e0d941a589e307b60c1c19c8915064a17fc00d8d6280f700542438043007201bc02781af0e0a070c030873b089e1cc40518c6701621cb4212843300f60dec32c86cd0d3e0aac04582af03820b840fa8201051e1c7439b8119039a33f2058c015090e010c01c806f009e06bc38281c301461cc4030873b012e0d842448737040213640e0845f052e0ae415786cd0e520a04141813d0b6216d430e86911a7613ec39c8c0108de1bcc39582f307fa0ecc19b818702c101be0218015090e00e422784530862109c21680930e5a0d7418581c30e0a06dc037404f97ca010c04b8015090e00e4004844f0e7602c4396843308561cc4070804f09f601e439c8381061211d40e186f30e0a06240c381b710fe180c3f040b18072010c39d8015090e113c244848f0e6e1c1410084d90386070415c82af007e108c33d8731014602c41bb82f30e5611bc39c84fb153d02c603c8a848087025c00a8217008602c405980f3018a028c0858882818b03cc06280b30162010c04b82150426085c00a83c7085e0f6c54280d9153d03ce0218645012d036600f836509d203cc3b8809d0da903160588043012e085400a848700720024218842d086a024c070810b108902c60218097042e00e4004845301662a5c6c9835d085202c2059c043012e00e40048433085602c607086448087025c10a8217007200240218433085603842bf409d816204ea021c015035e025c10a8217089e027405980c50616028c4aa836501b210245e382810506010c20f81e881b3005404b8217090e024c227830b042a028c4aa8365086e1dac0a289650822010a062c0b3002a121c04e809300c2025c10a8213042e114c1e38423085e020c03f81ff03820abc29980d906ca03143b889890da90366004842f084604c41a48097042a085c06c83db12da072c02140d9963e04244f040b3802a121c04e8093012e085c22980b3084610bc6c9808300fe07fc0e082af0a6613ac5a340b3813a025c10a82170146257407a83a0814700e40048da0813b00540d78097042a085c24380390012113c22981c31a8e027438c84890e2a028c059830b020e0dbc58380d912a9041e01c800908a6229c42880d986ba10a407040b3890e351c2298d9301660dbc45340b3890e070c21786c908a6364c45380d90d3a081c2f684d90bf22c1a051c015090e070c0d78d47012e085404e871909121c54109821702160d940518423085e1c4c364834b027e1c3c2da86911a76148c14185250e0e1c6c16984b10a95028e227830b113d027600a80390012113c2298427085a10d41ae830b01c202740858106813b212c1b7894e812f005424380390012114c04b809d014610c4213842d086a024c1ae80e1038629b449f81af0165027604b8015090e00e4004809d086610ac08f873101c206bc38281c306f60e04557893f07aa2b4a04ec097002a121c01c8453013a109c049835d038629b40d78704813b00e43968097002a121c004844f0e76122424787370e0a08040e181c105c60ae415786cd00fe03e4211867b0e62038404e811b127e24ec4a480f50a6e0f2c571411b802a121c01c87050386006c06186b3022e02b4020872b05e6291c50d88d8813b29a453b83d51261025e00a84870072025c04e811f0e5a046c1b4870510ee123c049873a823f00e40048433085629bc39880e114ee0f3c498409d812e005424380390012114c02f81af0e0a070c08d8361084a10c4219842b00f60e0407c873101c209dc157865903462e440e085df0bb20e240fa82010c4e198404e871d097a32042eb88e48237121c0e180390012113c396809306ca1cec24487370402070415c82af01f2108c33d873101c224ec55c83cf156103e639486cd0e7600242298735026214cc090852913b1025e00a8487089e03e404b810b10ee06bc6a38ca906160f6c44a81118446211a085c487036e0da46a3409781f20054243800908a6024c04b810b017e088c211842f010601fc0ff81c1055e04c42998a770086) (q (ReplayFast.packedGroup 6 0x2e44ee41d189c207420f6c4ed03a107ae26f8b0683d306bc06141e5872e030a0eec5f31561076e0d78ab483a301d455c84df00ea2ac204bc025046e025a0e5c4e1160107062768e3a837f09dc0dec4090f39047e2258d96802b0fbc3ff810d0029025e0088187012d00f619d8634806f014401b4027804e00f2079c02501e5030e02b811e8027004c06141bb80561f120dcc0570c3d0076012801c813b0aac04e40f580ba03d20d8c05f174106a6015858281b702e406d410b888a042a07ec0bb01f9067e02f81a08333017c1ab4193874a0c7a0c8c05f1739062e140820e82eb07341c98d7917b6333a01ec331031600f4639416f803e06bc2e185df172a05bc0d181a104ae079410b822105820a220b0c01f06ca06bc02f8b730c1618445b68657175e068c0d08497172a05bc16081e5053e14e412b8cb282bf13b4534415d850226ea0adc05f0fa9052e01989e680f301e457a4117822e0f3c1ea8ab0826f139456f411582962b1c6198a16822304dc08a811110c9056656884ed166d054e1c98cbc824b06b4092414b8296085410b8958829708fc48e414980b2015c536414783e213320a1c4ed04c104fe2eb872082730cb463f4137822a086410b8840824b00cc092412d839a31d40158bc4824f050403e412592e62da405740a780ae2e8201dc01103160cc401383e51b7e1744309823b046215cc2dd864f007630a40b6846703d6029c1508d6481f70ce407d411f83a2320c64e8bf8823b0044638406987660ff4034821f0be9046e0c381891019010e08d80431005046e0c38189106901e626f8adc803301e400c8a9e822f25044a483cb1275045643789391129042e1658544820f311460681068213062404b41078656310206dc14101b503fe208896e81f7116431a40f9830226b207bc10d01f503d60af815d024d03ce00889ae81d3000c000823505021722073cd1d102d038662687cf18a1037e47c84df11ed036654284df14fd031e30c86270d09031602c8d2081870cb471640b588b2180c2158c2a81670bb422a40b1870617e2057c1cf1989028e6d6803a807b332c01e4097977e05b204ac3410099024e6d880de81170cb40c38c18810f06244d1407b97c223b2038c547090212ea037c2c70886054a036c33b063d01ae24e8d4d094101a61fe82f307b101962678cc0809f115c23c404394ca06345014041835e321201fc57d02f900e60c38011135900de0d680171ad1005607f815a8013113c2298015007210ac216842f1b2600fc0048083094600dc02087710e3201c4436804300d900de2298039085a113c215803f0012128c21780831b2600dc00a86d50d92280450e886d143e0f6c51e8219124501062298039085a113c215803f0012128c21780831b26005402780411416283c1b48a431a8d01060278453007210b4227842b007e00242518037002a010427b8a3c808300fc00484530072364c2158037002a06c4032870b07b60da40204065807e002422980391b2610ac00a81b10e160dbc1b48a24809f00e4215803f001210bc041801510de13dc01b4043807210ac217803f0012020c00a83db0169010650c891f043228ca004c4530072364c217842d0856108c01b8009089e013c1578139090e127403285230a5e018403f82d3051e04640978041068e010c36b86e30daa0d2c21d82a506f9010e0208039085a10ac01b82a3027a16cc2da862d0d2218143b8877506960ebc1b84041807210bc2168423006e1e1436e82a51a1900fe22980391b2610bc2168423002a0024098853300861d3c0588095140e0a144d34039802a00e4004844f08a600fc2188427086a0c2c1ae80e1012e1ddc0208711057601a429f8093038501a6004807a808300fc2188015089e0c2c01c8009086a038404b87670db2069c0388083016900fe00a803f015e288201fc039001201040708015089e00fc6338097010e00da01fc0390012010407080b3089e00dc00a8453007e109433d80970efa1b643b380e700d2154415284fd02be01ac032849d0ef61a9c16e82e3055e30042f685210e961bf401a845f099e095c09b8723058207940c8403f807e00e4004804101c200dc21b806f010f13dc3be40698072002402080e1016600fc01b801503861c4403481b104322872037c037002a140404b86e306fe031c0e180690e31010601f844f006e0054229843308520c2c1ae8041144e28545158a250432246c05181430292219c4d5806505021044251876b188e287a020c429089e10cc1858015008201bc04580970ece1ddc1b38087016b02cc437408788a610a4219835d002a052c0a28086816700dc00a884104322192045c04108a610cc22780150146052403284a3016901be229842908660d742278037002a28645198a3104321274251891f0402028c37540418852114c219835d089e0c2c01b8015008228645198a2f04320f2c48f876701460dbc03640418852113c219830b006e00541b287710ed61d9c28080971472050c20889b2807f00544f24037802a00e422784530116010401b803f086610a4217872d06160d745048365141500fe045804100720054004803f0e6203845088917079e283201fc08b008200e4211806f007d022e00a80390012113c218842d086a0c2c39880e1012d01ee3fa81390261010600a8039089e114c03d87310082) (ReplayFast.packedGroup 6 0x71c5e987cf097d09d601280dc84e3130c3c6426f80be06bc12f426180be0982136c025123109ae0d68120816f02dc129426787220934310819884cb0cfc31a4221803e0f342b38c910786186c11042639a9e36e2033c18900660cac1c8831700ce334c30942618ac6365212fc189039e2e942ed85d916ce16ec2718ce481670efc3414009801202ca12ec0090fad096e0048cdc84b3002463e425780123042129c00917b90036004800c84a3002422a416f818217140b7424d839e0e44119422786ca089a0fdc189015104260198189003e07ec27c810884970cac6b88cc30c120e243288ca50971091e019801f039e0e4411d40a98aca2de42e780a8848b005c5bb8d0e847f10240cc423b80ce0f720dfce3913e5019602f84570a8e133c0328d6f0712071c13c85db0c4206940df835684730d940b785c50c4e030467a8d11172e0f441d8843b082d08de2ac82338cd20bda118c5751b1908be00482eb17e108ae2b189728453069c027842100e9089e6a7815284430d2c18d420586c208120b7c05f02dd087e00482ed17dd08760c38cf684130c94027420780122fba102c1a700e904e60048be2804f0cb462f400f801e041401340e78272318c073420380561892100c54700c907ee5d3832b18b107e65bb857083ef00c4011839f15b507a649a801b141903ce07989ba834b017c0d2410187de04020f2c005060d07462c880cc829b0534673412d835e04b20cacb6912e50636002830882a718a4308835507822dca09bc3e50b3104860088312823f137c41240f380ae016c46340f194d223640e68a4681cf061c4d140e3842a35b206ec05f002215e2068c365092d033e02c8564805b00b402c8152818708dc06140959aee1484139809481870a043ee40a9841205f2053c1d708c602965eb8218811300245e84081889e113460d407388ba01ca03cc2ed07e500a66828075071200a203ac47b08ae3072022c2350371008602b81cd11950016010800508c100a61b08cce804312a4002c00500ea0bec03a81d108b603c403a81d108b2081402280750152008408f81af008a01d40e880bf003601e462480e515be2dc42e18627102e273c19d831f0712137457181fb0a6a017c33b8565111a00a40fb88de80f3006c010811f035e01d40e884df103e0cec040816b0b8601e42df408180ea36aa03cc627063e0e240e8844b16da195c03c8361060a108c2168d9315a613a402f8c6b15f501e66678d2715a62e0c57a4021808a01d40e88459004229dc53882251c9a06340828deb14dd0086008804500ea074422c807905921fec62585c3004239a402f8dd480f306bc022807503a2116405f807915d2124456c80a516e20f3c2e185930ca901e6008804500ea063462585c3004201e402f8acb087e02045694079808a01d4605834e8043272c077802100ae1592022c04500ea039c0538079023e01d40e884590186250c04489488187030c008811f014e016c03a81d108b2137c5748c4b0b8615940128a508187004408f80a700ea2b7c1118daf004a292a053c07501e501e603a81d108b603c403a81d108b2081403a811f00b6011405f80790112137c40b408980b6375426f8dc080f3381c6ea881e808b011403a80ef023e01d40e8833b011203cc0d7845908b6272c0c9807909a20f6c1828425086610c41c081c3014e35dc06880c315d22b4c56f84c308221e8a061c0c3019e1e7c28087a4819f13fc27e87a081871e6c3cc84fb0f2d029e0e88459009a038c024820304d60652044c1d11a96046403a845b0f26022457784db15e1022608c81d11a961e4c0228075011234a44734089823207446a5879300ea272c47481d10232352c3c98075011204dc57c408983a20cec18f8389023e01d406e81af00b6006c1118b710b8616fc2c9862716da0d5c1a981a302420d845e780cc808b01d4022807503a2116c0f48adb03d2030c0e881e50036015403a81af019e088c5b88daf0b8616fc01085930c4e2db405381a301120d5c667812106c203341e383050676205a067c0cf03d3079400d807503d206bc26f8a1b14a107a603a81d108b60cba0f2c07501e6047c02a807503a211640f28dc115b2375440b833b063e0e2410e81cd1495079603a8201023e06bc06184e900ea074422c80b709be2ba47038afb03ca2bd40fc838914a2073410e411f80ea01160228a76818701d4061804500ea030c10381d108b2087c5658ad91706047c1c481e915b9087e26f80c2843b029c643821980aa00a466d420789be31540e840c380ea074422c845b15d22bbc5698a771706047c0d78af50712030a102ce1915b1080606e894883ff183c52541f988b2116c671832283ef074419d8d7281e7074422d80f1865e2b6a077cded11bd033e03a8ade8153033c26f81ee810304146f5407589c201d41b68d49010213b46028699015102060fb84ed0102267c25681d101de0cec05b882f12ca00446af40ef9afa2f2c4cf408189da07dc66c82350b9e171c2dd84ad0312350401781d101de0c94181833b115a20bc0798081185103be2cd832107be03c4077814f020622b447e81f919fe2ce463b882e83fb0cec5e541fb86ea0bd20fbc4e103ed07e600283e7165507de03a84ed1a4907ce00d81f283eb062400d8b771c6107b62738b1283a307b40e88075162107ce0178c6083e3))) (q (ReplayFast.packedGroup 6 0x51a011c0150506008c036816302ea37cc00d84ed08220174002800b03da099e04488e483db00cc0028b8b07ca099c45b417582c601b46f98033061a13b40ba41c1872221520bac41100ba001400580891a562e720b1c0df00db00cc002800b00aa01b400f801b02c60e4c0e0817503da053c03d823517b2073416d41ed9ad607b4119896283db001406385df0a1a372a0bac1c10022007c002800b1562205c04481748383006c20880f3026e13b40bfc005001602241cc41639a4601b40acc01b09da03b6002800b011205fa036c0550066001400585670c3618a407680ff01120564342839300da29fa0acc39300da117c54e802d1a6a0fec1c9803300aa15745ea85670c521594336816281db001400581591596139c59d80ed0353022459b417f95a22b2c269839b0351008e00a8023053e0b8407d88f0804700541418023053e0174002800b02fe004408e81c101f60a9c0f68323071223ac159c089161d0a9e002800b0397022455b41c180220acc17d417f802a0a0c011829f054e072c07d81c102fe2ac20e5c2a700360bec0e584ed06b6096403d848116510a9e015805d0ace18a415380fb05a635740f68d8b101107b61ef82df09da263c1f781ec85a7204455881c507122152153c02b054e0ace6ae8ce885570e5c60142a790262ab455f89db0bf10a7e018800b1c02081c0fb402380460ba407d8b248047002c0188b210046081c59a429d830e0094054428f89c222f210cc02b039a0a041478ce482472ecc6f240e980aa0a9c4d281df039a053c3c840c384462b4a03dc397014d01b60158055039a0b4c4dd81231739005600a82191be5005610c806d00220a74707828300da006c10c829d003e094c001800102322c0c53f8c8d12a2030c14080e916261f740d2898f045a176c00a80f7176a01ec2ea41b58b9e177c14f87b482eb0e4c00184590bf2031c1b085df06a618840da81cd02ea0a7e0b3819e836b06d454e429d80da086414cc25305350866036825302fd06661c981cd033106a60eb82190c2e373a0ccc15b0332059c3108b670f6906162a384810f3a109c298417f89da0afa0a8c139164903ce27684110022005c00180011352075c1cb81a90c42053c0a88bb516ce19a40478cd7174612ac1dd8185030602ac27286010b1101b60bf8df300da0a0c0bf80f284e7150c56c40f39a4600cc1c980f3052909561738b5082c7075c13180c50956023c1b2840d02c5013e5b7804f064a1eda027c04f05f209cc28f40f3823207340c882d3024603ca119c48104b108a60c0822882ff05fc6f64209956e0aac55941d3952a0a745a041b3959a1324536417f850601b407f85d281db3354336803300aa15641cd81d70532313c13c822d07be1304076851282b333542ef83031c46186c66a85cf0066125416b802102fe060411681b302b2133c0278bd3063a12e20d9c03305ea2b440d98ad4836b075c11941b387c6082418c406d80da046e09c8e0080e7138447c406d9bda0bdc039829f00aa00ac2b386290ac216a42b2865d0bbe173c2e18283060203d415983051bf621541c4838d072a2e7c036811b02d606cc0da848d13a233940fd846508ce05f40e987c3080609542fa430580aa00ac18242b385060c0402a802b0ace18a42b285df060e0f846fd82b314d10c1e02a802b0aca173c182c305039a33940ae8ae4860b2a8c0fd8a728603015401585650bbe173c1808dfb152206245bc831114d90c060158a9309922cfa039c0550056159c314828308be0c0417682e313520c1403983e10f1d01ce26f8b5b00e60222182c9db19250c0e24a8dfb1a050c0602a802b0ace18a42b28301060626a422c82eb00aa00ac2b285df01122cc46fd8a8a8607177c5918dfb150d0c0602a802b0ace18a46f484ed155a0f8456142f785ee394402a802b0aca173c0e6815d19ca386217bc21f0b010bd627384e116890bbe23e825085d3397c55742e789c22b72172c2831a460b8e14185d285c3380c47940879232021c19a42df846a322216ec29715b50b6e0448a9c858f2b0c4098ac5035e0b1a16cc19d1af10b5e50d839b035e080a163c025030e30945e089728407073c015805714360b4c2ad80210ab2150c10181ab058e19bc0c28bb51ab6165c67742d5835a373455b42d380ae00ac0e6858485a3006464840af8bbe02ba167c93503ea2a62166c18712563092165c1a7185a012a161c01f1c810b0613d8558857f007c2f942bd803e29a215dc3e5003600cc6278dd103e50ae62768930856f00cc00b85590aea061c1968121062a004a15ac4e112010ace0fd8a808563139444b42af89c22d2a156c08916910aae0c4827a855306bc090422b80b608aa153c80d11aa047455242a3842e09b214fc4df16662a340d78a8d143623d214ec1890041032627680c88537007c558429395b2223446f829314dd0a6602a8202832b06546ba411d830e04744814283890a0bbc1418250852f06bc50d4293802e06b40dd42918722313c1e18b9c851f2da40d2428b86c20c940f241d1803e00cc1c88d63173a098c5ba8c4f0ac20ca4193843905e62fd40e84289865a379400e8612850f00cc1c8805f003606441e18c4e850b0d9c0d686b6850700146bd427f87062bf20a9c36502a509f60d381c7033d06fe5fb81be84f72d9c5b78547090200cc5d38d79045a) (q (ReplayFast.packedGroup 6 0xc403680fb14d1029e01580b9059d00860108a7080db02ec5358a6d12ee0f9469a402d92f624ec55980f103e50026004802d014e37c2016c25300da006c00f8009050600540df80a7019200b405a40c9814e032403640c7839a031c0da402d81be25440168b0281bf005c00f8c5a8193007c53f40b5814e01b400f813915fd01de117882a80db002403b806c808300cc071805f09da353c2b280070c22170c2bd804080ef01dc05a40c5966a2cec1008b36816b374c00440a789da002204ec0bf06ce0b4203bc00900d3073402b802b137608340dc404f800e15ec2b3866706d206dc24b8b7500ee085c04e4041835a0d9c2ee807718ba33d410b821302760ff431f83d680130a0c00a81bf0012094c020402d82820734000839303321024016867c80870d841f28b868083006c00b801f0002236455788871276050409c8aad072629a40788199081204c4016c12f04ee0532011c4810a8e19d43ce400981de008c0048015037e00b456c8189005601045648a6f039a06ec67281a70b9e171c2e586270b762db40d282770f3a10245cb829315be0d846708cf11281010656c81890056175c67285cf0b8e172c31385bb16da29bc0d2827715be338402082930cfa2502020c409018a2b72016c02d0043062401580211c9d00b60048e1c8047002414188dd159a0624015802114d900260208481001200b400a852300461ebc3d888cd11c6239c12c88df00862362011c009014e00240114041801200b4141804f061a34ac03488e5119a238c0e781af00820b341b083650fca17e446c406980d2029e16e8a6e80d301a403dc29704062bb2034c5d700b200cc53a8a73044e29a422c8236809f0024016804f11ca236c46688e300be073c0d781b10bbe17642dd8c250fca02d465588d8809f00b400482830bae04e45618d2b14d60104163836106ca17e455640238046393a021c3cb02dd008e14b832e801300b4141807b0012010c46f8a6f072601642678457039a09e42ed86210045010e02180651c9d010e0a180590726013c2ed86211c9e0734011c1a1040a333a004c45708fa01a41418015037e00b403d84cf08ae11f4021825b04b201c425c8009155a071c1c48a6b158e0f2c046836100ea069c011815b051a06f2046cb81199d01ee03d821f075a34ac22b847d04a223940ef88cd039e1c8203dc07b061a0eb41c9845708fa09440ef813e80f70154039c45708fa01a60048abe80ab115c23e80090c65010e22b847d00120322016c2830a69008e2f783a91a090056011801505060154021802d00d201b62768df080d301a4008801b003e00b4019805d000a002c1c984ed00da06240398235029e01ec66c85cf0c32161c2cd87b7011a03ac19280a102060124052c089105901ce002800b1ad601cc048c08912c501ce0028cd7018e173a036c0050016388403d82ac80d300b4019805d00d207ec15a406980ba00cc2b285cf005a00140058d5d01fe01b2016c03300ba0014005802d003601a446f84111c3e0f945c5826680d3006c002800b00d2370456c8189014a01be0448adc80d3006c20880f3026e05fa016c02d11be0174019855d0b4e15942e785c31a9e18a4002800b0062070407a8073031238546728b7902d6093c16281e300de376c1f289d309be0c946e4838f173e0f1c034818d0f6501ce04488fe805b029c016832500e60e4c02e8d4f0c520014005803108220d441b081e50395010e0218df3008602440088017003e000400a802309da0014470818911b6037c12e88e481bf236c002800b04a203b40ca80de81db1f8c4678d151075010e048801b050600540118055000a010c27680ed00f613846a98b5081db388410c8dca8087024400d8283002a008c02a800500862b646e08189014a2b7412e8abe814b0e5c0eb80a519ad010e0488283002a008c02a8005001603cc02181890112078453a812d15d903a6002800b01122b12021c09105060054011805501e6006c00f8e1101ca010a048c283002a008c02a805d000a024407480ed11e623ec1cf81fb11da009401e87e681db13b4074c8df000a00c447080e901da009446d88d9007a1f92076c1890822017400285650ace15742e185cf0c52169c0b58ce5034e03b42b88b9703360d8409484df026a020c41f40ed91a2097446b406f858a01742ae85a7082223340c8819b025613942dc806e81d3238401888cd04de037e46c822f11c502ae0c4841100ba15942ae8b79173a170c2e7865d0b4e139426f816b19ca05f407a82a103aa0724253824f08ca119c2a9840305f9024614180150046015402e8005001600ac06785cf01223574276806d80da07d466c8dca80db148c03682ac814f00ac56c8189004229ba048c01500460a0c048805480870054002800b0112008c00a800502322cbc58b803d02ae010c0cb80e8812301cc0158005011e06240108d5314e9023e0028d5315cd01ce02e802b0ace18a44d4827280ab01cc02a80df000a002c04781590351023e00d80ed0736029c2768e2880e7015400f80111752001455e8aaf007a205202ac08f00e6001402a8d530056074a02ac02b00aa15942ef85430a1a2a42047c8dd00aa00ac2b285cf036501b602e802b0aba2f542b38629019e19b42e781d7072e047432f85950556024404784ab095e060c08583b50d2e15b433980ab0cee) (ReplayFast.packedGroup 6 0x15c08c806b05da304c1e68071004a061c63d8565000e173c00e8973064a064c1038aec80e3148c3d487a7043e206c0b7816080d7017c409811504d9013e2768041002a29ac17688071262061c1e6820714e60d9404d8c148083005414180f509da00241418abd102a24fc1768025030e0f341038acf035e30942d785bd064a2d9c0c9897315a100560048057002a04e4172804101b2017c035807115fe00cc027889b028202b40498127034e0184105898e809f015c00a8139008201c457f806b05ca036404080bf023200cc02f852309ce15640278b13049a2c340328b0e80e313b4035c04103b90186215869480830b940048057002a0274030806b00e20464020803300be02a42708181115a024c6a1804a80e301ac03a806080d713b4030c09d05ca002402b80150232148c03887c90f8e01844468093070a2b6c11c8ade80c3002402b8139157e00341418061035a0a141b380b515ba0194570806b13020fdc12483e9047a1d02035c00d08a2020409c8155021a1ffc03580f680e30b9404e80710029024e0a08b8e80e3017c02b8009005a00cc0468d4f02a6139426f829115de01c40a0810e80e3225c032889280d7133c1f88071048601ac2158092814f0f1c67640158186005401980a701b2017c0718ab112a2003422684e70aca15641268b130b862c3c61780651619038e3c780a780ae030c00a80370012046404e80af014e033602f80331a9e159405484e10c22170c0c08965042a30bc5ba81a7019a012c2108afc819b00cc3d688a903a203ca053c0af001a11344a0805f006615641268add008e2dd40538e48815f017c27680331a9e13941488153005625144a58065128d02767288294806f00cc01b80af013a29fc0718950813b00cc08c804100a6027449a40af956229bc4a08367035a169456f403789da014c01980af14d206b46a78565006e18a42ef81c7039e068c55b82770046382a057c05306ce0334046c36700a600cc6a78c910c520f044dc4015802a046a03ac139195901b609c8abe802b030c004807509da02bc02c800901fe015c08c83cd002a00bc0368139015a25f45ab8389011a0d840a2807e80db2224429833d17960ac200ac3cd00be00242b28567192201b42e1861106c2317c1928015022103fe09c893c815f13b403dc13914d501d607f807509da014c0308aad192e0cf403d8bcb1c1501d60d6805306ce13b405783cd1922317403a8610815f0d9c0d68053127a325c2ce80af128d03fe0af805306ce0ae41e68c5d0c16188c2768a6b0d160712061c2831a460a0c0f5828300ae03d4004815101fe00cc6ef8103042a030a081c4ed079a222c05680cb064a3714607897f07122d5a065ccff0096040c0c080cb1762268a085cb751736324207fc03301fe256c0718aca81ff00cc6ef80e3018635b207ace4514d903ce05388aa80570f34110802a819b00cc168408782722a22036c05f0ace15845ba8c910aca18442c881ab06c6170c62f80cb019a101409e8caf010d015e036805704a6007c6fe40f18a1a09342ed40ef88b20bac16d406d84a601b2076c18700660a2410a803f01163604073823506d60f4c1f540eb80660e44091897281bf016c413829d15950346196821c819f0cb40c38033125a05ec10885770b9d03260c381ad1a1e0b342de81c716de34141c48de480db01b402b8283037e348c02e80c914fe031c55840c9850606fc02b806d0166348a05ac38703861c32059c05d0066148c2b2866501660a540638adb035e36bc05a84f701a1031e01985650bd6177c0ae80a9079205c40b2818a816b01742b386290aca19942ef8365089206bc6d78d1119161f243e380d1054a0e3c1c5832919a102ce019805d0ab2115c14a87d1049a019412a40a78ace18445ba822916f101ee534888705aa25ea036c06d0272015c656406d827201b203acbaf0ad205ca036c057157d01a61418aca80af13b412982bf050606fc727805b005a353c314805705d611643ca826903820d842fc8089103a08bc1548aec80af1e5402d80330aca177c6a7862908222e7413481c109ca01141c48361156e2aec02b84810a8e2ad425f81af17f9016609c8aac808b104402240579a0a09f403a4045806600ac5cf82f30165010e0e08a74805b04e4319402b8066353c5ce863b0c220f141878c5e80430a0c3ca401585962bf2004c021002a06fc00480b90056006c14788b8805700841418015037e002405c80bb0056237c45d88f711860854017823511a6305c2b285c30bd6083c24187de805737b4010c015037e002402180210056006c05c8653128100ae01584ed0036007c00180b901761fec0168189025a08bc41c402b803613b41124021808600ac1418015037e002405d802100b2015c0e685650b9e33944cc804515b101665478059014e29ba010c04309da00ac0108057039a15942e78ce51c39010e1418015037e002405c800500d2007c00d804312a2395c07d8957018e07a2021c0110036007c05c80bb09da24ec49f87eb120a03ec2fc80430c1901a61418015037e0024036807b00d202d402c8a8e816b01ec0158005001615942e78c3508c60b6a03dc02b000a2b2c06785df14de37ec0f08ada80db0a0c00a81bf001213b40a480310056001400585650bbe01b46fd80b501f602240f08d2b00f502d61778ab480db)))) (q (q (ReplayFast.packedGroup 6 0x2baa010c0311566124420880050ac22e7c5ce863906c20e2418583c7078a0f7c0108323132500865608d0715d5001e27680068033005c457400784a60afc010802d0032137c55c8007005e017c26f855916de395409c8ac6803300b40108007001202140f387c314d201ec1f280270032371c083803b10ee06fc49883610126201a016c0131c39001e1298006803b01440fc4007805a004c0048021000e009c00e8a6912f6221c020801b0022003449d8811021a34cc67f4043806636545ed81c08083017c01980130012010c0df804f12760a1c0204043806602ac020c55909ca082455d401d800e0624010802d006600240338019037e007402f84e508d22dbc5b38d8f1c2a0f7c1168c51130e09ec4c5401d805a008400c81bf000e009c004897710ee0074403805500d5006600f8018804f0624013804114d1009e0138e4e800f00840168033002629c44c18ab300be007c02281bf004e223c02180071031010e004815500262acc00f800d015a02640e380f91a66012a013c01f011900760aa801f006602b45ab80990712071c11d401980ba011200ac6190c4e0162009c01505ca004c00480430032005c00d8011003a01340318027037e02ec05c8072804f1384013823316a100de002800b0121009e00280f0803b006400d801f002a004c0268a7f003a07c44a8401d803e006c6b58005001626441594019808600cc00a82e500260024013804d006e06fc05d80b900c2017c00e80190bf210ac3014061806e00cc5168979046a00fc0c08187101617e419f8361009621f4029826301dd00de019805d1a9e186c3148059018e03ba013c043002a0b940098005001600240268061037e02ec05c803700c6017c00e8071004e13840668b1080e3124c06687f680c700540268cc680c302cc71d404d89da0052021c013002a13b402180fb1959010e2768cad09c20e7c588401580860b94009800900c200bc0388077002a2b7c53781ef00be006c1118063010235b40d78817111a02c456d4015805e039402e811914de02f400a8603067e034c0268cff03020914446407780e2002400982e500860184017829b00ee06fc05c803715be29bc0f78ab1111a045c02f82230216020440b407781662ac2039c84d0fda0cfc6b94071808601c407d8abe80e3010c558801300862afc03981f680c300146e0803900c22ac456f822304da099440b40618072370400d806101663122030cdc10036312455f80fb15622b7c111858f07aa09b44468817067a032a02cc391196e0a2c18b404385ca004c002800b00b200cc0218e4f00be01c40df80b91826006c4e9839100c101c602f83e500660196002800b08222e2c030c4df00c1010e02c82e50026375c0198005001610440218e1f0036137c0c8839100c3022457a404380660014005808900850166009805701f618ca02bc0310be5010e01c8e4d118a006c2b38629008500e602e8d2c8057016c0634029839e0e440a540278fbe073c052401d8022061c6668033054600e42b28559038e173c5b78ba7045a03844cf40198fda006c2b285c3185e01da00ac81708b20bac03781cf059a06bc1178ada8027094c00a8013003e38ec27680158026004400f8e1300260b0c00b801f057a2ac4141800900ae2abc09c8aad001a29040a080ad012601f41b081a70d6e139455b8abb00c201e45e98d131842147463681848027002402b8283002a006400e8029030e004c2768b0314fe017c666898f009e00ac44d4013830e009402b8283002613b404b8187004a04e4544832d00e221f40138361011633d410886090462036a009c4ed151e04e4590832d0056228c01380cf06c2004c0ce8d3c805313b4707401d802a00745588283023e2abc02c8a6900be048401481da808304946878ab709ca16f413d8aba8053017c0908d4f0072069c31481c7039e00a455b401d8032005402b800905060074036881714de2b2c02080d115b501060c380eb15ba0324032888d15c234dc0278980803b015c00e8025004201040038054804f061c012814119e201fc0d380a101463092003c05f065a001c34183bf0c0e009a02ac00900aa21dc038c053056d0156027897707ca27a405380e6809f05040aa841f025d010603d805f00aa04840d78139158500ae028826a803b013c00e80d700be00cc6a784e50522054c410881d00ca206a00ec0570232201c40980710796207a00cc0150506007404d80191606254453f8823042a010200cc2830032383c015809d042a0a24045834d04d902760c38033126a025e02f80a88057256c54787db0fb208541448097125a0e2407681cf0189006600482831c1e061c015809d042a38c413685c300be171454482ed040e2a6c00c80c0813b0a0c004802b126a017c14e402b830e00944ad8a8f1642085471882ed012e16f459d8b6712e600ac59b409b803a00541418817159629bc02f89410103061c0128047808e2de200ec4ed003900ae1d28193011211ac25c401d802a00740158811004a061c49d8a6900be15942e18ce11571010602f826c80570a0c0f5401d802a010400e84ed005602bc035c18712620f34144802709ca0e443048a7904f629d2015c03301ae017c01587ea803b13b414180f5006624fc1e6804f030e0cb400e85af0b8e0b64003404f850620a2020c0150082013c276805f0012) (q (ReplayFast.packedGroup 5 0xa64003801904a62ac200cc007001a004c56c8283159629bc02f8189003200bc123832b15ba33e41608ae08043094c4a8401d84a62c0a007c25314fd003600380130506003c019800d15b231245658dc10312017400d8046801b003c009800715b2094c558832b05060624186801d032e0d1437b800c803b2b2c56c8a6f04a62ac41238add061a2b7c08484db045a2b842a380950a1d003e00380130012003c00c8a6f003a009c56e401d9b82006c624805d15b2098412f8025034e06b440b888d015a36f200cc00700d9003e034800789da008400c83e5005e0b8c00380050016004c004802d006200a400d800f0072022453a881d00be007415d8d0080730084009800705c60064016828300620f94014800f003606241868009094a0e441438c530296201c02981c710ee0e9c5bd402983120f94002800b044a00a404489d480631fec5388287011d00b600c802105c6001c017805d07ca019200cc021005e0b8c0038031000a002c00c802d01d2072c044803d045e29d440e80dd15d900b600382e300420064004802d037e02e401c801b031200bc0728031000a004c252826114d629a4020803d045e04140cb811309a209c453940398062001400582251276022411789d504de20e2016c41100ba00bc002800b005a00e40748089007a29d40228011103900e601882a6805b00bc0188005015600440168633007a08bc0258040805b00140f08a6904de2ad200cc021005e0b8c0038031000a004c00c801b14e22acc560805f0ab22d9c047802f12e6061c01e8818803300c43fd8a7115822acc047841100ba00bc002802d12e608ac2e785cb002200643138b6d172e2e941b081a7061630ac04180d50fdd00b626f81cf082200140c3802d02ce067c2ef8627172e0d846158836805b01740178b9f1b9a0d840d78c2b045e20ca010c4ed05c6001c002800b0026002401c8021005a00ec0df82c91c9a02ec1438089130d00ee019818900720214208803b003615940558b79135a13942e185cf043601140b58e1503c60b1412081d90bca17c201dc8c5008605fa016c03300623844559801b1a9e186c3148059011d00861718007000a004c004802100ae137c0168ac7007606fc72680bb007a08bc3f98275130900ee00d8039082200ec0228025000a00f4013822f103a012e137881a808b06242b28561173a170c2e785a9071205ac67281c70336178404f403b8072001401d8025008300f4403403b882215845cf8b9d0c720d841c4830b132e0c8a016c8c502fe08bc1378d16804f00146a94021807200c40028e1100362acc2728021004a009c4c9803d0ff1009e560881903fa) (ReplayFast.packedGroup 4 0x6409c4025804a00cc00c800b000e01d2012c0230032002c0038025126a009c01481bf04a629fc6bf8067153a0cac0c4827b049616f4304836702da0bfc053887c805301740fd4027810e00960c4809680470a0c003800b1c4e002c00c800d000e002401281bf0046009c0198086804f0024003800b001a006401281bf09ce0624718802312f205542de8b6716de00fc672822d038e2a8408080e11511008e0c48e310b8217a42e1862709ce085402f81f5004e071c0bb81cf041e09dc0118c4d02660e2411f40239342008c4ce40278b7e2db42de8b6702f208340d24025831238c42e085e90b7e2db410a805d03ea00cc043805d004d006600584e1003200340c4800b000e0094483828100b600142af81af03c2266a012c00d0312002c71885bf16da00a400580070506265405d81bf0a1a0092014c00b031238c42e085e90b7e2db42e18215001a001c02f856504da00cc01381bf066602ec002839f0fee00f44c740278502063c0c5400d801a002c2708019800e2a7a006c00b09c2062466680070506017c59c400b8016001c537400b8032001c00980090506002c001801700220a6c5658ad9111a205c0138add04de097c56d81a704fd002e003801315b20064002800b001a001c141802f159609840374025800a002c0d44019800e))) (q (ReplayFast.packedGroup 3 0x2c42000c1bf001a004400d8017003e002c003801300120004010800f004604e41298823131e226c08680ad06820122000ccc70022006c00f8003000213840118d6b006e001400a85df0a19001600289710039008e11a8cd90b9617345b685e9079205a40c5401d92ae1fb401e8950801b003400cc00b000e004c157400d804a001c1418a8f0506001c01280271642008c4ad800d132a00640c480090052209c086801d16060cac015815501fa33ec07b402b804a001c141800b004e2c8401581be803b0bc400e40298506001c0128027164200344ca802312b6062400980350662065c06f81bf016e0d1437b8256804f) (q (ReplayFast.packedGroup 1 0x11840008004800713b40014005918238d2001c4e10742298451c800180320a0c003800b1c4e003400d801f0016001c0008003017238ca001c4e104a6) (ReplayFast.packedGroup 0 0x280030001001600181fe8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22731 : (runProg 6 (evenMask 217) (s22731,get4 s22731 0) p22731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h110 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s22731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6807 u83 83) u89 89),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1242 96),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2255 48),Z3618⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z6977 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1483,(R Z7646 u85 85),Z1483,Z1483⟩,(R u113 Z2718 113),Z3863⟩,⟨⟨(R Z564 u67 67),(R Z7160 u122 122),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7738 u122 122),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2965,Z4306⟩,⟨⟨Z989,(R (R Z7346 u89 89) u105 105),Z989,Z989⟩,(R u110 Z1968 110),Z3380,Z4686⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6837 u89 89),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1325,(R (R (R Z7519 u82 82) u89 89) u122 122),Z1325,Z1325⟩,Z2341,Z3663⟩,⟨⟨Z353,Z7000,Z353,Z353⟩,⟨(R u32 Z1530 32),(R (R Z7671 u85 85) u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2783,Z4006⟩,⟨⟨Z628,(R (R Z7208 u82 82) u105 105),Z628,Z628⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7769 u105 105),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R (R Z3104 u108 108) u122 122) u128 128),Z4392⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z7381 u105 105),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,Z2016,Z3434,Z5492⟩⟩,⟨⟨⟨Z185,(R Z6903 u82 82),Z185,Z185⟩,⟨Z1383,(R (R (R Z7567 u83 83) u85 85) u89 89),Z1383,Z1383⟩,(R u48 Z2408 48),Z3716⟩,⟨⟨Z471,Z7060,Z471,Z471⟩,⟨(R u32 Z1574 32),(R Z7699 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2840,Z4110⟩,⟨⟨Z702,(R (R Z7241 u89 89) u105 105),Z702,Z702⟩,⟨(R (R Z1865 u104 104) u108 108),Z7804,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u110 Z3204 110),Z4492⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7423 u85 85) u89 89),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u57 Z2089 57),Z3493,Z6347⟩⟩,⟨⟨⟨Z247,Z6941,Z247,Z247⟩,⟨(R u32 Z1432 32),(R (R (R Z7615 u83 83) u105 105) u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2647,Z3810⟩,⟨⟨(R Z510 u66 66),(R Z7122 u89 89),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1645 96),(R (R Z7716 u89 89) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u57 (R u49 Z2902 49) 57),Z4178⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7273 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1924,Z3323,Z4578⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7450 u122 122),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2198,Z3525,(R Z6719 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6819 u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1258 57),(R (R Z7502 u82 82) u85 85),(R u57 Z1258 57),(R u57 Z1258 57)⟩,Z2295,Z3633⟩,⟨⟨Z319,(R Z6983 u89 89),Z319,Z319⟩,⟨Z1489,(R (R Z7653 u85 85) u105 105),Z1489,Z1489⟩,Z2748,Z3874⟩,⟨⟨Z590,(R Z7185 u122 122),Z590,Z590⟩,⟨(R Z1762 u66 66),Z7747,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z3031,Z4330⟩,⟨⟨Z993,(R (R Z7350 u89 89) u122 122),Z993,Z993⟩,Z1977,Z3392,Z4722⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6860 u122 122),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z7526 u82 82),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,(R u112 (R u110 Z2378 110) 112),Z3670⟩,⟨⟨Z378,(R Z7017 u105 105),Z378,Z378⟩,⟨(R u32 Z1534 32),(R (R Z7679 u85 85) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2808 u51 51) u53 53),Z4030⟩,⟨⟨(R Z643 u9 9),(R (R Z7216 u83 83) u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1820,(R Z7778 u105 105),Z1820,Z1820⟩,Z3115,Z4426⟩,⟨⟨Z1096,(R (R Z7400 u82 82) u89 89),Z1096,Z1096⟩,(R (R Z2025 u104 104) u111 111),Z3446,(R Z5987 u89 89)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6907,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7580 u83 83) u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 (R Z2471 u46 46) 48),Z3756⟩,⟨⟨(R Z480 u9 9),Z7081,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1581 32),(R Z7703 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2864,Z4130⟩,⟨⟨(R u110 Z716 110),(R (R Z7245 u89 89) u122 122),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1871,(R Z7819 u105 105),Z1871,Z1871⟩,(R (R Z3260 u111 111) u128 128),Z4522⟩,⟨⟨Z1155,(R Z7433 u85 85),Z1155,Z1155⟩,Z2138,Z3500,(R (R Z6507 u89 89) u105 105)⟩⟩,⟨⟨⟨Z261,(R Z6951 u82 82),Z261,Z261⟩,⟨(R u96 Z1446 96),(R (R Z7633 u85 85) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2652 u50 50) u51 51),Z3820⟩,⟨⟨Z522,(R Z7126 u89 89),Z522,Z522⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7720 u89 89) u122 122),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u57 (R u49 Z2910 49) 57),Z4210⟩,⟨⟨Z900,(R Z7284 u122 122),Z900,Z900⟩,Z1934,Z3328,Z4598⟩,⟨⟨(R u32 Z1212 32),Z7460,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2209,Z3559,(R Z6750 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6829 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R (R Z7509 u82 82) u85 85) u122 122),Z1307,Z1307⟩,Z2313,Z3641⟩,⟨⟨Z326,(R Z6987 u89 89),Z326,Z326⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7661 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R Z2755 u50 50) u53 53),Z3878⟩,⟨⟨Z605,Z7197,Z605,Z605⟩,⟨Z1772,(R (R Z7751 u105 105) u122 122),Z1772,Z1772⟩,(R (R Z3049 u115 115) u121 121),Z4342⟩,⟨⟨Z1015,(R Z7363 u105 105),Z1015,Z1015⟩,Z1989,Z3417,Z5194⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6868 u105 105),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1368,(R Z7541 u82 82),Z1368,Z1368⟩,(R u112 (R u110 Z2388 110) 112),Z3688⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7028 u122 122),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1549 96),(R (R Z7690 u89 89) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2821,Z4062⟩,⟨⟨(R Z669 u69 69),(R (R Z7227 u85 85) u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1828,Z7787,Z1828,Z1828⟩,(R Z3153 u121 121),Z4442⟩,⟨⟨Z1105,(R Z7406 u82 82),Z1105,Z1105⟩,(R u48 Z2035 48),Z3454,(R Z6127 u89 89)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6914 u122 122),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1418 32),(R (R (R Z7585 u83 83) u89 89) u122 122),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2516 113),Z3761⟩,⟨⟨Z488,(R Z7109 u85 85),Z488,Z488⟩,⟨(R u96 Z1601 96),(R Z7708 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2887 u104 104) u128 128),Z4146⟩,⟨⟨Z738,(R Z7250 u105 105),Z738,Z738⟩,⟨(R Z1893 u33 33),(R (R Z7827 u105 105) u122 122),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u48 (R u32 Z3280 32) 48),Z4538⟩,⟨⟨Z1164,(R Z7438 u89 89),Z1164,Z1164⟩,Z2150,Z3506,(R (R Z6523 u89 89) u122 122)⟩⟩,⟨⟨⟨Z267,(R Z6958 u82 82),Z267,Z267⟩,⟨(R u96 Z1456 96),(R (R Z7637 u85 85) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2672,Z3827⟩,⟨⟨(R Z538 u9 9),(R Z7134 u122 122),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1712,(R Z7725 u89 89),Z1712,Z1712⟩,(R u57 Z2949 57),Z4254⟩,⟨⟨Z941,(R Z7300 u105 105),Z941,Z941⟩,(R Z1948 u46 46),Z3339,Z4614⟩,⟨⟨(R u32 Z1219 32),(R Z7469 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R (R Z2236 u105 105) u108 108) u111 111),Z3577,(R Z6761 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6833 u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1317,(R (R Z7514 u82 82) u89 89),Z1317,Z1317⟩,(R Z2319 u46 46),Z3649⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z6991 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),(R (R Z7667 u85 85) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2775,Z3885⟩,⟨⟨Z618,(R (R Z7204 u82 82) u89 89),Z618,Z618⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7760 u122 122),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3077,Z4362⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z7377 u105 105),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,Z1995,Z3427,Z5440⟩⟩,⟨⟨⟨Z161,Z6880,Z161,Z161⟩,⟨Z1376,(R (R (R Z7549 u82 82) u105 105) u122 122),Z1376,Z1376⟩,(R u48 Z2402 48),Z3703⟩,⟨⟨(R u65 Z437 65),(R Z7042 u89 89),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1559 96),(R (R Z7694 u89 89) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2834 u115 115),Z4082⟩,⟨⟨Z692,(R (R Z7235 u85 85) u122 122),Z692,Z692⟩,⟨Z1847,(R (R Z7800 u105 105) u122 122),Z1847,Z1847⟩,(R Z3181 u46 46),Z4458⟩,⟨⟨Z1119,(R Z7415 u83 83),Z1119,Z1119⟩,(R u48 Z2048 48),Z3465,(R Z6221 u122 122)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6934 u85 85),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1425 32),(R (R Z7594 u83 83) u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨Z501,(R Z7118 u89 89),Z501,Z501⟩,⟨(R u96 Z1608 96),(R (R Z7712 u89 89) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2892 u104 104) u128 128),Z4162⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7262 u122 122),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1919 u69 69),Z7839,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3319,Z4554⟩,⟨⟨Z1172,(R Z7443 u89 89),Z1172,Z1172⟩,(R Z2162 u46 46),Z3517,(R Z6601 u105 105)⟩⟩,⟨⟨⟨Z287,(R Z6972 u85 85),Z287,Z287⟩,⟨Z1474,(R (R Z7641 u85 85) u89 89),Z1474,Z1474⟩,(R Z2677 u115 115),Z3859⟩,⟨⟨Z548,(R Z7149 u122 122),Z548,Z548⟩,⟨Z1730,(R (R Z7730 u89 89) u122 122),Z1730,Z1730⟩,(R u57 Z2956 57),Z4278⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7336 u85 85) u105 105),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u110 Z1958 110),Z3359,Z4658⟩,⟨⟨(R u96 Z1235 96),(R Z7480 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2243 48),Z3614,Z6773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6814 u83 83),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1244 96),(R (R Z7497 u82 82) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2259 48),Z3619⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6979 u85 85) u122 122),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1484,(R Z7647 u85 85),Z1484,Z1484⟩,(R u113 Z2719 113),Z3866⟩,⟨⟨Z565,Z7169,Z565,Z565⟩,⟨Z1750,(R Z7741 u105 105),Z1750,Z1750⟩,Z2999,Z4314⟩,⟨⟨Z990,(R Z7347 u89 89),Z990,Z990⟩,Z1969,Z3384,Z4698⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6841 u105 105),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,(R (R Z7521 u82 82) u89 89),Z1327,Z1327⟩,(R u112 (R u110 Z2375 110) 112),Z3665⟩,⟨⟨Z374,(R Z7009 u105 105),Z374,Z374⟩,⟨(R u32 Z1531 32),(R Z7673 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2785,Z4010⟩,⟨⟨Z634,(R Z7210 u82 82),Z634,Z634⟩,⟨(R (R Z1817 u67 67) u115 115),Z7771,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3105,Z4394⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z7382 u105 105),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,Z2019,Z3437,Z5499⟩⟩,⟨⟨⟨Z186,(R Z6904 u83 83),Z186,Z186⟩,⟨Z1396,(R (R (R Z7571 u83 83) u85 85) u105 105),Z1396,Z1396⟩,(R u48 Z2410 48),Z3719⟩,⟨⟨Z472,(R Z7061 u105 105),Z472,Z472⟩,⟨(R u32 Z1575 32),(R Z7700 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2841,Z4114⟩,⟨⟨(R u110 Z704 110),(R Z7242 u89 89),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7809 u122 122),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3211,Z4494⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7427 u85 85) u105 105),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u57 Z2095 57),Z3495,(R (R Z6451 u85 85) u89 89)⟩⟩,⟨⟨⟨Z255,Z6945,Z255,Z255⟩,⟨(R u96 Z1440 96),(R (R Z7617 u83 83) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2649 u50 50) u51 51),Z3813⟩,⟨⟨(R Z511 u66 66),(R Z7123 u89 89),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1648 96),(R (R Z7717 u89 89) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u57 (R u49 Z2904 49) 57),Z4182⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7274 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1925,Z3325,Z4582⟩,⟨⟨(R u32 Z1203 32),Z7452,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2203,Z3531,(R Z6736 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6822 u85 85) u105 105),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1261 57),(R (R Z7504 u82 82) u85 85),(R u57 Z1261 57),(R u57 Z1261 57)⟩,Z2306,Z3635⟩,⟨⟨Z321,(R Z6984 u89 89),Z321,Z321⟩,⟨Z1502,(R Z7656 u85 85),Z1502,Z1502⟩,Z2749,Z3875⟩,⟨⟨Z591,(R Z7191 u89 89),Z591,Z591⟩,⟨(R Z1763 u66 66),(R Z7748 u105 105),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z3044,Z4334⟩,⟨⟨Z999,(R Z7351 u89 89),Z999,Z999⟩,Z1978,Z3393,Z4730⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6864 u105 105),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R Z7528 u82 82) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,(R u112 (R u110 Z2385 110) 112),Z3672⟩,⟨⟨Z379,(R Z7018 u105 105),Z379,Z379⟩,⟨(R u32 Z1535 32),(R (R Z7686 u85 85) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2810 u51 51) u53 53),Z4038⟩,⟨⟨(R Z644 u9 9),(R Z7217 u83 83),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1821,(R (R Z7779 u105 105) u122 122),Z1821,Z1821⟩,Z3121,Z4430⟩,⟨⟨Z1100,(R Z7401 u82 82),Z1100,Z1100⟩,(R (R Z2027 u104 104) u111 111),Z3447,(R Z6055 u85 85)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6909,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R (R Z7581 u83 83) u89 89) u105 105),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u113 Z2507 113),Z3758⟩,⟨⟨(R Z483 u9 9),(R (R Z7084 u82 82) u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7705 u89 89) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2865,Z4134⟩,⟨⟨(R u110 Z717 110),(R Z7246 u89 89),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1873,(R (R Z7820 u105 105) u122 122),Z1873,Z1873⟩,(R (R Z3261 u111 111) u128 128),Z4526⟩,⟨⟨Z1159,(R Z7435 u89 89),Z1159,Z1159⟩,Z2144,Z3501,(R Z6517 u89 89)⟩⟩,⟨⟨⟨Z262,(R (R Z6952 u82 82) u105 105),Z262,Z262⟩,⟨(R u96 Z1450 96),(R (R Z7634 u85 85) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2666,Z3823⟩,⟨⟨(R Z533 u9 9),(R Z7127 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7721 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u57 (R u49 Z2911 49) 57),Z4212⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7290 u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z1936,Z3333,Z4602⟩,⟨⟨(R u32 Z1215 32),(R Z7461 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2212,Z3560,(R Z6753 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6830 u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1312,(R (R Z7511 u82 82) u85 85),Z1312,Z1312⟩,Z2314,Z3642⟩,⟨⟨Z334,(R Z6988 u89 89),Z334,Z334⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7662 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2756 u50 50) u53 53),Z3879⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7199 u122 122),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1774,(R Z7752 u105 105),Z1774,Z1774⟩,(R (R Z3051 u115 115) u121 121),Z4350⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7364,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z1990,Z3418,Z5214⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6869,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R (R Z7543 u82 82) u122 122),Z1371,Z1371⟩,(R u112 (R u110 Z2389 110) 112),Z3697⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z7030,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1556 96),(R Z7691 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2822,Z4070⟩,⟨⟨(R Z670 u69 69),(R Z7228 u85 85),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1834,(R Z7788 u122 122),Z1834,Z1834⟩,(R Z3156 u121 121),Z4446⟩,⟨⟨Z1108,(R (R Z7408 u82 82) u122 122),Z1108,Z1108⟩,(R u48 Z2041 48),Z3455,Z6131⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6921 u89 89),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1419 32),(R (R Z7587 u83 83) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2517 113),Z3762⟩,⟨⟨Z489,(R (R Z7111 u85 85) u105 105),Z489,Z489⟩,⟨(R u96 Z1602 96),(R (R Z7709 u89 89) u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2888 u128 128),Z4150⟩,⟨⟨Z749,Z7252,Z749,Z749⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7830 u105 105) u122 122),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u48 (R u32 Z3283 32) 48),Z4542⟩,⟨⟨Z1165,(R Z7439 u89 89),Z1165,Z1165⟩,Z2151,Z3509,(R Z6529 u89 89)⟩⟩,⟨⟨⟨Z268,(R Z6966 u83 83),Z268,Z268⟩,⟨(R u96 Z1457 96),(R (R Z7638 u85 85) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2673,Z3829⟩,⟨⟨Z542,(R Z7138 u105 105),Z542,Z542⟩,⟨Z1723,(R Z7726 u89 89),Z1723,Z1723⟩,(R u57 Z2950 57),Z4262⟩,⟨⟨Z942,(R (R Z7309 u82 82) u89 89),Z942,Z942⟩,(R Z1950 u46 46),Z3351,Z4630⟩,⟨⟨(R u32 Z1221 32),(R (R Z7471 u105 105) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R (R Z2237 u105 105) u108 108) u111 111),Z3578,(R Z6768 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6834 u89 89),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1321,(R (R (R Z7515 u82 82) u89 89) u105 105),Z1321,Z1321⟩,(R u110 Z2329 110),Z3651⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z6994 u105 105),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R (R Z7668 u85 85) u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2776,Z3978⟩,⟨⟨Z621,(R Z7205 u82 82),Z621,Z621⟩,⟨(R (R Z1791 u33 33) u51 51),Z7762,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3078,Z4366⟩,⟨⟨Z1044,(R Z7378 u105 105),Z1044,Z1044⟩,Z1996,Z3428,Z5441⟩⟩,⟨⟨⟨Z164,(R Z6889 u85 85),Z164,Z164⟩,⟨Z1377,(R (R Z7551 u82 82) u105 105),Z1377,Z1377⟩,(R u48 Z2403 48),Z3706⟩,⟨⟨(R u65 Z443 65),(R Z7046 u105 105),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1560 96),(R Z7695 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2835 u115 115),Z4086⟩,⟨⟨(R Z694 u46 46),(R Z7238 u89 89),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1848,(R Z7801 u105 105),Z1848,Z1848⟩,(R Z3182 u46 46),Z4462⟩,⟨⟨Z1137,(R (R Z7416 u83 83) u105 105),Z1137,Z1137⟩,(R u48 Z2050 48),Z3488,(R Z6223 u122 122)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6935 u89 89),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1426 32),(R (R Z7605 u83 83) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2554 113),Z3794⟩,⟨⟨(R Z506 u66 66),(R Z7119 u89 89),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1642 32),(R (R Z7713 u89 89) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u57 (R u49 Z2895 49) 57),Z4166⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7265 u105 105),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1920 u69 69),(R Z7843 u122 122),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3320,Z4556⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z7445,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u110 Z2180 110),Z3519,(R Z6603 u105 105)⟩⟩,⟨⟨⟨Z289,(R Z6974 u85 85),Z289,Z289⟩,⟨Z1477,(R (R Z7642 u85 85) u89 89),Z1477,Z1477⟩,(R u113 Z2708 113),Z3860⟩,⟨⟨(R Z559 u67 67),(R Z7152 u105 105),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7731 u89 89) u122 122),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2958,Z4282⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7343 u89 89),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u110 Z1959 110),Z3372,Z4662⟩,⟨⟨(R u96 Z1236 96),Z7482,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2247 48),Z3615,Z6792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6815 u83 83) u122 122),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1245 96),(R (R (R Z7498 u82 82) u83 83) u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2260 48),Z3620⟩,⟨⟨Z300,(R Z6981 u85 85),Z300,Z300⟩,⟨Z1485,(R (R Z7649 u85 85) u122 122),Z1485,Z1485⟩,(R u113 Z2724 113),Z3868⟩,⟨⟨Z567,(R Z7177 u89 89),Z567,Z567⟩,⟨(R Z1760 u66 66),Z7743,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u57 Z3003 57),Z4318⟩,⟨⟨Z991,(R Z7348 u89 89),Z991,Z991⟩,(R u110 Z1970 110),Z3385,Z4702⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6845 u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R Z7523 u82 82),Z1330,Z1330⟩,(R u112 (R u110 Z2376 110) 112),Z3666⟩,⟨⟨Z375,Z7011,Z375,Z375⟩,⟨(R u32 Z1532 32),(R Z7674 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2787,Z4014⟩,⟨⟨(R Z639 u9 9),(R (R Z7212 u82 82) u122 122),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1818,(R Z7773 u122 122),Z1818,Z1818⟩,Z3108,Z4414⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z7384,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,Z2022,Z3439,Z5506⟩⟩,⟨⟨⟨Z187,(R Z6905 u85 85),Z187,Z187⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R (R Z7575 u83 83) u85 85) u122 122),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2411 48),Z3733⟩,⟨⟨Z475,(R Z7071 u89 89),Z475,Z475⟩,⟨(R u32 Z1577 32),(R Z7701 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2861,Z4122⟩,⟨⟨(R u110 Z706 110),(R Z7243 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1867 u104 104),(R Z7815 u122 122),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3234,Z4506⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7429 u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R (R Z2105 u9 9) u33 33),Z3496,(R (R Z6481 u85 85) u122 122)⟩⟩,⟨⟨⟨Z256,(R (R Z6948 u82 82) u89 89),Z256,Z256⟩,⟨(R u96 Z1444 96),(R Z7619 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2650 u50 50) u51 51),Z3816⟩,⟨⟨Z512,(R Z7124 u89 89),Z512,Z512⟩,⟨(R u96 Z1649 96),(R Z7718 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 (R u49 Z2907 49) 57),Z4194⟩,⟨⟨Z894,(R (R Z7275 u105 105) u122 122),Z894,Z894⟩,Z1930,Z3326,Z4590⟩,⟨⟨(R u32 Z1206 32),Z7453,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2204,Z3540,(R Z6737 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z6823 u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u57 Z1267 57),(R (R (R Z7505 u82 82) u85 85) u105 105),(R u57 Z1267 57),(R u57 Z1267 57)⟩,Z2310,Z3637⟩,⟨⟨Z322,(R (R Z6985 u89 89) u105 105),Z322,Z322⟩,⟨Z1508,(R (R Z7657 u85 85) u122 122),Z1508,Z1508⟩,Z2750,Z3876⟩,⟨⟨Z593,Z7192,Z593,Z593⟩,⟨Z1765,(R Z7749 u105 105),Z1765,Z1765⟩,(R (R Z3046 u115 115) u121 121),Z4336⟩,⟨⟨Z1005,(R Z7352 u89 89),Z1005,Z1005⟩,Z1981,Z3395,Z4948⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6865 u105 105),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R (R Z7536 u82 82) u122 122),Z1360,Z1360⟩,(R u112 (R u110 Z2386 110) 112),Z3675⟩,⟨⟨Z380,(R (R Z7019 u105 105) u122 122),Z380,Z380⟩,⟨(R u96 Z1546 96),(R Z7688 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2812 u51 51),Z4042⟩,⟨⟨(R Z665 u69 69),(R (R Z7220 u83 83) u105 105),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1822,(R Z7781 u105 105),Z1822,Z1822⟩,Z3135,Z4434⟩,⟨⟨Z1101,(R Z7403 u82 82),Z1101,Z1101⟩,(R Z2029 u111 111),Z3451,(R Z6075 u105 105)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6910 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1413,(R (R Z7583 u83 83) u89 89),Z1413,Z1413⟩,(R u113 Z2509 113),Z3759⟩,⟨⟨(R Z484 u9 9),(R (R Z7107 u85 85) u89 89),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1599 96),(R Z7706 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2866,Z4138⟩,⟨⟨Z724,(R Z7247 u89 89),Z724,Z724⟩,⟨Z1875,(R (R Z7824 u105 105) u122 122),Z1875,Z1875⟩,(R (R Z3262 u111 111) u128 128),Z4530⟩,⟨⟨Z1160,(R Z7436 u89 89),Z1160,Z1160⟩,Z2145,Z3503,(R Z6519 u89 89)⟩⟩,⟨⟨⟨Z263,(R Z6954 u82 82),Z263,Z263⟩,⟨(R u96 Z1451 96),(R (R Z7635 u85 85) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2670,Z3824⟩,⟨⟨(R Z534 u9 9),(R Z7130 u105 105),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7723 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u57 (R u49 Z2913 49) 57),Z4218⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7291 u122 122),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z1940,Z3335,Z4606⟩,⟨⟨(R u32 Z1216 32),(R Z7465 u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2214,Z3564,(R Z6757 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6831 u89 89),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1315,(R (R Z7512 u82 82) u89 89),Z1315,Z1315⟩,Z2315,Z3644⟩,⟨⟨Z335,(R (R Z6989 u89 89) u122 122),Z335,Z335⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7663 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2757 u50 50) u53 53),Z3881⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z7201,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1783,(R Z7753 u105 105),Z1783,Z1783⟩,Z3074,Z4354⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7370 u105 105),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z1992,Z3420,Z5288⟩⟩,⟨⟨⟨Z141,Z6870,Z141,Z141⟩,⟨Z1374,(R Z7545 u82 82),Z1374,Z1374⟩,(R u112 (R u110 Z2390 110) 112),Z3699⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7035 u122 122),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1557 96),(R Z7692 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2823,Z4078⟩,⟨⟨Z671,(R (R Z7231 u85 85) u105 105),Z671,Z671⟩,⟨Z1843,(R Z7798 u105 105),Z1843,Z1843⟩,(R Z3157 u121 121),Z4450⟩,⟨⟨Z1113,(R Z7410 u82 82),Z1113,Z1113⟩,(R u48 Z2044 48),Z3456,Z6193⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6924,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1420 32),(R (R Z7590 u83 83) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z3763⟩,⟨⟨Z492,(R Z7112 u85 85),Z492,Z492⟩,⟨(R u96 Z1604 96),(R Z7710 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2890 u104 104) u128 128),Z4154⟩,⟨⟨Z761,(R Z7254 u122 122),Z761,Z761⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7831 u105 105) u122 122),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u48 (R u32 Z3284 32) 48),Z4546⟩,⟨⟨Z1166,(R Z7440 u89 89),Z1166,Z1166⟩,Z2156,Z3510,(R Z6541 u105 105)⟩⟩,⟨⟨⟨Z270,(R (R Z6968 u83 83) u122 122),Z270,Z270⟩,⟨(R u96 Z1458 96),(R (R Z7639 u85 85) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2674,Z3830⟩,⟨⟨Z544,(R Z7142 u122 122),Z544,Z544⟩,⟨Z1725,(R (R Z7727 u89 89) u122 122),Z1725,Z1725⟩,(R u57 Z2952 57),Z4270⟩,⟨⟨Z944,(R (R Z7321 u83 83) u89 89),Z944,Z944⟩,(R u110 Z1955 110),Z3352,Z4642⟩,⟨⟨(R u96 Z1229 96),(R Z7473 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R (R Z2238 u105 105) u108 108) u111 111),Z3589,Z6771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6835 u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1322,(R (R Z7517 u82 82) u89 89),Z1322,Z1322⟩,(R u110 Z2330 110),Z3654⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z6996,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),(R (R Z7669 u85 85) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2781,Z3990⟩,⟨⟨Z622,(R Z7206 u82 82),Z622,Z622⟩,⟨Z1796,(R Z7763 u122 122),Z1796,Z1796⟩,Z3087,Z4370⟩,⟨⟨Z1045,(R Z7379 u105 105),Z1045,Z1045⟩,Z2001,Z3432,Z5474⟩⟩,⟨⟨⟨Z165,Z6896,Z165,Z165⟩,⟨Z1380,(R (R Z7558 u82 82) u122 122),Z1380,Z1380⟩,(R u48 Z2405 48),Z3708⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z7050 u122 122),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1572,(R Z7697 u89 89),Z1572,Z1572⟩,(R Z2836 u115 115),Z4094⟩,⟨⟨(R Z695 u46 46),(R Z7239 u89 89),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1854,(R Z7802 u105 105),Z1854,Z1854⟩,(R Z3184 u46 46),Z4466⟩,⟨⟨Z1141,(R (R Z7420 u83 83) u122 122),Z1141,Z1141⟩,Z2084,Z3489,(R Z6307 u89 89)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6936,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),(R (R Z7609 u83 83) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2574 u82 82) u122 122),Z3799⟩,⟨⟨(R Z507 u66 66),(R Z7120 u89 89),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1643 96),(R (R Z7714 u89 89) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u57 (R u49 Z2898 49) 57),Z4170⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7269 u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1922 u69 69),(R Z7847 u122 122),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3321,Z4562⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7446 u105 105),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R (R (R Z2186 u105 105) u108 108) u122 122),Z3521,(R (R Z6641 u105 105) u122 122)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6975 u85 85) u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1480,(R Z7644 u85 85),Z1480,Z1480⟩,(R u113 Z2712 113),Z3861⟩,⟨⟨(R Z560 u67 67),(R (R Z7155 u105 105) u122 122),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7732 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2959,Z4286⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7344 u89 89),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z1960,Z3375,Z4666⟩,⟨⟨(R u96 Z1238 96),Z7485,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2253 48),Z3616,(R (R Z6795 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z6818 u85 85) u89 89),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1247 96),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2261 48),Z3632⟩,⟨⟨Z308,(R Z6982 u89 89),Z308,Z308⟩,⟨Z1486,(R Z7652 u85 85),Z1486,Z1486⟩,Z2734,Z3873⟩,⟨⟨Z588,(R Z7181 u105 105),Z588,Z588⟩,⟨(R Z1761 u66 66),(R Z7745 u122 122),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z3018,Z4326⟩,⟨⟨Z992,(R Z7349 u89 89),Z992,Z992⟩,(R Z1973 u104 104),Z3388,Z4714⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6856 u105 105),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R Z7524 u82 82) u105 105),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,(R u112 (R u110 Z2377 110) 112),Z3668⟩,⟨⟨Z377,(R Z7013 u122 122),Z377,Z377⟩,⟨(R u32 Z1533 32),(R (R Z7675 u85 85) u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2797,Z4022⟩,⟨⟨(R Z640 u9 9),(R Z7214 u82 82),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1819,Z7775,Z1819,Z1819⟩,(R u57 Z3112 57),Z4422⟩,⟨⟨Z1095,(R (R Z7399 u82 82) u85 85),Z1095,Z1095⟩,(R (R Z2024 u104 104) u111 111),Z3445,(R Z5985 u89 89)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6906 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7578 u83 83) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2465 48),Z3735⟩,⟨⟨Z478,(R Z7075 u105 105),Z478,Z478⟩,⟨(R u32 Z1578 32),(R (R Z7702 u89 89) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2862,Z4126⟩,⟨⟨(R u110 Z715 110),(R Z7244 u89 89),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7816 u122 122),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3248,Z4518⟩,⟨⟨Z1148,(R (R Z7431 u85 85) u122 122),Z1148,Z1148⟩,Z2136,Z3498,(R (R Z6505 u89 89) u105 105)⟩⟩,⟨⟨⟨Z257,(R Z6949 u82 82),Z257,Z257⟩,⟨(R u96 Z1445 96),(R (R Z7624 u83 83) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2651 u50 50) u51 51),Z3817⟩,⟨⟨Z518,(R (R Z7125 u89 89) u122 122),Z518,Z518⟩,⟨(R u96 Z1652 96),(R Z7719 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u57 (R u49 Z2908 49) 57),Z4202⟩,⟨⟨Z895,(R Z7280 u122 122),Z895,Z895⟩,Z1931,Z3327,Z4594⟩,⟨⟨(R u32 Z1210 32),(R Z7454 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2207,Z3555,(R Z6741 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6826 u85 85) u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z7507 u82 82) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2312,Z3639⟩,⟨⟨Z323,(R Z6986 u89 89),Z323,Z323⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7660 u85 85) u105 105),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2754,Z3877⟩,⟨⟨Z594,(R Z7195 u105 105),Z594,Z594⟩,⟨Z1770,(R Z7750 u105 105),Z1770,Z1770⟩,(R (R Z3047 u115 115) u121 121),Z4338⟩,⟨⟨Z1014,(R Z7355 u105 105),Z1014,Z1014⟩,Z1988,Z3412,Z5095⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6866 u105 105) u122 122),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1362,(R (R Z7539 u82 82) u105 105),Z1362,Z1362⟩,(R u112 (R u110 Z2387 110) 112),Z3680⟩,⟨⟨Z391,(R Z7024 u122 122),Z391,Z391⟩,⟨(R u96 Z1547 96),(R Z7689 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2813 u51 51) u53 53),Z4050⟩,⟨⟨(R Z666 u69 69),(R (R Z7224 u83 83) u122 122),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1824,Z7783,Z1824,Z1824⟩,(R Z3152 u121 121),Z4438⟩,⟨⟨Z1102,(R (R Z7404 u82 82) u105 105),Z1102,Z1102⟩,(R u48 Z2032 48),Z3452,(R Z6125 u89 89)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6912,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1414 32),(R (R Z7584 u83 83) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2510 113),Z3760⟩,⟨⟨Z486,(R Z7108 u85 85),Z486,Z486⟩,⟨(R u96 Z1600 96),(R Z7707 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2867,Z4142⟩,⟨⟨Z735,Z7249,Z735,Z735⟩,⟨Z1886,(R Z7825 u105 105),Z1886,Z1886⟩,(R u48 (R u32 Z3274 32) 48),Z4534⟩,⟨⟨Z1161,(R (R Z7437 u89 89) u105 105),Z1161,Z1161⟩,Z2146,Z3505,(R (R Z6521 u89 89) u122 122)⟩⟩,⟨⟨⟨Z265,(R (R Z6956 u82 82) u122 122),Z265,Z265⟩,⟨(R u96 Z1452 96),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2671,Z3825⟩,⟨⟨(R Z536 u9 9),Z7132,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7724 u89 89) u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u57 Z2947 57),Z4234⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7296 u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z1943,Z3337,Z4610⟩,⟨⟨(R u32 Z1218 32),Z7467,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2235,Z3572,Z6758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6832 u89 89) u105 105),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,(R (R Z7513 u82 82) u89 89),Z1316,Z1316⟩,(R Z2318 u46 46),Z3645⟩,⟨⟨Z336,(R Z6990 u89 89),Z336,Z336⟩,⟨Z1519,(R (R Z7664 u85 85) u122 122),Z1519,Z1519⟩,(R (R Z2759 u50 50) u53 53),Z3884⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7203 u82 82) u85 85),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1788 u33 33) u51 51),Z7755,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3075,Z4358⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z7371,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,Z1993,Z3424,Z5436⟩⟩,⟨⟨⟨Z151,(R Z6871 u122 122),Z151,Z151⟩,⟨Z1375,(R (R Z7547 u82 82) u105 105),Z1375,Z1375⟩,(R u110 Z2399 110),Z3701⟩,⟨⟨(R u65 Z434 65),(R Z7041 u85 85),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1558 96),(R Z7693 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2833,Z4080⟩,⟨⟨Z676,(R Z7233 u85 85),Z676,Z676⟩,⟨Z1844,(R Z7799 u105 105),Z1844,Z1844⟩,Z3163,Z4454⟩,⟨⟨Z1114,(R (R Z7412 u83 83) u89 89),Z1114,Z1114⟩,(R u48 Z2045 48),Z3458,(R Z6205 u105 105)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6932 u82 82),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1424 32),(R Z7592 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2549 113),Z3764⟩,⟨⟨Z497,(R Z7114 u85 85),Z497,Z497⟩,⟨(R u96 Z1605 96),(R Z7711 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2891 u104 104) u128 128),Z4158⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7258 u105 105),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7832 u105 105),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3317,Z4550⟩,⟨⟨Z1167,(R (R Z7441 u89 89) u122 122),Z1167,Z1167⟩,(R Z2159 u46 46),Z3512,(R Z6557 u122 122)⟩⟩,⟨⟨⟨Z272,(R (R Z6971 u85 85) u89 89),Z272,Z272⟩,⟨Z1466,(R (R (R Z7640 u85 85) u89 89) u122 122),Z1466,Z1466⟩,(R Z2675 u115 115),Z3854⟩,⟨⟨Z545,(R Z7145 u105 105),Z545,Z545⟩,⟨Z1727,(R Z7729 u89 89),Z1727,Z1727⟩,(R u57 Z2953 57),Z4276⟩,⟨⟨Z953,(R (R Z7332 u85 85) u89 89),Z953,Z953⟩,Z1957,Z3357,Z4654⟩,⟨⟨(R u96 Z1232 96),Z7478,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2241 u105 105) u111 111),Z3613,(R Z6772 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6836 u89 89) u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1324,(R (R Z7518 u82 82) u89 89),Z1324,Z1324⟩,(R u110 Z2331 110),Z3661⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6998 u122 122),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R (R (R Z7670 u85 85) u105 105) u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2782,Z3998⟩,⟨⟨Z627,(R Z7207 u82 82),Z627,Z627⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7767 u122 122),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R (R Z3101 u108 108) u122 122) u128 128),Z4378⟩,⟨⟨(R Z1063 u17 17),(R (R Z7380 u105 105) u122 122),(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z2015,Z3433,Z5491⟩⟩,⟨⟨⟨Z184,(R Z6898 u122 122),Z184,Z184⟩,⟨Z1382,(R (R Z7565 u82 82) u122 122),Z1382,Z1382⟩,(R u48 Z2406 48),Z3715⟩,⟨⟨Z459,(R Z7056 u85 85),Z459,Z459⟩,⟨(R u32 Z1573 32),(R (R Z7698 u89 89) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2839 u115 115),Z4102⟩,⟨⟨(R Z697 u46 46),(R Z7240 u89 89),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1860,Z7803,Z1860,Z1860⟩,(R u110 Z3192 110),Z4470⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7422 u83 83),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u57 Z2086 57),Z3491,Z6345⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6939 u105 105),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1431 32),(R Z7611 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2628,Z3800⟩,⟨⟨(R Z509 u66 66),(R (R Z7121 u89 89) u105 105),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1644 96),(R (R (R Z7715 u89 89) u105 105) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u57 (R u49 Z2901 49) 57),Z4174⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7272 u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z1923 u69 69),Z3322,Z4570⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z7448,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2189,Z3524,(R (R Z6643 u105 105) u122 122)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6976 u85 85),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1481,(R (R Z7645 u85 85) u105 105),Z1481,Z1481⟩,(R u113 Z2713 113),Z3862⟩,⟨⟨(R Z562 u67 67),Z7159,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7734 u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2962,Z4294⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7345 u89 89),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u110 Z1967 110),Z3378,Z4674⟩,⟨⟨(R u96 Z1241 96),(R Z7487 u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2254 48),Z3617,(R (R Z6803 u82 82) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22731 ok22731)
