import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31913 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 7896017195049270280216) (lf 8707809069770579001418) (lf 106505)) (node (lf 12617973941) (lf 1157516373229092878) (lf 12617973941) (lf 12617973941)) (node (lf 119861130461395) (lf 8560054936911655288840) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050111280234678) (lf 1044946171204288532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 113811198828687) (lf 9298275998224501112872) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126004373065261210) (lf 91268122460196) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 1125976880844013580) (lf 16711885013) (lf 16711885013)) (node (lf 17114816759) (lf 84665751076890) (lf 17114816759) (lf 17114816759))) (node (node (lf 17044242358287) (lf 8855392020763685584954) (lf 17044242358287) (lf 17044242358287)) (node (lf 14228750533) (lf 141303619682354) (lf 14228750533) (lf 14228750533)) (node (lf 17114587343) (lf 1044913185855012878) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 1107978974740693028) (lf 3326251) (lf 3326251))) (node (node (lf 128655344107691) (lf 9372081016405773746266) (lf 128655344107691) (lf 128655344107691)) (node (lf 112713566560397) (lf 693629111150739464) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845393964) (lf 909811792090447892) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3195235) (lf 8707755006783841157158) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1368207) (lf 9372026939125384740892) (lf 1368207) (lf 1368207)) (node (lf 93696104730989123407855638) (lf 91262015512596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 7748515291257270468616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 6125012669280108625942) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 9372080992216517935150) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 141300800765988) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 909804095509135372) (lf 138003542139091) (lf 138003542139091)) (node (lf 3350935) (lf 7231889373497756303386) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 8855355999663247949896) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 1157559257941311558) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 945833992576598030) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 1098986069003108388) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877965025450) (lf 88519813136392) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 44535523139599) (lf 6124994647185017716744) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722695729) (lf 134148203511828) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506545) (lf 9076861025044543668262) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13490135177) (lf 9372062969021915398174) (lf 13490135177) (lf 13490135177)) (node (lf 3825639465) (lf 141304022384660) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 9002956938666584981512) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140467) (lf 1107967979624366102) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14429905047) (lf 9150422830154240180278) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 765703206922960934) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 7748398199865981878284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 8560181047596826542106) (lf 3211543) (lf 3211543))) (node (node (lf 11745435815) (lf 9372081006510169096264) (lf 11745435815) (lf 11745435815)) (node (lf 128106595131529) (lf 1157560359734657128) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1098956382189010958) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375433) (lf 1044950569250865188) (lf 3375433) (lf 3375433))) (node (node (lf 7010555477762724118670) (lf 1157559253780561928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972615) (lf 7748326140072920563720) (lf 14966972615) (lf 14966972615)) (node (lf 16846315731) (lf 891806189405683732) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 9076689890457726533674) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112160656195725) (lf 9371783751342576058408) (lf 112160656195725) (lf 112160656195725)) (node (lf 34638576115755) (lf 88521021095962) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571222) (lf 8559928838321111941132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019293) (lf 8560172038198548529174) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120409073885339) (lf 9150548930943806783542) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 1157532867782803498) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 9002902897670079692812) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 891803990382395428) (lf 3522847) (lf 3522847))) (node (node (lf 1044931881915957384) (lf 9150666041026793046100) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128657491853515) (lf 7305541231908302716936) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726059) (lf 765694402843820052) (lf 15906726059) (lf 15906726059)) (node (lf 3293523) (lf 882796790993535014) (lf 3293523) (lf 3293523))) (node (node (lf 16174686353) (lf 1157533965281181708) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 1125974681820889096) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 891820483057057812) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3539327) (lf 1099005860212703282) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 172045) (lf 9150666008041444212760) (lf 172045) (lf 172045)) (node (lf 16376103093) (lf 1157536164438687758) (lf 16376103093) (lf 16376103093)) (node (lf 1744981) (lf 9224137723566407106568) (lf 1744981) (lf 1744981)) (node (lf 66528440295481) (lf 1126010965704917012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361882121) (lf 7527172396562072010796) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124085) (lf 141298653020196) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 9076473701182937939980) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 945840589646364698) (lf 1056895) (lf 1056895))) (node (node (lf 52228882882575) (lf 9298122885732774887482) (lf 52228882882575) (lf 52228882882575)) (node (lf 179225630408775) (lf 1157533969039278148) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 675618011847245838) (lf 778321) (lf 778321)) (node (lf 3195187) (lf 111055640870948) (lf 3195187) (lf 3195187))) (node (node (lf 24741897609229) (lf 9372081032898448162936) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 74770146295816) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399415980) (lf 1098962979258581012) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342691) (lf 7748542329347709157414) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1630375) (lf 7895963155152276619294) (lf 1630375) (lf 1630375)) (node (lf 135802505322647) (lf 141298653020180) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771141) (lf 7453376393276635529224) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727732002907) (lf 8707556839604143472662) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 5704687637) (lf 8855337974269622157364) (lf 5704687637) (lf 5704687637)) (node (lf 8523341883) (lf 127550328438817) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 1098955282677268492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 9002776804577094483994) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 9150539933640156676168) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 1157552661139882058) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2900074) (lf 1107963581577854990) (lf 2900074) (lf 2900074)) (node (lf 3473729) (lf 945864778902454308) (lf 3473729) (lf 3473729))) (node (node (lf 26941189349415) (lf 882780298318979080) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534031) (lf 7453160220494521352200) (lf 52232104534031) (lf 52232104534031)) (node (lf 111225898279994892218925104) (lf 91262820859924) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211639) (lf 882798990016790570) (lf 3211639) (lf 3211639)))) (node (node (node (lf 900812294652559497) (lf 7379517376979811090472) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 1157516373765963798) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 9003074032256896827400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578857147) (lf 7453232285785140805654) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 84628054252200188107210760) (lf 8855337975369133785142) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 1157533967026012198) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 909804095509250060) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 8560235090792355086362) (lf 3408153) (lf 3408153))) (node (node (lf 26940786663461) (lf 9150666036628746534988) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 1126029660020228204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355079848104) (lf 7453376396575170412558) (lf 136355079848104) (lf 136355079848104)) (node (lf 3244363) (lf 1126015363751493668) (lf 3244363) (lf 3244363))) (node (node (lf 3288703017) (lf 639588121557712908) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 9224065665972369047560) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 1062942977795899412) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342715) (lf 9224434979833511772202) (lf 3342715) (lf 3342715)))) (node (node (node (lf 25840603766799) (lf 9298059825442386935848) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439015923739) (lf 1157532866709061658) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 693631310173995020) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 9224254824853300346902) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981886983952629915) (lf 9298140897932261146678) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105505) (lf 1157540564364312618) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 8707809035685718540300) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 1062940778772611108) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 9298140915524447191126) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 8707493781512778776584) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 909809593067159572) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 1044926379994791974) (lf 3359063) (lf 3359063))) (node (node (lf 168229171806259) (lf 1157540562351046668) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 7305658325498614562824) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 1062957271447273492) (lf 66528440148023) (lf 66528440148023)) (node (lf 9150404794865009737744) (lf 9002920942854914785348) (lf 9150404794865009737744) (lf 9150404794865009737744))))) (node (node (node (node (lf 565269) (lf 9150395794262824747036) (lf 565269) (lf 565269)) (node (lf 65424767508531) (lf 1157560353694859278) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995625029) (lf 945830694041829384) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554793) (lf 1108000964973576212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849055752) (lf 9150548925446248644652) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 17247387684) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 7748326142271943819276) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105599) (lf 1107970178647621658) (lf 2105599) (lf 2105599))) (node (node (lf 87421577519247) (lf 9298140900131284402234) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893181639) (lf 1157554859760517188) (lf 13893181639) (lf 13893181639)) (node (lf 1827033) (lf 693632411296284686) (lf 1827033) (lf 1827033)) (node (lf 3326259) (lf 134148203626532) (lf 3326259) (lf 3326259))) (node (node (lf 59926403915789) (lf 1157502079175065608) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 945830694041583624) (lf 130305886822541) (lf 130305886822541)) (node (lf 16174932143) (lf 93461307228180) (lf 16174932143) (lf 16174932143)) (node (lf 3342697) (lf 9076707902657212792870) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2751668233) (lf 7896026205547059920926) (lf 2751668233) (lf 2751668233)) (node (lf 1107989974287310998) (lf 141300532297748) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098999269854716114) (lf 9002902895471056437256) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243630651) (lf 82466727821334) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 47832447000599) (lf 9298140896832749518900) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 141303082745892) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 7231871351402665394188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 945840589646479386) (lf 3195149) (lf 3195149))) (node (node (lf 3557138469) (lf 9298122893429356281928) (lf 3557138469) (lf 3557138469)) (node (lf 110514274869385) (lf 1157562556744679498) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 7748380186566983991310) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 1107994367903711268) (lf 3178821) (lf 3178821))) (node (node (lf 34637770711055) (lf 891787501667663880) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 9076473698983914684424) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145137) (lf 945847186716147732) (lf 16175145137) (lf 16175145137)) (node (lf 3342711) (lf 9002893906963499352106) (lf 3342711) (lf 3342711)))) (node (node (node (lf 24740957921293) (lf 9150404808059149271080) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 1157536164975558678) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 639588114242846732) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501134042) (lf 7231889371298733047830) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 972878685320454280) (lf 9371864823832450269238) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564849) (lf 1044926381672955942) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1125976880844259340) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 8707908122574102265882) (lf 3244315) (lf 3244315))) (node (node (lf 57727112241161) (lf 9372081008709192351820) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 1157562559697469558) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7315742795) (lf 9224263827654508593166) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 1099008059235991588) (lf 3391821) (lf 3391821))) (node (node (lf 7583703081) (lf 1157507577001721868) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 882780298319003656) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768820) (lf 107756703334420) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3441021) (lf 1126007667169984562) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1216014782356914191) (lf 8855364989270316662824) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 94905178124558541550665754) (lf 1157552657918656538) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 76969169551372) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 9002902903167637831702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 9372062982216054931510) (lf 15944730714125) (lf 15944730714125)) (node (lf 5167980613) (lf 1157560355573907498) (lf 5167980613) (lf 5167980613)) (node (lf 8523603999) (lf 78067741655054) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 93461844148260) (lf 3326247) (lf 3326247))) (node (node (lf 10994736881380318609451) (lf 9372026971011221946454) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59928551710733) (lf 639585916293333000) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712109) (lf 1107967979624251412) (lf 62129722712109) (lf 62129722712109)) (node (lf 3318163) (lf 7748515307749944885286) (lf 3318163) (lf 3318163))) (node (node (lf 33538661834789) (lf 1157562552583929868) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 9002758780282980319240) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684412239320891446) (lf 909835981346619412) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 9372026932528314974224) (lf 8707773038774536716358) (lf 9372026932528314974224) (lf 9372026932528314974224))))) (node (node (node (node (lf 1237129) (lf 9297996768450533867548) (lf 1237129) (lf 1237129)) (node (lf 65424633258023) (lf 88521021014036) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 1107960283043086344) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812360920) (lf 1126029657402867732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7674638256168252850312) (lf 9298276000423524368428) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107357) (lf 108862456250404) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 765688905285795852) (lf 67626072629275) (lf 67626072629275)) (node (lf 3219847) (lf 7748380193164053757978) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843072142) (lf 9372026955618059157562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 1157536168196784198) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 78068681310222) (lf 1810641) (lf 1810641)) (node (lf 3359035) (lf 909834881834975268) (lf 3359035) (lf 3359035))) (node (node (lf 130304812884139) (lf 675614713111035912) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898132620) (lf 1107960283042840584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957100495022) (lf 111055640756244) (lf 131957100495022) (lf 131957100495022)) (node (lf 3408241) (lf 9002956955159259398182) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10268844169) (lf 9150485867354883948574) (lf 10268844169) (lf 10268844169)) (node (lf 3825655861) (lf 141301337702420) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 8707773004689676255240) (lf 65426915254355) (lf 65426915254355)) (node (lf 13946306041455445884986) (lf 945838390623109142) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1252047979033067543) (lf 9372080995515052818484) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325087) (lf 137447141048353) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 9002758782482003574796) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408145) (lf 1125984577425653786) (lf 3408145) (lf 3408145))) (node (node (lf 161631296618535) (lf 9298239987019668127816) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035269) (lf 1157560358258262098) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 882783596854001678) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227975) (lf 1062960569982205988) (lf 3227975) (lf 3227975))) (node (node (lf 11745452199) (lf 1157536164036034568) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 6272586614173472079880) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1107976775717404692) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 7748524317148222898218) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 8043618178033072422952) (lf 95118293082253) (lf 95118293082253)) (node (lf 33539064487979) (lf 1157554856673509398) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 7231763265011608305676) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 909809593067388950) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738740763) (lf 7896161326730020814902) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 1157560355305472038) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 9224254819355742208012) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 9224434971037418749978) (lf 3391773) (lf 3391773))) (node (node (lf 128104447402121) (lf 9372026966613175435342) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416455883) (lf 6124949611188743929864) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 9224434964440348983310) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 1126034055449444388) (lf 3162451) (lf 3162451))) (node (node (lf 16174686383) (lf 1157518572118163468) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 1044909887320260616) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 127550328553492) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3383707) (lf 1098987168514752562) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13892722831) (lf 9298140890235679752232) (lf 13892722831) (lf 13892722831)) (node (lf 138001528610987) (lf 1125984577896005658) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 945832893064839180) (lf 14564384969) (lf 14564384969)) (node (lf 69827243728991) (lf 9076707893861119770646) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 990895282853224602) (lf 9150485882748046737466) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117111747322053) (lf 141300800766002) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 882783596853755918) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 945849385739436068) (lf 3195179) (lf 3195179))) (node (node (lf 102816082665643) (lf 9298239996915272777818) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 8707502788712033533960) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 765696601867108372) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490145) (lf 9224254833649393369126) (lf 3490145) (lf 3490145))) (node (node (lf 64324987412501) (lf 78067741761550) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605092925651) (lf 7231889363602151653384) (lf 133605092925651) (lf 133605092925651)) (node (lf 1144050661371822294) (lf 1098987168514752532) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 6346436649659320827928) (lf 9003056051943247773766) (lf 6346436649659320827928) (lf 6346436649659320827928)))))) (node (node (node (node (node (lf 172041) (lf 7600878297068635340824) (lf 9076861044835752968266) (lf 172041)) (node (lf 134153036562613) (lf 1157518572252381198) (lf 134153036562613) (lf 134153036562613)) (node (lf 133055269994707) (lf 8707628889501600137224) (lf 133055269994707) (lf 133055269994707)) (node (lf 2039929) (lf 1062960569982205972) (lf 2039929) (lf 2039929))) (node (node (lf 927837191354318991) (lf 9372062974519473537064) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9224227824150619963546) (lf 141298384551972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 675616912335618060) (lf 16711885001) (lf 16711885001)) (node (lf 17114816735) (lf 882790193923653658) (lf 17114816735) (lf 17114816735))) (node (node (lf 34636696870935) (lf 8043744288718243676218) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 141303753916466) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1062927584632930318) (lf 14966972575) (lf 14966972575)) (node (lf 3359023) (lf 1125993373518610468) (lf 3359023) (lf 3359023))) (node (node (lf 128655344124075) (lf 9298276037806919712880) (lf 128655344124075) (lf 128655344124075)) (node (lf 130306960629963) (lf 74769206771720) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 945840589646282772) (lf 139104127639757) (lf 139104127639757)) (node (lf 3228003) (lf 9002902911963730853926) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1630351) (lf 9372062967922403770396) (lf 1630351) (lf 1630351)) (node (lf 135802102669479) (lf 91270269943828) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 8707745983091911983112) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979499) (lf 7231817313704694988822) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 3556974613) (lf 7896026217641687826484) (lf 3556974613) (lf 3556974613)) (node (lf 16980091053) (lf 115454224138273) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 945832893064970252) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375365) (lf 7305676349792728727578) (lf 3375365) (lf 3375365))) (node (node (lf 1319071) (lf 9298077857433082495048) (lf 1319071) (lf 1319071)) (node (lf 57730333745221) (lf 1157560357452955718) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105553) (lf 1044913185855143950) (lf 2105553) (lf 2105553)) (node (lf 3375425) (lf 1107993268392067108) (lf 3375425) (lf 3375425))) (node (node (lf 8707709976289488486540) (lf 141296371269640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 675614714251886600) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161132188991536) (lf 135247849357332) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3178869) (lf 9224434977634488516646) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13490266249) (lf 9372080983420424912926) (lf 13490266249) (lf 13490266249)) (node (lf 3825639449) (lf 82465788272662) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 9076743914961557405704) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229371) (lf 1125982378402283542) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 13745439023113) (lf 9297996782744185028662) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 1157518573862993958) (lf 17114325151) (lf 17114325151)) (node (lf 9224362949183415074970) (lf 9076563773175485513740) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 8707755000186771390490) (lf 3277079) (lf 3277079))) (node (node (lf 12282355879) (lf 8855401037858544992332) (lf 12282355879) (lf 12282355879)) (node (lf 8560262142083443769540) (lf 1157562558757945448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355549880520) (lf 7305793436785970806798) (lf 136355549880520) (lf 136355549880520)) (node (lf 3408201) (lf 1062964968028782628) (lf 3408201) (lf 3408201))) (node (node (lf 3288719401) (lf 1157560353292206088) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 8559982879317617229832) (lf 122609439662223) (lf 122609439662223)) (node (lf 1126035163149394130) (lf 909820588183601172) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3244411) (lf 9224263843047671382058) (lf 3244411) (lf 3244411)))) (node (node (node (lf 112161729937549) (lf 7600959370658021179432) (lf 112161729937549) (lf 112161729937549)) (node (lf 34638576115739) (lf 1157516374034399258) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 8707502790911056789516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732019261) (lf 8707745990788493377558) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120409073901723) (lf 9371909859828724056118) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105529) (lf 891806193365336106) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 9076689873965052117004) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 909818389160312868) (lf 3178789) (lf 3178789))) (node (node (lf 1044936279962468488) (lf 9372026969911710318676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128657491869899) (lf 7453115184498247565320) (lf 128657491869899) (lf 128657491869899)) (node (lf 2056427) (lf 82466727706644) (lf 2056427) (lf 2056427)) (node (lf 3342675) (lf 891803990382493734) (lf 3342675) (lf 3342675))) (node (node (lf 32439284441139) (lf 909804095509110796) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 6272640657369000624136) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 909834881834975252) (lf 2023543) (lf 2023543)) (node (lf 6346436645261274316816) (lf 1126029657402867762) (lf 6346436645261274316816) (lf 6346436645261274316816))))) (node (node (node (node (lf 303117) (lf 9372026936926361485336) (lf 303117) (lf 303117)) (node (lf 134153036562613) (lf 1157552657113350158) (lf 134153036562613) (lf 134153036562613)) (node (lf 48933972369477) (lf 882780298319118344) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 1044950569250865172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82208726765350394861289480) (lf 9298077842039919706156) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124077) (lf 3355738145) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278219) (lf 693631310845132812) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 1044919782924910618) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798358) (lf 9371909862027747311674) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179226167279687) (lf 1157536168062566468) (lf 179226167279687) (lf 179226167279687)) (node (lf 761937) (lf 6124994650483552600078) (lf 761937) (lf 761937)) (node (lf 3227955) (lf 115454224252964) (lf 3227955) (lf 3227955))) (node (node (lf 59926403964965) (lf 141300398063649) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 882780298318872584) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218401956012) (lf 1107970178647539732) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3178857) (lf 8560199068592405823526) (lf 3178857) (lf 3178857)))) (node (node (node (lf 891803995751956616) (lf 6715425577628246376478) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 135801968320663) (lf 10804936724) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 7748524298456525225992) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732002875) (lf 9224065673668950442006) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1237015) (lf 9150485879449511854132) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 127552006717476) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 1107962482066227212) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 9224137733462011756570) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 8043744296414825070664) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 1157554860163170378) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 1125977980355772430) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 1044943972181000228) (lf 3506497) (lf 3506497))) (node (node (lf 26941189349391) (lf 882780302412906504) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 8559964864919107715080) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177961) (lf 882796790993436692) (lf 16175177961) (lf 16175177961)) (node (lf 3252619) (lf 891806189405749290) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 7600878305864728363048) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 1157518572789252118) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 9076861008551869251592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578791643) (lf 7748380190965030502422) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 84628054252200188107194376) (lf 9150485880549023481910) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 1157536166049300518) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 945832893065084940) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 8707809043382299934746) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 9372026965513663807564) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1157562559026380908) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 8560181040999756775438) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260747) (lf 1062977062656868388) (lf 3260747) (lf 3260747))) (node (node (lf 3288702993) (lf 1157503178955145228) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 747672307484622856) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 1098971775351734292) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 909834881834975282) (lf 3375485) (lf 3375485)))) (node (node (node (lf 43432789811215) (lf 9371846801737359360040) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949035) (lf 1157533966220705818) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401673) (lf 76968230027276) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245805) (lf 7453376400973216923670) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119859250954395) (lf 9150666024534118629430) (lf 119859250954395) (lf 119859250954395)) (node (lf 9445588753034933305504) (lf 1157552658992398378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 9076743917160580661260) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 1098969576328445988) (lf 3227943) (lf 3227943))) (node (node (lf 32438747504683) (lf 9371927891819419615318) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 9076428662987640897544) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 945838390622994452) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 1062940778772709414) (lf 3424599) (lf 3424599))) (node (node (lf 1482805) (lf 1157552656979132428) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 7453232278088559411208) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 1098986069003108372) (lf 69826975031351) (lf 69826975031351)) (node (lf 9371765723749927010320) (lf 9224471022924181962820) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 565285) (lf 7896026204447548293148) (lf 565285) (lf 565285)) (node (lf 65424767508519) (lf 1157562552718147598) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045651) (lf 1044909887320375304) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456473) (lf 1126015363751493652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 79724190736521) (lf 8855419034664868462636) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 107762944606244) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 8559982881516640485388) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 1125984577425539098) (lf 2105597) (lf 2105597))) (node (node (lf 8191075032088930599054) (lf 9371927876426256826426) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14430052551) (lf 1157559257807093828) (lf 14430052551) (lf 14430052551)) (node (lf 1827025) (lf 8559982882616152113166) (lf 1827025) (lf 1827025)) (node (lf 3375413) (lf 135247849472036) (lf 3375413) (lf 3375413))) (node (node (lf 97318390292621) (lf 1157503178686709768) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1044909887320129544) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114456239) (lf 3355738132) (lf 17114456239) (lf 17114456239)) (node (lf 3178861) (lf 9224281855247157641254) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541666230281) (lf 9150404802561591132190) (lf 22541666230281) (lf 22541666230281)) (node (lf 1107986675685179542) (lf 111055640731668) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098999269854716100) (lf 9076689871766028861448) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243499579) (lf 882787994900398102) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447049751) (lf 9371927873127721943092) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 141303619682340) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 7305658327697637818380) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211535) (lf 1044919782925025306) (lf 3211535) (lf 3211535))) (node (node (lf 1315079681447624741) (lf 9371909869724328706120) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107668906183) (lf 1157552661676752978) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 9002758783581515202574) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 1126008766681628708) (lf 3293509) (lf 3293509))) (node (node (lf 11142112670088899674126) (lf 1157533965012746248) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027448519) (lf 9224047651573859532808) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 1044926379994693652) (lf 16174948529) (lf 16174948529)) (node (lf 3375481) (lf 9076680883258471776298) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42333143965709) (lf 9297978760649094119464) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622825) (lf 1157540563022135318) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 639588115316588556) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501134010) (lf 7453250300183650320406) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1269787) (lf 7896134305132256542774) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 1157552658723962918) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 7453367388276404027404) (lf 8389369885) (lf 8389369885)) (node (lf 3277083) (lf 9003056027753991962650) (lf 3277083) (lf 3277083))) (node (node (lf 57727112224777) (lf 9150548944137946316878) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246156383649867) (lf 630578715964833800) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7315742763) (lf 8707773007988211138574) (lf 7315742763) (lf 7315742763)) (node (lf 3457357) (lf 1108015258624950308) (lf 3457357) (lf 3457357))) (node (node (lf 7583703057) (lf 88520081571852) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 891787497707962376) (lf 5436448785) (lf 5436448785)) (node (lf 1675405039931916340) (lf 108856349179924) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3473789) (lf 909835981346619442) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1216014783430656015) (lf 9150512894450206359592) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 94905178124558541550600218) (lf 1157554856941944858) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 882782497342128140) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513899808129212) (lf 9076689879462610255894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 9372080996614564446262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5704851525) (lf 1157562554597195818) (lf 5704851525) (lf 5704851525)) (node (lf 14967070935) (lf 747675606019375118) (lf 14967070935) (lf 14967070935)) (node (lf 3408169) (lf 882798990016725028) (lf 3408169) (lf 3408169))) (node (node (lf 1342130966160048171) (lf 9298276023513268551766) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 59928551661581) (lf 6272532570977943535624) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1125982378402168852) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 8707745999584586399782) (lf 3375457) (lf 3375457))) (node (node (lf 64325524299827) (lf 88520215658510) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505580115) (lf 9076545756577952743432) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537855774774) (lf 945864778902454292) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 9372080975723843518480) (lf 9002920943954426413126) (lf 9372080975723843518480) (lf 9372080975723843518480))))) (node (node (node (node (lf 1368201) (lf 8855401011470265925660) (lf 1368201) (lf 1368201)) (node (lf 65424633258007) (lf 141297579147284) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327672045589) (lf 1125974681821003784) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812229816) (lf 1126034055449444372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252833928) (lf 9372062976718496792620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091067) (lf 108860308766756) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 76969169682444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 8707610884998695272474) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 9298276008120105762874) (lf 270367) (lf 270367)) (node (lf 48933166964805) (lf 1157540566243360838) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 882783596853886990) (lf 2105565) (lf 2105565)) (node (lf 3391803) (lf 945863679390810148) (lf 3391803) (lf 3391803))) (node (node (lf 130303739125901) (lf 675614719553486856) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1125974681820758024) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084542638) (lf 115454224138260) (lf 139654084542638) (lf 139654084542638)) (node (lf 3441009) (lf 9076743931454231822374) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11342585993) (lf 8855419026968287068190) (lf 11342585993) (lf 11342585993)) (node (lf 3825655849) (lf 141302814277652) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 9002920909869565952008) (lf 65426915254343) (lf 65426915254343)) (node (lf 13946306041455445753914) (lf 1044917583901655062) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1252047979033116695) (lf 7379535399074901999670) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325179) (lf 137449758998564) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 9224119711366920847372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 7305793443383040573466) (lf 3440913) (lf 3440913))) (node (node (lf 161631833489447) (lf 9372026963314640552008) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455598217) (lf 1157562557281550418) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 891790796242960398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260743) (lf 1098989367538040868) (lf 3260743) (lf 3260743))) (node (node (lf 12819226795) (lf 1157540562082611208) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 693629112761401352) (lf 14966972619) (lf 14966972619)) (node (lf 16443662547) (lf 1125991174495322132) (lf 16443662547) (lf 16443662547)) (node (lf 3473785) (lf 8560181056392919564330) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112711552868493) (lf 8855274917277769089064) (lf 112711552868493) (lf 112711552868493)) (node (lf 33539064487963) (lf 1157559254720086038) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116164759) (lf 7305550241306580729868) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372076526007534436538) (lf 7305793441184017317910) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1270064576834273307) (lf 9371900852629469298742) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548449) (lf 1157562554328760358) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 7453376395475658784780) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 765703198936973348) (lf 3440925) (lf 3440925))) (node (node (lf 128105521160329) (lf 9372062995410194464846) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173398221003) (lf 6272523563778688778248) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1941739) (lf 693636807732150292) (lf 1941739) (lf 1941739)) (node (lf 3195219) (lf 1126035154961088548) (lf 3195219) (lf 3195219))) (node (node (lf 11879686313) (lf 141296639819788) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 1062924286098178056) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 129749620244500) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3408255) (lf 1107994367903711282) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11745353871) (lf 9371927866530652176424) (lf 11745353871) (lf 11745353871)) (node (lf 138001260044443) (lf 1157562553523453978) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885015) (lf 1044912086343385100) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728959) (lf 9224281846451064619030) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8117414157133615939724) (lf 9298059835337991585850) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 116561924391109) (lf 141301337702450) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 891790796242714638) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 1044928579017981988) (lf 3244331) (lf 3244331))) (node (node (lf 129205167038635) (lf 9372026973210245202010) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 9002650693891923230728) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314408012) (lf 84665750994964) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3514795) (lf 7453376409769309945894) (lf 3514795) (lf 3514795))) (node (node (lf 64324987297813) (lf 88520215789582) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361361107) (lf 7305676339897124077576) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144050661371822262) (lf 1107994367903711252) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 6715371531134182948888) (lf 9076843028238220197958) (lf 6715371531134182948888) (lf 6715371531134182948888)))))) (node (node (node (node (node (lf 303113) (lf 9371765728147973521432) (lf 9076897073632771997770) (lf 303113)) (node (lf 134153036562613) (lf 141296774037518) (lf 134153036562613) (lf 134153036562613)) (node (lf 133055538430163) (lf 9002776794681489833992) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440393833) (lf 1098989367538040852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 9372080988917983051816) (lf 1187857) (lf 1187857)) (node (lf 1126003273486385306) (lf 93461307228193) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564270233) (lf 6124994649384040972300) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 891797393312612378) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52228882915351) (lf 8855401027962940342330) (lf 52228882915351) (lf 52228882915351)) (node (lf 47834058006599) (lf 141304022384690) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1098956382188765198) (lf 17114587295) (lf 17114587295)) (node (lf 3457327) (lf 107756703334436) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 9372063014101892137072) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 747672307484491784) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 1044919782924828692) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260771) (lf 9076689888258703278118) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1368215) (lf 6346436652957855711262) (lf 1368215) (lf 1368215)) (node (lf 135802102669463) (lf 93461307203604) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330785989) (lf 9002893888271801679880) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 7305604289999667413014) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 5704458261) (lf 9150404814656219037748) (lf 5704458261) (lf 5704458261)) (node (lf 4228341815) (lf 115457378631716) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 1044912086343516172) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 8560054946807259938842) (lf 3416479) (lf 3416479))) (node (node (lf 1319069) (lf 8855365006862502707272) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 1157562556476244038) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 1062927584633061390) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 1126007667169984548) (lf 3408193) (lf 3408193))) (node (node (lf 1062952877965025420) (lf 1157516372826439688) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232104534087) (lf 7231799291609604079624) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577380161132188794928) (lf 137447141048340) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3277173) (lf 9224471006431507546150) (lf 3277173) (lf 3277173)))) (node (node (node (lf 110512261177481) (lf 6420241649148895789096) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 88520752660502) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 8707908112678497615880) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067032763) (lf 7231871356900223533078) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 48929945346057) (lf 9371783759039157452854) (lf 48929945346057) (lf 48929945346057)) (node (lf 516153) (lf 141298384650278) (lf 516153) (lf 516153)) (node (lf 9224371956382669815962) (lf 882782497342373900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 9002902905366661087258) (lf 3293463) (lf 3293463))) (node (node (lf 100067236446375) (lf 9298122895628379537484) (lf 100067236446375) (lf 100067236446375)) (node (lf 7969930299079227113608) (lf 1157559260491448428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880488) (lf 7748515294555805351950) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457353) (lf 1098993765584617508) (lf 3457353) (lf 3457353))) (node (node (lf 3288719377) (lf 1157562552315494408) (lf 3288719377) (lf 3288719377)) (node (lf 13893165199) (lf 8707556831907562078216) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 945849385739436052) (lf 2007157) (lf 2007157)) (node (lf 3277179) (lf 8707809052178392956970) (lf 3277179) (lf 3277179)))) (node (node (node (lf 112161730035853) (lf 7896107275837910876200) (lf 112161730035853) (lf 112161730035853)) (node (lf 67624193450035) (lf 1157518573057687578) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061472918) (lf 9076437672385918910476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 9002893895968383074326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102265185861787) (lf 8855419040162426601526) (lf 102265185861787) (lf 102265185861787)) (node (lf 1450145) (lf 1157533967294447658) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 7748542315054057996300) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 945847186716147748) (lf 3195173) (lf 3195173))) (node (node (lf 8560118009301034123400) (lf 9372081013107238862932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 7748263089678137262088) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 882787994900283412) (lf 1925323) (lf 1925323)) (node (lf 3391829) (lf 909818389160411174) (lf 3391829) (lf 3391829))) (node (node (lf 168228903354419) (lf 909804099200434188) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948557) (lf 747672308289945608) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 945863679390810132) (lf 69827109511255) (lf 69827109511255)) (node (lf 7895963147455695224848) (lf 7453376426261984362564) (lf 7895963147455695224848) (lf 7895963147455695224848))))) (node (node (node (node (lf 565261) (lf 9372080980121890029592) (lf 565261) (lf 565261)) (node (lf 1499191) (lf 1157554856136638478) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 891787497708077064) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445145505848) (lf 1062964968028782612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072140) (lf 9371864818334892130348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 10804936740) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905995) (lf 6125012663782550487052) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 1062934181702828058) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798350) (lf 8855419042361449857082) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167328839) (lf 1157540566109143108) (lf 179226167328839) (lf 179226167328839)) (node (lf 106390194915959185433296928) (lf 7231799294908138962958) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277107) (lf 127550328553508) (lf 3277107) (lf 3277107))) (node (node (lf 59927477723179) (lf 141300800765985) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 891787497707831304) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 1125984577425457172) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3211625) (lf 8707773021182350671910) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 7896017198347805163550) (lf 1122313) (lf 1122313)) (node (lf 855785096552431766) (lf 107762944606228) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9003002018649834406084) (lf 8560181037701221892104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727731871803) (lf 747680004066017302) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30238650343447) (lf 9371864822732938641460) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 141302814277668) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 1125976880844144652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 882790193923768346) (lf 3547567) (lf 3547567))) (node (node (lf 3020234789) (lf 8855401035659521736776) (lf 3020234789) (lf 3020234789)) (node (lf 119310502125765) (lf 1157559258209747018) (lf 119310502125765) (lf 119310502125765)) (node (lf 1982698) (lf 7305658328797149446158) (lf 1982698) (lf 1982698)) (node (lf 3522881) (lf 1062958370958917668) (lf 3522881) (lf 3522881))) (node (node (lf 34637770743847) (lf 1157532865501102088) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322848423588720590862) (lf 8707538817509052563464) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175177937) (lf 891803990382395412) (lf 16175177937) (lf 16175177937)) (node (lf 3277175) (lf 1062942977795964970) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1946296333) (lf 7896026211044618059816) (lf 1946296333) (lf 1946296333)) (node (lf 16711622839) (lf 141297310908438) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 9224434961141814099976) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 8560036930209727168534) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454294) (lf 9371846809433940754486) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564861) (lf 1157540564095877158) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1062926485121548300) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 9002956948562189631514) (lf 3473689) (lf 3473689))) (node (node (lf 57727112241189) (lf 9298276018015710412876) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 1157560360539963508) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 8707754993589701623822) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 1108013059601661988) (lf 3293515) (lf 3293515))) (node (node (lf 7583703085) (lf 88520081440780) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 765686706262540296) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 1107978974740693012) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 1062957271447273522) (lf 3391869) (lf 3391869)))) (node (node (node (lf 43433863667727) (lf 9371864816135868874792) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 1157536165243994138) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 747674506507747340) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180253) (lf 8560181045397803286550) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 119859250970779) (lf 9372026953419035902006) (lf 119859250970779) (lf 119859250970779)) (node (lf 1613893) (lf 1157554858015686698) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9076861010750892507148) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 1107976775717404708) (lf 3260711) (lf 3260711))) (node (node (lf 58827831894059) (lf 9150666042126304673878) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 9224002615577585745928) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 1062931982679457812) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 7305793449980110340134) (lf 3391835) (lf 3391835))) (node (node (lf 31339638579237) (lf 1157554856002420748) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 7748380183268449107976) (lf 1728595) (lf 1728595)) (node (lf 1684415537923154006) (lf 1107993268392067092) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 9150485859658302554128) (lf 9224480030123436720196) (lf 9150485859658302554128) (lf 9150485859658302554128))))) (node (node (node (node (lf 9592613182896179609608) (lf 9150404801462079504412) (lf 9592613182896179609608) (lf 9592613182896179609608)) (node (lf 65425170161715) (lf 88520752545812) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135158341) (lf 1062924286098292744) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 1099005860212703252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 114908697059469) (lf 9150666019036560490540) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 141300398063652) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 9002704739286475030540) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 7231871359099246788634) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104918) (lf 9150666026733141884986) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430101703) (lf 1157560357318737988) (lf 14430101703) (lf 14430101703)) (node (lf 2105567) (lf 747675606019506190) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 137447141163044) (lf 3391797) (lf 3391797))) (node (node (lf 130304007577771) (lf 88519813005320) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 1062924286098046984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654084772046) (lf 107756703219732) (lf 139654084772046) (lf 139654084772046)) (node (lf 3244397) (lf 8560235097389424853030) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133852274697) (lf 9371765731446508404766) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651826838) (lf 111061479538708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 7748542312855034740744) (lf 1761367) (lf 1761367)) (node (lf 67627146502203) (lf 891795194289356822) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1252030385236410391) (lf 9150666023434607001652) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325111) (lf 135248588226596) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 7748380185467472363532) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 1062934181702942746) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 9298140907827865796680) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1157554860700041298) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 7453250295785603809294) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162439) (lf 945866977925742628) (lf 3162439) (lf 3162439))) (node (node (lf 11142112670088899641358) (lf 909801896485855240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858267791) (lf 693629111821877256) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818463007429755056) (lf 1062940778772611092) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3408249) (lf 9224254835848416624682) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 9371765736944066543656) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 1044923634303172630) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 6272532573176966791180) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501002938) (lf 882787994900512790) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437673631771) (lf 8855364996966898057270) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105535) (lf 1157554857747251238) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 7748515293456293724172) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 9224416956638909235226) (lf 3293467) (lf 3293467))) (node (node (lf 89464347826477860678582280) (lf 9371909873022863589454) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188956235) (lf 5534653800828964536328) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255266891) (lf 9076707889463073259534) (lf 8255266891) (lf 8255266891)) (node (lf 3490125) (lf 1126029657402867748) (lf 3490125) (lf 3490125))) (node (node (lf 11879702701) (lf 141296639705100) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 909801896485879816) (lf 7583965257) (lf 7583965257)) (node (lf 1675407238955171892) (lf 111055640870932) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3539325) (lf 1044943972181000242) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1216014783430770703) (lf 8855401018067335692328) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103916399583387) (lf 1157560354500165658) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901657) (lf 891789696731086860) (lf 8120901657) (lf 8120901657)) (node (lf 9445872510601273245884) (lf 8560199059796312801302) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 8043681238323460374586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704884293) (lf 141300398063666) (lf 5704884293) (lf 5704884293)) (node (lf 14967070927) (lf 765690004797292558) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 891806189405683748) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966965354539) (lf 9372081014206750490710) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 100344827939109294114897932) (lf 7231763262812585050120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 84664811470868) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408225) (lf 9002893904764476096550) (lf 3408225) (lf 3408225))) (node (node (lf 29140480991253) (lf 141296773791758) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 9224119709167897591816) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672243) (lf 1044943972181000212) (lf 140204444672243) (lf 140204444672243)) (node (lf 6198817661073102192664) (lf 9076707920249398837318) (lf 6198817661073102192664) (lf 6198817661073102192664))))) (node (node (node (node (lf 1630345) (lf 8855419025868775440412) (lf 1630345) (lf 1630345)) (node (lf 65425170161703) (lf 2416189460) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 7305793433487435923464) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302006923448) (lf 1126035154961088532) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946361877) (lf 9372080991117006307372) (lf 1946361877) (lf 1946361877)) (node (lf 12685058221) (lf 141300532297764) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 882782497342259212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 9224119719063502241818) (lf 3285391) (lf 3285391))) (node (node (lf 270365) (lf 9372062984415078187066) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 1157552660871446598) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 891790796242845710) (lf 1810593) (lf 1810593)) (node (lf 3506491) (lf 1044942872669356068) (lf 3506491) (lf 3506491))) (node (node (lf 130304812884109) (lf 1157507576733286408) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 5682272789415183171592) (lf 1695823) (lf 1695823)) (node (lf 139653681889454) (lf 127550328438804) (lf 139653681889454) (lf 139653681889454)) (node (lf 3457393) (lf 9224317884044176670758) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490069641) (lf 9150666011339979096094) (lf 13490069641) (lf 13490069641)) (node (lf 3825655833) (lf 141303082745876) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 9076707886164538376200) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946297033705294348346) (lf 1062931982679572502) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10671562903) (lf 7896044233139708969014) (lf 10671562903) (lf 10671562903)) (node (lf 12819292335) (lf 137447611514916) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 7305676342096147333132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 7748515301152875118618) (lf 3457297) (lf 3457297))) (node (node (lf 161631833538599) (lf 9298276015816687157320) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906181) (lf 1157554862176436328) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551554600) (lf 1044913185855258638) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293511) (lf 1107996566926999588) (lf 3293511) (lf 3293511))) (node (node (lf 11745452175) (lf 1157552656710696968) (lf 11745452175) (lf 11745452175)) (node (lf 122609439694991) (lf 7231817306008113594376) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846348531) (lf 93461844148244) (lf 16846348531) (lf 16846348531)) (node (lf 3506553) (lf 8707755008982864412714) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112711552966797) (lf 9150422822457658785832) (lf 112711552966797) (lf 112711552966797)) (node (lf 67624059232307) (lf 1157560354231730198) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002144061571270) (lf 7453124193896525578252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 7453367393773962166294) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834289691) (lf 8043744286519220420662) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105533) (lf 93469293297706) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 8560181039900245147660) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 91262820859940) (lf 3359007) (lf 3359007))) (node (node (lf 828759099802173576) (lf 9372081009808703979598) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119860593524939) (lf 630578717978099720) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846266603) (lf 82465788182548) (lf 16846266603) (lf 16846266603)) (node (lf 3227987) (lf 7231889380094826070054) (lf 3227987) (lf 3227987))) (node (node (lf 11879686289) (lf 891789696731193356) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 1098953083654012936) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 135247849472020) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3473791) (lf 1062960569982206002) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13892837519) (lf 9298239969427482083368) (lf 13892837519) (lf 13892837519)) (node (lf 855787295844155546) (lf 91262015537185) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384921) (lf 1062926485121302540) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893577273406) (lf 747682203089272858) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 990895282853224588) (lf 9371846811632964010042) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13691846853) (lf 141302814277682) (lf 13691846853) (lf 13691846853)) (node (lf 17114587351) (lf 909805195020632078) (lf 17114587351) (lf 17114587351)) (node (lf 3260715) (lf 1062942977795899428) (lf 3260715) (lf 3260715))) (node (node (lf 102266259734699) (lf 9298276025712291807322) (lf 102266259734699) (lf 102266259734699)) (node (lf 121509793849541) (lf 9224011622776840503304) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314407980) (lf 882790193923571732) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539297) (lf 7748524314949199642662) (lf 3539297) (lf 3539297))) (node (node (lf 93091568025198314593337364) (lf 78073982910478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133605361377491) (lf 7453250292487068925960) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117028513516011702) (lf 1126008766681628692) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 7895963151853741735960) (lf 9076861042636729712710) (lf 7895963151853741735960) (lf 7895963151853741735960)))))) (node (node (node (node (node (lf 565257) (lf 9371864807339775852568) (lf 565257) (lf 565257)) (node (lf 16376070325) (lf 1157533965415399438) (lf 16376070325) (lf 16376070325)) (node (lf 133055538446547) (lf 9076563770976462258184) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528440295513) (lf 1107996566926999572) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9346855575561) (lf 9371765739143089799212) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998013082) (lf 93467145748516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711884953) (lf 7748308127873434304524) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 909811792090529818) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 9150548933142830039098) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 891820483057057825) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 1125977980355641358) (lf 778333) (lf 778333)) (node (lf 3162419) (lf 108856349179940) (lf 3162419) (lf 3162419))) (node (node (lf 59926672416811) (lf 9372081028500401651824) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 765686706262409224) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 1062934181702746132) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3309923) (lf 9224263840848648126502) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1630359) (lf 6715371534432717832222) (lf 1630359) (lf 1630359)) (node (lf 135802505322663) (lf 93469293232148) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 9076680864566774104072) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979451) (lf 8559982887014198624278) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 5704491029) (lf 9371765743541136310324) (lf 5704491029) (lf 5704491029)) (node (lf 4228341807) (lf 141301337702436) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 1062926485121433612) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 8707628899397204787226) (lf 3449251) (lf 3449251))) (node (node (lf 1319065) (lf 9150512912042392404040) (lf 1319065) (lf 1319065)) (node (lf 99135164195684672269221896) (lf 1157540566511796298) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445732885817342951584) (lf 1098956382188896270) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 909835981346619428) (lf 3440961) (lf 3440961))) (node (node (lf 1433647) (lf 141296371384328) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 7305586267904576503816) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 765703198936973332) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3309941) (lf 9224480013630762303526) (lf 3309941) (lf 3309941)))) (node (node (node (lf 110512261243017) (lf 9150395800859894513704) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 141297310793750) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 9224416946743304585224) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578857179) (lf 7305658333195195957270) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84628054252200188107210772) (lf 7896107283534492270646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499761) (lf 1157532867514368038) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 891789696731332620) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 9224263834251578359834) (lf 3326231) (lf 3326231))) (node (node (lf 1384489) (lf 8855419052257054507084) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 1157560360003092588) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957033337000) (lf 9224254820455253835790) (lf 131957033337000) (lf 131957033337000)) (node (lf 3195211) (lf 1108000964973576228) (lf 3195211) (lf 3195211))) (node (node (lf 7583703087) (lf 639588115115261964) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 9002704737087451774984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 1044928579017981972) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309947) (lf 9076743933653255077930) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1171471) (lf 8855337967672552390696) (lf 1171471) (lf 1171471)) (node (lf 67624193450027) (lf 141297579343898) (lf 67624193450027) (lf 67624193450027)) (node (lf 9076798001593970114710) (lf 675616911396077580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 9076680872263355498518) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119857371906203) (lf 9150566945342316298294) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105521) (lf 1157536166317735978) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 9076707888363561631756) (lf 6376087639) (lf 6376087639)) (node (lf 3326245) (lf 1044926379994693668) (lf 3326245) (lf 3326245))) (node (node (lf 1044936280432255112) (lf 8855419057754612645974) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928820162635) (lf 8559919828922833928200) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925291) (lf 891795194289242132) (lf 1925291) (lf 1925291)) (node (lf 3424597) (lf 945847186716246054) (lf 3424597) (lf 3424597))) (node (node (lf 168229171789875) (lf 1157536164304470028) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432081) (lf 7231871349203642138632) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 1044942872669356052) (lf 69827109511223) (lf 69827109511223)) (node (lf 7896026197850478526480) (lf 9224263857341322543172) (lf 7896026197850478526480) (lf 7896026197850478526480))))) (node (node (node (node (lf 303125) (lf 7895981168451274506268) (lf 303125) (lf 303125)) (node (lf 31339772796951) (lf 1157559254183215118) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369429) (lf 909801896485994504) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955257345633878072) (lf 1098993765584617492) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429036952849072136) (lf 7896161321232462676012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 8657453092) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195859) (lf 693631311784656908) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056881) (lf 1098962979258662938) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550765582) (lf 9150566947541339553850) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 1157552660737228868) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 693632410356760590) (lf 1827037) (lf 1827037)) (node (lf 3309875) (lf 129749620244516) (lf 3309875) (lf 3309875))) (node (node (lf 59926403964941) (lf 141303082745889) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 909801896485748744) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399170220) (lf 91262015537172) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3309929) (lf 9002920926362240368678) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2751602697) (lf 7600878300367170224158) (lf 2751602697) (lf 2751602697)) (node (lf 1107989974287311014) (lf 108862456250388) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573217476) (lf 8707754990291166740488) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243630683) (lf 765694402843934742) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 47830836387863) (lf 9150566944242804670516) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341879) (lf 129753177489444) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 6272640659568023879692) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 891797393312727066) (lf 3383707) (lf 3383707))) (node (node (lf 3557105701) (lf 9150548940839411433544) (lf 3557105701) (lf 3557105701)) (node (lf 128106595147973) (lf 1157560357721391178) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7453232281387094294542) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1098987168514752548) (lf 3547567) (lf 3547567))) (node (node (lf 25841409253391) (lf 891787497707937800) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448523) (lf 9002686722688942260232) (lf 14027448523) (lf 14027448523)) (node (lf 16175145169) (lf 909818389160312852) (lf 16175145169) (lf 16175145169)) (node (lf 3309943) (lf 7305793452179133595690) (lf 3309943) (lf 3309943)))) (node (node (node (lf 3020038157) (lf 8855256902879259574312) (lf 3020038157) (lf 3020038157)) (node (lf 12416622761) (lf 1157533965952270358) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 9224470989938833129480) (lf 135804250415315) (lf 135804250415315)) (node (lf 138004481663163) (lf 9224119716864478986262) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7969822190145161576584) (lf 7896125297933001785398) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564857) (lf 1044926379994693665) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1107962482066341900) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 9224317877447106904090) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128487) (lf 9372062994310682837068) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979639883) (lf 1157562559563251828) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 9002902898769591320590) (lf 8255283307) (lf 8255283307)) (node (lf 3342667) (lf 1126027458379579428) (lf 3342667) (lf 3342667))) (node (node (lf 3288670225) (lf 141296639574028) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 74770146426888) (lf 5436448841) (lf 5436448841)) (node (lf 1675407239156768852) (lf 1125993373518610452) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3416479) (lf 1107993268392067122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1215997190170869775) (lf 7896134297435675148328) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 67623924883483) (lf 1157540563290570778) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385289) (lf 765688905285664780) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 8707754997987748134934) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 9298276005921082507318) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1157559256062263338) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 675618010907705358) (lf 8523604047) (lf 8523604047)) (node (lf 3309863) (lf 1125991174495322148) (lf 3309863) (lf 3309863))) (node (node (lf 1342104577880981547) (lf 9298239994716249522262) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59929625469003) (lf 639585915219591176) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 1098960780235292692) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 7453367402570055188518) (lf 3539291) (lf 3539291))) (node (node (lf 64325255864371) (lf 1157559254048997388) (lf 64325255864371) (lf 64325255864371)) (node (lf 1522266157846528083) (lf 8707610875103090622472) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923153974) (lf 1126007667169984532) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 9371864802941729341456) (lf 8560199086184591867974) (lf 9371864802941729341456) (lf 9371864802941729341456))))) (node (node (node (node (lf 1171593) (lf 9371765730346996776988) (lf 1171593) (lf 1171593)) (node (lf 30239992635415) (lf 141297310679060) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1098953083654127624) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238713) (lf 1108013059601661972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7674638256168252850316) (lf 9372026947921477763116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107373) (lf 108856349065249) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 747674506507878412) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 7305658335394219212826) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 9298239979323086733370) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661570236615) (lf 1157562556342026308) (lf 117661570236615) (lf 117661570236615)) (node (lf 1826977) (lf 765690004797423630) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 891820483057057828) (lf 3359031) (lf 3359031))) (node (node (lf 103915460059277) (lf 141296371138568) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 1098953083653881864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084772014) (lf 108856349065236) (lf 139654084772014) (lf 139654084772014)) (node (lf 3285391) (lf 8707809049979369701414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 9297996769550045495326) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974220062870) (lf 111059332055060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106587207) (lf 8560199052099731406856) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946306041455445885018) (lf 909809593067274262) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1252047977422454807) (lf 9372026952319524274228) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325103) (lf 141303753916452) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 8707610877302113878028) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293455) (lf 1098962979258777626) (lf 3293455) (lf 3293455))) (node (node (lf 30239724216359) (lf 9371927884122838220872) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 1157559258746617938) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 8707628892800135020558) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 1044946171204288548) (lf 3211591) (lf 3211591))) (node (node (lf 11879702699) (lf 909801900177178632) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 6125012661583527231496) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 1098969576328445972) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 7453376411968333201450) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9887797121271134814221) (lf 7379535391378320605224) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1531963) (lf 1157552657650221078) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 639588116256112652) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034554964132026) (lf 891795194289471510) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859676187) (lf 9150512902146787754038) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548473) (lf 1157559255793827878) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 9076680866765797359628) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 9003074042152501477402) (lf 3375389) (lf 3375389))) (node (node (lf 89464347826477860678565896) (lf 9150666037728258162766) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188972619) (lf 630578717038575624) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255266859) (lf 9076861011850404134926) (lf 8255266859) (lf 8255266859)) (node (lf 3359055) (lf 1108019656671526948) (lf 3359055) (lf 3359055))) (node (node (lf 11879702673) (lf 1157516373094875148) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 945830694041714696) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028083) (lf 115454224252948) (lf 139104933028083) (lf 139104933028083)) (node (lf 3359103) (lf 1062958370958917682) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11745239183) (lf 9150548923247225389096) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393259) (lf 1125984577425514522) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 909804095509004300) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 9002920917566147346454) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736230924) (lf 8855337977568157040698) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857270853) (lf 141300532297778) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 78068681179150) (lf 17114587355) (lf 17114587355)) (node (lf 3506473) (lf 909820588183601188) (lf 3506473) (lf 3506473))) (node (node (lf 1342130966965370923) (lf 9150666044325327929434) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912724082885) (lf 7748272096877392019464) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 747682203089190932) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440993) (lf 9076680881059448520742) (lf 3440993) (lf 3440993))) (node (node (lf 64324987412517) (lf 1157507577135939598) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 765686706799460360) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 1062958370958917652) (lf 135805995245751) (lf 135805995245751)) (node (lf 6641539518842936737816) (lf 8707908146763358076998) (lf 6641539518842936737816) (lf 6641539518842936737816))))) (node (node (node (node (lf 1237135) (lf 9150666010240467468316) (lf 1237135) (lf 1237135)) (node (lf 65424633159703) (lf 10804822036) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 7453367386077380771848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854496202495295672) (lf 693636808403271702) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 29139004497941) (lf 9372026949020989390894) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091061) (lf 111061479538724) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 891789696731217932) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 765696602404110362) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 9372080998813587701818) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 1157554859894734918) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 909805195020763150) (lf 1777873) (lf 1777873)) (node (lf 3522875) (lf 1062957271447273508) (lf 3522875) (lf 3522875))) (node (node (lf 846773498580123788) (lf 1157509775756574728) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535523139655) (lf 675614713312362504) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 129749620129812) (lf 1974385) (lf 1974385)) (node (lf 3482023) (lf 9076843010646034153510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342651529) (lf 9372026940224896368670) (lf 11342651529) (lf 11342651529)) (node (lf 8120639543) (lf 141303619682324) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 8707809033486695284744) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 1098960780235407382) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14429708439) (lf 8043618185729653817398) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 141304022384676) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 7453250294686092181516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 9224254827052323602458) (lf 3490065) (lf 3490065))) (node (node (lf 100617059377319) (lf 9372062992111659581512) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 1157559260223012968) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598065704) (lf 1062927584633176078) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342663) (lf 1126010965704917028) (lf 3342663) (lf 3342663))) (node (node (lf 11745419407) (lf 1157554855733985288) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 7305604282303086018568) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 882798990016725012) (lf 16577880275) (lf 16577880275)) (node (lf 3187075) (lf 9002902914162754109482) (lf 3187075) (lf 3187075)))) (node (node (node (lf 94568470151309) (lf 9297996775047603634216) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624059232299) (lf 1157562553255018518) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191327264458147414166) (lf 7748272099076415275020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 7748515298953851863062) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102815008792731) (lf 8855401025763917086774) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 141298653085738) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 8707754992490189996044) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 882796790993436708) (lf 3490079) (lf 3490079))) (node (node (lf 1044936280432255142) (lf 8855401042256591503444) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128656686547147) (lf 7231754255613330292744) (lf 128656686547147) (lf 128656686547147)) (node (lf 15906726091) (lf 747680004065902612) (lf 15906726091) (lf 15906726091)) (node (lf 3277139) (lf 7305676356389798494246) (lf 3277139) (lf 3277139))) (node (node (lf 16174686381) (lf 891789700690919436) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 1107960283042971656) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 137447141163028) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3506559) (lf 1126010965704917042) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13892968591) (lf 9372026945722454507560) (lf 13892968591) (lf 13892968591)) (node (lf 1126004373065261226) (lf 91270269943844) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564368585) (lf 1107962482066096140) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893308837950) (lf 765696601867190298) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1302559) (lf 9150503897146556252218) (lf 1302559) (lf 1302559)) (node (lf 14228717765) (lf 141303082745906) (lf 14228717765) (lf 14228717765)) (node (lf 14967038111) (lf 945833992576466958) (lf 14967038111) (lf 14967038111)) (node (lf 3309867) (lf 1098971775351734308) (lf 3309867) (lf 3309867))) (node (node (lf 128654538801323) (lf 9372063002007264231514) (lf 128654538801323) (lf 128654538801323)) (node (lf 130305886871749) (lf 675614712372822024) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749316948012) (lf 891797393312530452) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162467) (lf 8560181054193896308774) (lf 3162467) (lf 3162467))) (node (node (lf 93091568025198314593222676) (lf 141296773922830) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970954121427) (lf 7748398197666958622728) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144050661371592886) (lf 945866977925742612) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 6715425574329711493144) (lf 9076897071433748742214) (lf 6715425574329711493144) (lf 6715425574329711493144)))))))
set_option maxRecDepth 524288 in
private def p31913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x159c2cb47258e4a0b2a808c529202205ca380c7010d320c22884c1af027144161ee91050a4d43be87782caa20f16dc2fd5105865a0f1a881c3c70aca165a880c26b03d143fe356877ca0db04fc11646c1a0da1b0287ec6a70f6d43ee09284e500ba03ea87cc7750f9e1d923bcc6ab0ef2143287bc50d0ee61abc3eb867ea1eb14441e350f3862200aa3aac77b0ea943c611c85eb059619fc877c72321db1f643eb50eb8f821b02874cf49092a3cfa38ac7cf0e29439e0b28029068d1b4606e875d0f561b42872ca9515260baa871c26d1f51274e4ea89d305d52aee55d8abf05d5438609390cf0a420baa86fc5bd0a5943762dc90db8ad614b214ec29d040543662ae852c95bb0e9c1844ac395be2b741754ac195822b0c17545718ae21b0286bc7970df943562ac8172a1a7000c6cc4a298ab215446e44a27944e28a417550d18aa605d2867c127019d43362a98f38a19715c437450c98ebe1d723e3c7710f8d431e03a90c5a17e1ce24afc44112be0c2a861c5670a59430603a86eb217f1eac35a50bd8ada0d8a85dc6810c0142e63ec8718a16f158c296467f8d1219fa85ac7cf0db142ce34785a705961e743cf8728a1631a2c347857ca15f1d2c1ab50ad8eba42ae3d587c2a0cf0cbc18b47698fb21da281bc7d90ead1a7e1f987610baa1a7c3d347938f7e1e4a4c0c55902e640dc1aa491fa0e604e242ec7810a51216e37686c38f2e1b0a31ac497140918a634986910c5218ac31886351301215e34b869510ba215c298885a922716fc83346298d261a4485589130c52247a855c62f0c462442854ca310611429e3b8873ca14b06bc0bb50a38d2a148428d85c50866107449450a193b20024514509f802e059284ec39d2055425634b869521291a863508700a1371564832c357206e05da830d0270611203e35086f08e931bc418686998d421cfa027c563026a1a5c34a86930d22146c28a804f0b7a194432990670b2a17e42fd848904ae12f41ce8435041a0edc3a481e920e21c2458d86990e6e0c323a4cafb13b62bda359c7c10d65013e2b186970d22013c2ca470b829a2ada34ec3a7101d036e830813c809f013c09a82d505c608bc2b186970d261a4416e839d01b6195c328825704fa16e42e08597034e05e42c4869d20be2ce453a8b23168e2d341db8b2f092a15441ab87490d361c2c832505f8432417c82b469d9472426c10c905720da1a7284dc5210a362d345a0909b06120c6418e90771629426e39b86990e1241968258ab694731a5c34a85430a8a0c640a38309027228c639e87710ddd036e1ce804f026a0b54171822f0d2e1a54244909b09660edc1ac80db14622ce451c86990e6e0c2418c90650a862d02832c319063a0bf458a4a398d2a1a4c3ad83f308120c0458a8415169a16e42ec4a318ac61a5c349869104321a7434c870903d2079412b86530b72165c0d3813d0dde1a7c39e830d087e2cdc0fc8a388d3b1a5c34a86e90e6e04ec1868309028e10fc18c88eb0a962cca06dc56316362c8c535821901b61a4c348825704d2194c57285b903062c840d39065027a1a7437640dba0ae1c2c387869b0d3e1b443b080db07e6029c518509b8ac6146c28a908f097923ae34b86950a6a14dc475404f8ac6013c84cc5b90a59425e447830ca12b14d429b896c809f158c0278afb211f1704296404f9606424c02783ed0a361454244908f0979424e2b190918d2e1a442ca508f873a0edc57b8a05887e276e186895f87ea223e39b85718f821d6a027c5630d2e1a4c34882dd05aa195c13e85950b2e0e740d38179037a16245028aff0ae2013c8478af9101f1544815475f8f561d22027ca67073a0fb458185210a36145417482dd06c20e041db80fb13b62bdc22e843f061a1cdc39c86990d361d6c35a83f500ea01cc06b804f101d15c658086910d2e16541f68b030a42146c28a842d15ea10543af85290aa22be41db8af708ba10fc4af8571111d1d7e3c2869d0ebe0fc421f844315ee009c526508f95f21254533508d8862236a373c6a10dcd422e5708013151142261c08300a10f086421f9070a10b17242e3908383ce420683783f2a0ff1dc43b0507ba0f614a283ec52907e641ee3c290798f2e1d7a83bc43105fd41d61978542a0cb1a54349870d0ebe079483283f2a0e714a437487c10f0141c61fa81e920df1d843b8870ea0db1f04384506b829a04ea834c219208714a482181e8a0cf1a5434882e305aa17e42fd845b045941962e590638b9a23ba830c6e90d321c240f4505f827a41768068708a0b71c2434c86e90275416610b8a5ca0af08640f450558f0a14a2829c7bf0dc54146825904fa08614a2826c6950d260b8c16e82010bb5412e0fb81e6a0931544817500fa01e1d22823c1f9208b14a40f390438f0a41063cb870ca07f00f404c503da02605d281dc365205d256e2f4895aa05740ac1ab5039a06a0d5a81bc6ff206b1dc43a65033952a0534587503186d60d52817d02b06a940b60098ab6a057405c3a45029861a409e80e87468e631efc39850258d2a1a4422c85f8a047087c09d50218a520c3480fc781203b1f0439b501b8a5240440bb50198f561bea80bc69b202b1e0c29450138a52404637d900f8f561e0a806c7c10dd1402e34b86910372165a45ac6970d2a14dc29a88b4a0132bac0a68a88a00f0b9c171813f02bd) (ReplayFast.packedGroup 6 0xfe417c854506910fe6348869711da041c42a8045005a1a4c479852105d20b8c1fc85752282221a1fcc6930d2223cc34a88f111b6171c34b88ed020e215429982c9167a11b45a24107808a00b4291852105ce0b8c083852f21cd07460148164820f041c16481d1168a2cf41fc846d808a0b2434886950d26148428a85d90b6e16ec5a38b35000e2c441978b1f08ba10fc47143f98592041c02282f9000e2c420e8c6910d2a23c434988f30a42146c2e285c711b60be42194107808a00b416486910d2e23b434988f30a46148428d857507f2221c89b87eb03a20e6c1a4804b00ba14bc40b846d11b6133c2d18106899f011401686910d2a23c429082e905c611d489f41078d261a44479829509a61a5c47683d903a6048434a88f10d0e0ba4083446d8d261a44479829509a61a5c47683d903a6048434a88f10d0e0ba42e38471020f183c3da87b70d4a1a9c36c86bb0eee03d4046850d01a6041c033811710690746348869711da1a4c4798575110e0fe4022802d0d2a23c434385210a360ba417182dd05da0be446d85c708e2133c0e8852f0c1e1ed435287650842034440280a111890746022802d01f30b9c1718166808b1a4434a88f10d2e23b417382e3008a14bc299885501f2059a023c6910d2e23b434988f30ae60b244f68053008d03e6348869711da1a5447880450a66010c42a4047a266205a022c2c90d221a54478869711da1a4c47985230a42146c17482e3008e15d42b9888711a20fe4022846d0736012c02d805d0fd6205c09081d309a60a540e886b90d4a1b6407a80f701f211d4402850b003203321fcc6910d2a23c429082e905c60924826913e808b1a4434a88f111b611c434988f30b8e1a5c47680470ae623442ba888705921a1c17382dd0c1e1edc35386bb008a44dc3f581d307f10116348869511e2236c238869311e6171c343860f0f6e1a9c35d869711da011c2b988d10aea221c16482e705ba01141fcc1a503a3012c02d87eb02420fe2023c2c90d221a54478869711da1a4c4798687137e01140e8879b0d4e1edc826804711b6171c238860e808f1a4434a88f1059226fc8268b3d06821a5c476804503a21e6c35386f516222acc23a8805008e21540098156a09b091c1248855008e2012559c2c9137e2cf41a086910d2e23b402281d10f361a9c3db869511e21a1c290851b0c1e168e2e2843283a31a4434b88ed0d0e168a022c1d103a6215402287ea8a17148417482e301a111b616486910d2e23b434988f305f223442b989bf06822cf207cc0d305921a4434a88f10d2e23b434988f30d0e148c290851b05d20b7421980f90b8a205c307846d01e21edc2ba85730d4e221c46886bb0736016c3f581d307f30f6404842c98ab61a4434a88f10d2e1a4c290851b0b0e0fe4164847108e6236c46682f9085d0a46148866885930fe434b86930ab6161c2c486910a360ba416e850b0592231640b805d01f90b26559856f0d221a54478869711da1a4c47986870a420ba417184d3052a19a423687cd0592091c12486a510aa20143cc80d10b52011c1ea88cc8a171a4434a88f10d2623cc290851b0b8a171c846446d852a134c30786690f6a1f3c3e643f98d2e1a4c2ad85870b122acc2b786910d2a23c447688f30d0e146c17482dd118a215412381d122860fe430787b50f6e1a9435387cd0f3616a428583d90cd21fac14a805b22610fe634b86930ab6161c348869511e2148428d846d08e211cc47188db119a0fe417c904d0865450e34986910d2a23c447982e305ba229e2e285c9114d450689b87eb006644fe0688804a26f148c17482e700b6026a462c55b227a2312897caad001e28ea399c7710e65231634888c505c60b7489788a78416229a897c6910d2a23c434b8693156623cc2e48543167d231634b86930ab61624348869511e223cc17182dd05aa44f429685c1053a229c2e4912f22762312897c55b0d2e1a4c2c482e705c6066c4f78043225e00840ae4ab38ab644dc559913d8b7614b2559c6910d2a23c434988f30d2e0b8c2ad8589053a229c2e48b010d221a54478869311e6229c2e48ab2a25717245808ab3a2562aca89bc6910d2e23b434a88f10a6223342ad8693227a161c89f839105f21a4c34888f30d2a23c446d85c7226d44fe17182dd04161a4434a88f10d2623cc45385c9166e148428d842d1626236c20b8a3ea27b44fc290851b085e1a5434982e305ba44f289fc6970d26156c2c3869111da1a544788531119a0b8c16e82f9227b08042f048c584fe231289dcb4f15de09ac580513995da27b40c48ab0a26f28fc00489eea26b148417482e3019a006406851338a360ba416e80fca26303f440b512f941e1a4429182e905ce270404c80870fd544b616e82d5009e0a02895c1f5147d44962e09124a2531a5c349855b0b0d449e839813ca24b1a4c3488651096e013a34cc6f10d320c2a891c2e705aa00a401181c0a24309ac57f511f842e036a88ec2e705aa009400f81c08d3705cc37d869b0f061564294511b830a404288cc6970d2615842c341db83b6057287ed0fd0e4d44161f19104a20714543489102822f0b5428a8116a22f049407c50f98a1a43e4210510585f20d121acc3dd09ea443c882852706b2445623f8300a22705040ae51118b7a08c22dac6970b69443e26a84d7060144361ac83c6a217)) (q (ReplayFast.packedGroup 6 0xb9c171815e81171a5c34885232206166a023c0910d221a5c3f891351016148c17382e3039e022c023810f02ca0504881904c821f1a5c34a8542808f1a5c34a80210a86011a045c0910d221a5c3f882e30d7214bc84f8067003e00840458959079a0aac44f807b107e043c0e581da821f1a4434a8697130a44d4405824908ea047c025868705c60b5404686bb05261a9c156810e85571a4434a8697130a44d4405824908ea047c025868705c60b540e2808d0d760a4c35382ab021f1edc022860d0bc608d2045d09f0042019c04886b90a5e1a4434b913510161fc40e783d70d2a26141248475023e012c34989870d0e148403e807f107e227c15881c505260234045850907a6030c1e8810f220a1b744b186af0b8e1ecc30742938d221a5434b89850492047c34989870d0e0b8c35e86a90e520b2c14981db83b6225a84fc6910d2e44d440587f10122073c29182e705c641348899102a09b02443488697142f166c355c6970d220b9c16a814103820d162b38594839f1a5c34886950a2a0ba417382e305aa009c01180290232059441f904d0a8625c418880af12b201ac4fb40918d221a5c3f891351016047c025887f0066073c355886d142e1a9c35d809101160f34033895906220d1250bc1cf00661a4434a8697130a092423a811f0d0e148c29086cb0dea1edc06480ab132e0d1c29781550c1a04d42f19058932f1a5c348851505d20b54188802312b2264c08c806b107d1aae34886970fe221fc0e79135101600cc34a8985049211d408f804b0a2a0ba417182d5002e006400e801b0092046441f86ab01221aec35386cb0192236e056822d00891aae34886970d2a148c290851507a60f341e88959078e0e042a2834287af1a4434b87f10d2a261489a880b049211d408f86870a46148428a90e7213e0f4c1e683d707a2256449d831111b621fc01980cb132e1b3c00b801900361aac1e38a170f7a0e0482c912b0685236e34b869106221a4c4c38695130a14840218345220a01fc4b185c70b2e236c51f50e78d221a5434b8985226a202c1248475023e1a1c17382e3038a073c44f887f0282439c06589970d9e006400e86ab142e1ef482c815f2257178c297860ca13f1a4434b87f10d2a261489a880b049211d402582e705c64234016909ea1cf00b417182e70d221a5c84fc03310fe057434b86910a2a0ba416a8021004a05044fa8119113e01a441f508d823e032c04886cb0f721aea82cc6970d22148428a82e305aa119411a897101620112826c6970d22148c17482e7062a00741898959013224ec3f8803500d6264a1a2c6910d2e148c17382e901321fc42908515079a0f5c1e9895912760f441e3838106891c5e3ec8716a01f172410288b6a0170ba4171852101992c3622089709567092430580cb0f7a2ac63bd86ce92a30c7458a843f1619221e34b8691037e165a07bc29501ed0a462e482908593221c1648b0906422c3a41acb0115ae0b8c16a883514b523362a180430a8920d6116883490d71a5c34a86930bb214ac2c448178d2e1a4440b85311199205e34b869110d624ea3b7c533102d02f6290851505d20b8c16a80bd219e005c08c46ad8d5a1dba4a7c7d90db9252e3e087a891e309b482148ed8d2a1a4c34885b70bf217ec2ed8435041a07ac471c3f120de0792443c2c9064a221a446cb1f166a10fc5a348058d2e1a4c3488805111a261a46dc52b0bb1234604d87f0919b14dc43f48c5962a0dac597486b8a6621aa44ec6930d221a544c48697130e148c2908349128214c401a89bc911b15dc44e44d18d2e1a4c17382dd09a2163a402c6970d222012443c31f163921b634b86950a961a444c2880b10fe24ec29b80371379201e581905915b120162b98579112d1fbe34b86950a4614841a2854287a3221c43685c5100a14bc34a8691129e1a5c4a58687226a201c23a860f0f6e1a9c3cd888d07a21fbc456c1d3114f0f642d3488d8b522012443c6910d2a253c17182dd048a080445643d18a460ba417382e300760f440ae486d8d221a4c4a88695129e0b8c16e8203225622b2115c22b0bfd21561a082fc82b31a5c34a81590a8920d610b80448fd71a44894869712961a4c4a882dd05ce0694446857515620b8c51e87eb15fd205e01989bc900b1a54348894f0d2e252c402886d0a662bf455682e305ba28ec3f5c2010fd5201617382e302ce006c0af47eb83ea22b23e9d01f0a511e6634a86930a42146c2ed85e10b7610ba3a9c01f01311d462b3900a8d73148c29082e705c6010c87345a98d2e1a542a245a38efe14a2285c529201e0d4a268d119033d133e36c87cf0d9111b617182dd07f3171410543d180420262164c9b3135a0c744de42c78c1e0ca43dd879f0e89011e17382e3213d011602386950d2e01142a1410785c60b7410040478d221a5c476869511e201144668531225d01162918045005a148416483470a5e0fe417686910d2e23b408388d107a21a4c479857309a21a54478868705c60b74023804b06ea1d443a986a50d521e643e985a9058e229c33440478d22041c4688045005a148c17482e70136011c3f543f9808a00b42908523068a0b26348869711da1a4c479810711a215cc022802d0592145417482e705c60b7416a8023004e0c4c08c90e114b2238c41a80af1009041e022802d0d2e1a542918521020e) (ReplayFast.packedGroup 6 0xbb434a898904921714023868705d2148c173853101e628ec01a80c30fe61d4c52b40f78d261a4417485230a420b9c1a4889d12821fcc1648023013103ce1ea853108e60b1a078cb1d1666295c2208974819b1a5c34a85230a2a0f1c1888542817b062c55640a186620bf204fc5b70a590226044809f04da09bc56f409f95e609a4582409d834e166a028c6930d220142044ca6514f609ac533407d8d2e1a4c2c440558d2e1a4c2b0858880a7011c34a8691123a14cc430404d95a62d0410c8afc808f1a5c348851b05d20b74023804d01fa2082028c55d0cad013602386910d2e148c17482e705c60b7416a80510156015404d90e10fe2202c02683d100a6264406189ce809b1a4434a8697130a0b741718693130e0134807804d0d221a5c17382d505ba0b8c02880ab00aa43841e6880a809b148c023804d0a360e5c1cc856f0d221a5434b898505ce0b5416e82e300a202ac02a90e11016092423a82e901361fc43498987052a134c08e86870a4214542e285090cd21f3435287750f6a182c2f1846112e2110c22289e91376022428640558d221a5c016807d12c611b44058693130e134c14a809f0d2a261423a8249013a047402a409f809a014405586970d22148428d851505d20b8c16a80d3022a20fc06a80d7123225ec260864f07f101f6026805101561a4c3488697130e0a542698695130a1a1c290851b0a2a0ba417182d50b8e11c403e80d3022a20fc06b897b098212f431083ed0cca1f443538767083e0284148407d8d221a5434b89850d26261c02880ab052a134c29082e905c60a44238811d0492028402ac0cb099e03ca026c04d00aa1a5c348807d12f612d402880ab0d2e1a44290851505d20b8c16a8017003a046422f883f12e202bc148404d8d2e1a4402a805100fa25ec25a809f0d2e1a4429182e705d2011c04d87f1017a01344c840bd8d2e1a4402a80d3019a258c05e8695130a0b9c16a82dd05c6014405590e11016092423a852305d2011c04d87f100fa25ec25a84b90d26261c14a84d3023a1a1c061803301e621fc36c86a50f6a1ae4297860f0c1a17142f185c2819b1a4434a8697130a0b9c16a82dd05c6014405590e11016092423a852305d2011c04d87f10d26261c14a84d3023a1a1c29085c7014203dc07986a50db61b243da86a70196183c3b380350a5e108449d82ed069102f6348869705ce0b5416e82e300a202ac870880b0a460ba4023809b0fe2015403e897b096a148428a809f019a00cc43f81cf08be02f44b880af107d033634886970a460b9c174804701361fc402880ab0a4226444cb8053220a1faa04fc6910d2e0b9c16a82dd05c602ac870880b0a460ba4023809b0fe2148428a893b10da00d40e789bb08be2c344d9407d80a202ac34886970a2a0ba416a809f09d213ac4ac883f00fa046205ec51501560b5417481190d2e1a543488521017a008c010880b08be17e482c409f80aa034c04f80510156011c34b86910a420ba417180cd139e03c4405409f80a202ac34b86910a420ba417182dd019a202c04f829280ab014405586970d261a4428a82e905c60b5408a883f00aa25ec06b846d101602b4022824514f615a48888650848b1a4c3488697130e0b7416a86210c5a0aaa078c6910d2a1a5c4c2824908ea1a4c4c3829509a6047402386870a460ba417380f30db21a94364877501961434016808911a1015602880ab0d221a5c29082e905c60a4407886910d2e0b5428a805101560ba408a883f0d26148428d80af015a25c4022805509a2258c1fb84bf08c215a42fb865280ab1a4434b80f1048a01544b184d18142286a078c6910d2e0b5428a805101560ba408a883f01aa246412280f088db0144055900a87f30154148c0cd10150156348869705aa145402880ab05d2045441f8521015e02b44b8804507ee0154230424585ba0b542b68569050503c6348869705aa145402880ab05d2045441f80510202011c12289cb01e227d2122c0ab0d2e1a4417382e305ba0b5400b80230042438440580af015a41644b8804500ab17dc29640518d261a4434b8987052a134c34a89850d0e0b8c16e82450d4a1f34028856f052219a41fc88b680a3015412286a5008e1a5c34885230a360e6c02889d1003203dc35e896305f224ea028c46d0d221a5c02382dd05ce069444b852305d201440c887f1148e006404d446d8d221a5c12286a50f9a1a4c4c3829509a61a544c28687052219a423688b680ab011c34b869105ce0b741e884d1034a225c402805513d9134602384d081ef1a4434b852305ce0ba4023809b0fe21f343b286d90d26261c14a84d3023a1a544c286870a36171c23886690ade1abc07b842100a60bb41cd87ea8d5f1a5c348852105d20b8c05086ae8d7b1a4434b852305ce0ba4023809b0fe214841718991006a1abe068880a848b1a4434b8245020e22da122c6910d2e1a544c286c9048a44d44054245848a047423a809f018d1aa634a8691220d142634a8693084e0f5e2dd85d887a71ee436543cd9382030c51f42ab85022462149c201116d076e34b86912215072e1e2859a812343f416540478d221a5c89a880b008e024403b80790b35024634886950d2e2614291851505d20b9c17182d50132006400d803d0076046440b854b107e236c52b40478d2e1a5404880470086150c04880470036))) (q (q (ReplayFast.packedGroup 6 0x2b2421f8acc900b2ba421f8ae488eb1a5423a8804901b407437c480b8cbe00ca403c43f16751afe56d821f14bd11d634a86bf212a11d2402c6bf125e14cc43247f38d2a1a44023897f0a6621ea1e6c3cd07961a4c02283cd0c4e23a23f8c6970d26011c4bc862712191fae24483f48fa305e42c447cd8c6214a23e1c54f0a511eee3498691126624ac31289308f6f42a409e44458d261a4422283cb1216189448444458d261a4422289028f6b18fc3d9d0170f851e7657b8b2511e229aa3cdcb1b164a29ac24b86a48f3309b4538476f8a6623e23b3cb05042e297a3a9cb5115b22c0c36c8a748db7086436cc26d01b51b2e36586db16451b2e36c86ca8e8b069c89346e1834e036a36ec8d30bce254a36dcb1b0886293a36cc43f088e294a35fc6970d7d10be21785d88d9f069c80d409d873a0272327c64f1492201c10d8ac48d9b134c34b869507f2189c42b89150a6e23da1fcc6970d2a1a4c1fc46cb9672110452e46c9a14e0c3235fc875212a24b2269c6950d22011c40b84d30a6a24fa35ec63f215a0fd235dc44720411ae61fa839d212d1abe10690428d5b1cdc20d46318c5618c401946a7887e1a9683d83f48c1b1a5c34a860d11d6232429988ca8d371dc43b083f48cd3155c80d464f900e086410f8a4c8c1f2b4c02680db15f9183634b8695109e214429888488b8f41cc09d45a791be213429988e08a9721c4439853110c5134e34a8691102e220a268c2172085133e0c2858889371d2409e44758a6221da238c21915f511b65a68b390a122c52222c9690c4e25aa219c219224d107e3c48528883710d418643f9930621f429b893887d72b545a3821915fd0f363498045117e189446143cb8c6618b40194375a23616221a2c36506a90ca61b58a688593154c81e42c7835e4042155c587052b0d9428542938ab21a6a148c9f106e22d2a123c54f123d0916294820ba03e0c22102c1dd012d078627e845c83a70fac0f08098839f0f6c88641c787c6135c29340fd824a03f2084c47909f60f7429340f78ab61672078c2ef079e0dd2068c68d08e2143201dc10b093600e635686e0806b07dc0fd8dd2806700cc00b803b05c60b7434886930a4200d428d843312ca1a544c480390d221a4c17482e30a420344406803b0066270451f80c3003e296a067c5bd0ca500d6019803b0d261a44174852105c60b7400b8021003e033c4068205106a00d445c81f9149a030c4d340c78d3204ea01ac6910d260ba41718033003e148400b80cf101a008401a80c90a5e1a544c4851505aa08b447980c7016225d422f891308c9031e23a8249023e1a1c0638a4d14921b3c10c877b0f7a183201ac03501e21a4c34886951312011c29185210a6214cc4a0888500860d1a078c0230065032634b869520e900d601d8b3f155a1a4c34882e305ba00d2047c5bf01ed01de12381568073172c01c40418b7e409201fc38100c100e610588b8806b28ec10581fb117100ce01d86930d221a544c480470d0e0ba4290851505aa00cc4a083d50a6211cc01a802d003a006408c884300ee2cfc5058b1d14ae0424047880d007200fc3f9888503a6091c2d3879d0f3e1eec020860c811f046c34986910d2a262423980470a620f5401d86870a42146c28a8249015e25d423285e30c1a1edc3dd87bd0f721e7c3bd87770e8a1b3c28683290196106c176843312c901062f18447039d00d602386930d221a544c48033128214c417485230a420b9c17180990fe6010401380cf101a00d408789bc8083011c34986910d2a262401989410a62148c28a807714162c740208b29078e0e9c4ae40778066043a020c6910d26148c17382e901321fcc0238695131200cc4a08531141626f4164808705fa0e044f540338d2e148c019831100820234881404180660c4402386910d2601dc3f983d903a6048434a89890d0e0ba4290851505aa00b400c804300820464442880d108614cc12384750b4e1e743cf87bb0d9a183406485e30489023634b86950a46148417382e3068e444c2a240338d221a5c019808d068a4472046c6910d2e166a019c6930d22257404680770fe61a5c17485210a2a0b8c16a80cf02322034421806b132600cc2cd86ab1109023602383cb0d221a4c03b87f303a6048434a89890d0e0ba428a82d5005a00640218119110a210c299806b0b4e023c3d0877b0d7d01de174852305ce40fa01dc6930d221a544c480470d0e1714078852f226a203412484750c1e1edc3dc879b00ee00ec45687f280771a5c34a82e90a460b9c04c803d0076152a03bc29100961a4c34886951312171489a880d049203c4297868708ea183c3db87b90f361aec08f804700ce02343f9807700f222844ae81c70796169a046c1d307b20232148c0470d221a4c14887f303a61a1c34a89890b8a44d4406824901e214bc23a860f0f6e1ee43cd88a685230ba429182e70136005c04b4245815e073e2328974820f041c3cc40f78d2a1a442fc40f38b6e17e2078c2e90d261a4434a8989008e145417182d5226a2034079801b0032005c08c884301e225042988a57015a08b447940f181e6006400e86930d221a544c480470a46148428a834300861424442845f0a6603c2079c6910d2644d440686951312011c17485230a420b9c07989410d720d1c44280230ede02643f940f38d221a4c89a880d01ee) (ReplayFast.packedGroup 6 0x2b6404685230b2a14541e3839d0d262b4c5628117096a11c41748adb0b821942238c897061229241f5c32100322692174c7370f821e0412381791105091e34b86930b12219208bcad915921a4c34885210a2a11745668817061a1cdc3e087090eb60fd41f88489022e079c12b83cb0cae2b6a08bc4090d2a1a4c0f585e115ae1814060c5cd12e5013604685230d221a5c2b385950a2a165c0de83c7034e0e7407d804d14720302026c5670a461a4434b85950a2a165c0de83c7011a03ec0d3804d01832c8c5928af7043204f437886e90e421f043c487090f9a415a026c2dd0a36013429186910d2e159c2ca85150b2e06f41e3808d01f6030425a836102f221d4075404d8a461a4434b85670b2a14542cb81bd078e023407d80c1096a14b42dd875105aa0b8c11781a7073a1a4c2c4804d160a2d445a18b4f043218143db88eb05d101362b386970d2616243488597034e1d440268117048e2d0208bc2d505c608bc34a8693022e01142f288e70c4a23ba174c69505ce0b8c428883f1109045e1f582190bd6202c58040fb8d261a4413d884f0cad03063a886910d2e159c2ca839d0b2e069c06082e901f6013441a86cb022e10fc23846cb8d221a5c2b3859702f21d4416a82e3045e165428a81bd034e0e741e687b7039e0c6417e895085d32d44403883081f7159c34b86930b12148428a845d0d2216542cb875105aa0b8c11781a7073a013441a888d0a9e14a43c087c10e6e1ba418481390632051c430870a809b1a4434b85670b2e069c2ca839d0ea2126c186804d1062229a060c64f0d96126a046c6910d2e159c2ca85150b2e069c1ce87510d2a1a4c28d82dd05aa03ec0468913013e1b645628a63159a2b5c06085bd05022b6c25f82e881831a5434882e305aa17ec2fc80c104591b6634a86930a361454027912d097e28e45928af714d62c8458d82e984da125c48790851221023607d86910d2e159c2cb81bd0b2a069c1ce87510d2a0ba45008ac914c6150c18c83090e721eac35a80750202292400c808c85d303ec34886970ace165c0d38595073a28e402782e881f7148c34886970ace165428a8597037a0f1c3a886950d2603ec48986d9158a2b3436d85bd0bf617e43288653041a10d4244825720e11b6e4898ac5159a298c56986950d26148c290851b0a2a0b7416a828115b612fc136849706c21fc448789110a62421447a8ad706860be42db85d88db31d4407d89130d2a1a4428d8515009e44b425f86d9164a18a43cd887b0f391b6602786910d2e159c2cb875101f6244c2ca81a7073a1a5431a85b70db610d42ff820d027a1edc37487c10dca1d4c5a18afd0db229c23a9c319225a06040c2831d0ea62a5457a8b13206620560fb81328ea7146c29090768db71a4434b85670b2a0e742cb81a701f614543a88913009e1a54290849b061a083439b873d0bfe1f043b8845f0eb61bbc09c86db16662d0c43f8a708db7013c0a880191376267c43f89c48c6b1a5434885fb0bf2183e1068435093503ee34886970ace165428a8597073a1d4434a86930a420b8c16a822f01f62b2456c8ad30a5a183c2e085b908ba2b3440b8ad7140a1814244896d11c225cc32b81790b1222442ba83ea8c1f298c56286950d261a4416e82d505022b6c1368635159a16ec56b8605123a230448d85eb0c4a241c1fe890e81f71a4434b85670b2e069c02780fb05d32c8c5928af70db629aa07dc7510d221a5c2b38595073a165c0d381bd0ea6013c30780fb022f229c18483210032270a07dd0c30ea21a4434b85670b2e069c027860f0a46165428a81bd078e0b54171822f05d2045c290851b05ce0b744188435102a03ec456815f11412056896804f0d2a1a4c42080450bca230441988ef102a189c06a8a7a908344b434a8691043217ac2f48a671046247406a8840915b146c28a838121120d841fd84be914f1a4434b85670b2e069c39e87710dde1c2c09c48a186862182307cb430c1e2bf2418c6910d2e159c2cb81a70b2a0e743a8849b061a0864026873d0ee21bbc09c814d15211d4e896804f0c9e22843a98b23164a2bdc535826d10611d4e16a82e3045e193c022912d009e1a5434987531062179422388ef0c4e297a450c8a114022b245248a63061a040486348a18936281c5358a4f0202227e860813c8d6f1dc435b45a985ce0b8c2d4801902b9227639882f6910b04e437786f10ee21c8439e8789110a225c59287c3163d225e223830c910b29643e18a5e910718a4294486190c2134a43fc49707e91d9e3b38ada90630b54171822f0d2a148428a864f08ca011445e85e511811f9e418806b0fcd21f65728aeb063a2b82434c6950d2221a44ad804490d317942f588d68f3314cc43442478e16091c5a3460f8f32183a3f4c83300d61fa241cc6050be11fb641c806b0fd9152e34b854b10fa14dc299892490fb1a5c34a89570a6a249a430c86108e921ee21a820d0bfd21de25a836290eb017407e48738d261a44259865090e31c2482b486d861a17c439d87ad8f2e1eb2432c7c315a91f163cb87c490c71f0c59e48618bd61832427c4b9009d212610c860c8dbb1b744aa48438bfe083406d454b8d2e1a542a54805900a2bc22d3c6970d2a169a3b7c6950ede215a403cb25100e2d4240bc81715b120fe00c8164906b2c745a0843f1665208680990a4902f)) (q (ReplayFast.packedGroup 6 0x12340da821b042238b416581fd0e5a3454397877d1b1e103c38f850c836b17cc2f886770c0a196c2dc8eea81a314a43c387710ec21d343c087c10f5229f45408713042a086c1088e2d0cca061c0c682cb0e461cb43ec872f0fae1c0c3be81b50e320fc41fa84c7091a19f42f680d10e3f0e841b383528ccb086c7168211042a14a43c187ab0f2a1bec3c387710ec21e043e087a914fa2a040ba825704b209a473e81fd1a2a06ac16587230e5a1f6439787d70efa1f5438c83f107ea131c246867d0bda1814068866506ce160238cc43f004e3b820fec1fd0fd60442389c1a70a521e0c3d587950f0e1dc43b087810f821ea4821825702d61b8c374c43f08863b840138e2c83fb10fc0118ee0802b00540fe8f090867003c6ea41fd88661cf40d781a704323cd479c8d1f20d214a412b816b0f021e1c3c187c10ee21eac3d487610f2a07f4371c5f307ea19dc24486da83fb10fc0118f26802b00540fe8f0f001e376a0fec1fd0c133c2c29dc00f1bad07f60fe853b0316404229dca8b151e14a43c387830ee21eac3a687610df605cc0bb8187031a449c10e821305961c8c39687d90e5e1c643be8271092a0fd41f98355087a10e426683670a1907f60d681af0c12062c29487810f0e1e0c3bf87c10ee21eac3df86e90f1a1ea43a687610df61b8c0ba87c7042604dc0998013001e00146ec82890e820fd4246849504e21c7c38c872f0fb21f8438981fd0c0a14ec2f6868f0cf91d0621e843f087217a429f853b07aa0c9c3a087d90eae1c641d68271092a0d5a3e3c1af20d604ec69e814b0f87005c609479b859609c485c87228ea70c641844609835e06b40d48f0d1a3214a43c387710ec21d4c1fa8609043e1e72304c5290f061eac37d87810f821ea42b18a8f151617cc2f886090c0a1e6c2dc8f108f3b007c718479b8cee1224246865b0cfa095c3eb81750fb206343c4c72305951d4e21f84430d973c1c0138e30802b0054365873d84321ad239bc2190e1705342e346cb84323d2c7a186cb224d1bc60f481770dcb435c38646cb8ac606bc69282190a5241a43c0878704ae09a43e087711d1a1ea43b086cb0912044471e84430be617c433b86050cb616e47a846cb87ea110c00f8e3c802b086435a86cb0a521e043e086e9002a04f429487810f821ba40d78d210276054400b8bd6802b14a43c087c10dd2086483480150dbb05ac09e4015a0d2095c10c85290f0a1e5c38681e50d6a14a43c187ab0df605cc0d387950f021f043d486e90ac6005424486db0cee17cc2f7843f0886181409d85330afa197432c85b91e5e009c71f46db8ac6195c32e857d0db3167c2cb46a39c6a3a14088c11101d900560d785290f0e1dc43b0874d0f021f0437483f507e60d541ab843d087e0f241b8836b075a1d5c3ec86a30276054405480148d97086435a852920d21e043c2825904c21f043cb86e90e1a079409e81a902762aa4555824105961c9c3dc86f502ae000c6ce46b58a521e043c287c10f2e1ba4386813b0d6304bc0f2442186aa0fd41f9836f06d610e42104635887e18d2356c36b20911aa60ac87ee8c7f2cbc21f8b268c6b124c4ed4629888240822f5c8690d2a1a4436e45a98c7e1f1c3a644718ac2066c0c043eba04e0d5a105c14d1575045e29a8856819f013c046c27b010f1a4c34880ce80af0c84063404d8ea2013448980570b52091a02bc5670a461a4434b85950a2a165c0de83c7011a0134077875100ae2b4c0438ada81df1a4c34884b90b7a1942043c6910d2e159c2ca85970ea20e740268ac51592021c12380ef0f821cdc1f58308810f095c0bc808681f7407438440878d2e1a5434986910b122b542a790430a5208343c085ff0f821ab202bc08d0ea2013412385230d221a5c2b385950a2a165c0de83c7034e03ec02b8b1d164a2bdc043811702721ba43e080ee822f054400c89b281df1c243ad878108e1021e2b385230d221a5c2ca85150b2e06f41e3808d01f62c9402681a70d26095c0bc80db041a1aa45908589163e153c29487850f2e1c348258a9c80af159c29186910d2e165428a8597037a0f1c04680fb009a069c1ce87510c6a16dc08b87c10d621c243ad82470416284c59d8b05169e17ac0c0805709120fcc20c8a4080af06141b080eb06ca03bc02e89f100ae021c00c89c48bd7095c0f382e983f22902105c6910d2e159c2ca839d0b2e069c02681bd022e1f043c0875b0e120ba410584718a52013434886970ace165c0de85950d2a14542a786310c5212240e79119166a07a443d83f484171a5c34985150416161c29481cf0c510ba63a8804d0d221a5c2b38595073a165c0d38247022e1f043c086950d26095c0bc85890416218c17481390dde1dc439e830d086a210a174c019029a05444d142478d2a1a44290851505c60b54116845f0bfd082e3e18afe822f1a5434887370dd20c3443d813c809b023429186910d2e159c2ca85150b2e06f41e3839d0ea21a540268a011592045c17484b50a8614b418c83090e721eac35a82470b82082c56d4247834e05e407680ff00e9082e34b86950a86091c18c820a85d31d440268ac90d221a5c2b3808d0b2a0e743498acd102e0c3439b87c10e121d6c1fa83f109121024174827b0cad0ba656286950d262b6c1e581e703d617842e1852c822f1a4434b85670b2e06f43a8804d1592) (q (ReplayFast.packedGroup 6 0x34743f586a2855b217429486b3201a40d403a813d06ae0ab410c821f091a09c408586df0e391b6e0d7813c8a830874109842083c3210c6a1801f1cb504de2b1818b0a5240d480a90190e5215fc1b2907f0faa062c42e894b0a5241fc80a8729203205d412b8173034e1b8c2b190350afe168c829901d06320cbc19e8137073a0c1c36d4137834e0fb42f1859d0b3219dc0f085410be604dc464886e8dc7087c37143ad9a862c1c72d8713206e0eb41ab8489092a044475d46db86720d0412b818b0ac60d2c1ce83570912125436d8683078e14b42dc881502222efc757814b0f0120567388ba71cae052c40a477f8fa61dfc420c2ff0812205a3b9c7d306150d362b1818b069a21742949015203a41fc80c8729119623041868f6c869b230c0c585630a52405483f90190e5222e41ce877306ca0d3442082fa91970e743b988c9869a0fd2461c85d203a0c64185859e91830dac28548bf8a5241fc009800f07e2102445f82ff1b5522fe19b832f114122f617f82fd08ee137429348b9a06a41fc1a983650fab1f5417d48b78b3e3b82456c00517d1229e4508bcb000e3b7a450c013000a2f9a448c1f703c903461f6856f0696188400a80d0910b007c68e4883863221f620482fe90f73a0c43ac0111ae921a62f88537027521960078d8490c706bc0b9484f863a0c2a421c3f5069a0c32420c40907dd20fe190830a864f05d42c08257064d20d61b2883388120c02418c6050ba5205e3ab852890170e9c8148352900b0bf418083190fdf10243f0c30b0fb3223c1f847d784361dd23eac40907e11f3e1ce850a8f9b07e40f247c7834e40423e0c35306ae0dbc1b3848d08411efe2e987230e0d0e3e1c783008f730e9c44b478785fe1dfe18c830a8df7158c37d885d0a5240744a5907f0efe008401480250f4a1ee484c87868f733c1c0f68d188f0f1e1c1f847ab863e0c2a3d4cb9f000e38ca3d2c43f088638d23d1c39d0be61e7e33b859c8f2f3c143cac0111b251e3620a84191b291e2e79084171b411e1e3c38605083217c410d8d5c8f0f38fc6d0821b01491e1678b87838022365a3bfd0150e524064294907f10ba252c80e818b02ea05cc12b81a7000a1dfc0148021004a006c3c18563061a0e741d3859d0cee42642f6860516f51e0e5d386e3043630323c0d0990f011b6633b86d88f0309a440a8ec48eff110c21f80050052009400d8ba68df71bec42e901d00523cac21f8021061a0e9c69146fb8316405480c8173034e05d42d190530e5214a483f885d129600a437d801b000a304a37dc2570df61df610681e3028a051c09946fb8df610fc371477b86ae43241084777a1921c3237dc00f1be915fe0b983530afe069c37d4775883207e4471477382e615fc0fec1a703f91dc6134840e8edb18143b5c85d129617c23b2c41507e10a76382829c8ec3181420c85d282ab000c5f440d182aa0fb431080d08eaf41fc1f8474da0f608423a1c35306321d061b282fc8ccb04447264607a1920d52052c0a9014a079436080b8842b19dc2f6415582aa08522cfc00f1b5908560078da8842312541fa415582aa06d20f6c3a7061906d60078db482ab062c80881b5042208540c581a710ba14a480a85a30e4e252c81a907f20321ca482981752162095c0f182590266070c007800502aa167c1fa8489091a181c0f685ec8c0f19dc36d41eda16214cc30381ed0afd167e21f8439087a17a46d684350b3e0e7433241b5831606d480842af855e43c201dc11b00751c863468ab2848f244c123468b809a21f2125c04d100903c626680f0823b092c83640f5823a03d233ec6890cf9182e346860a8197047c06546678d16199a2d2c68f0b491b7e3bd86de8e231c8438846c78e421b1a36ac7710da91b163b886c48e0b1e7c382472f8f721daa396c7cf0ed91c6e3e7871a8e571e5c3d246d38f2e1b4a394c7ab0f291c9e3e0878c8e471efc3d1471f8f7e1e2a294c7870a5114363bb850c8e331dd428647138ee61432165c72b05950a7639482ca8217046c085410d82360432067c56b019d03be2b480ee839f13d40e7420582520812127c24f0539026e094809a813304a404c40978252025a08cc1230231045609181148e1b15641aa46758d2619d230fc6950c3d187634a861c8c371a5430d46198d2a1862089c12302251a1634886848ce71a4c33946718d2619c2337c6930cdd074e09481d28e070a8487d46f5809a2b922cfc5630b3d19960f683528b3f166418b859f063214e20aacacf15a2055432cc2cb0e4e1ee437a440f83d21b940ba43278cba19620f6c36f0cc906d60d3818b0a52410c3c087870f061e1412b825904c21f043b887ab0f2e1ea43b087950e1a07940f681f703ea1b8c0da843f08863dfc0138e4c836b14a43c187ab0f2a1e1c3b887610e9a1e043e087a904ae069c0c585630dc610f421f8439088606d4193848909161b6c33b85ef0d1a103c0d586650afe0d4c37dc59f073a1662332c36714421086165850d21fe1cb2207cd0b004e34b2193c5290f0e1dc43b0874d0f021f043c681a706aa0d5c210836706d60e743b287cf000a04bc3a183270a7a07f62cf8598836b007c0118e4681a32a047738ee514fa3b7477485630a521e043c387830f821dc43d587a90e9a1d8437d80d102ee05cc12b825904c209a40c38e7d0dd20fc41fa84c70912) (ReplayFast.packedGroup 6 0xffc21a8786846708dc1678232860b1d0c18442ad84d2415a00ac8cb060a230415683a7073e1ba42e090150ebe0dac1aa848909d214a48538729203200542b18327030e063421d86dd0f2910ee10c821f0426087421d848906d6031421a830b063a1e744fe89f9084242cc265857a855b1ba446590150ebe0c141b58355091223041ce82ad002a1e8c42e894b201a158c06284350f3d1ba618288cb10ba403429490a7055a00540378f290dd2234418f8bd688770c6c21d830a91a7001c5eb43058ef60c123d1c2191e0d0c1600a806f060a3c6a374c01700321ba2182c01511960ab40378f2911a6217480a875f0632158c80682fd1e160d9410c8353027a0c140d387a291a714a4853806f11a30c2c1848447074e38e400f8d20919700542b1806f211e3b92456c43506151ba669086e91c710ab600a88ad0ef60ab23cfc13d0be6069c3cf403b89d600ea464c1510275230e2128300917f2f740018da0855b01bc01180271a4238e40d782ac915b0054450c01d110b2f2c0018d8e871f10941c74015802600543bdc5c1216d1c76002857f801e2e1200ac18b00de221480a901902e60054002857f0e3a005c610401580de14a4853856f0696188400a8f7d0ef6005c00c8d310f72392a442c023003a062c80a901902e61dec0d7800516ed094e129861a9087056c30d457f8ac6062c4218005202a40643af87290afe0d9442a873d1821210e0c5901520321d7c394857f06ca21543bd4833801e2dba40ac00f1ba51f5e25084ab0a4d1f060078db08f570cbc17e47a98f26168a3bdc00517d91c767b881af1a8903462138300818b1704203406f81a21c743bd806f004200a400d80c50f36202c0038b708f37001c5e947778eee0fd2062c77b0e3a0314068806f004200a468d880b1e2d1b261d386c88ef70344062836b0ef63c5c294907f214e1c7442146fb83d6079219cc007179d0b2e0038b9e84c30d5c124d0c907e50316037801b004a008438e80d10df603140c78029031a061c1f682cb0672202c68c8d0904360924130904286731e6c3d48f06859706142f183650aee0c0417e847f06320ce423187730bc6327c7838e3500c6086c0e9809911be0b4416f823084b3000c5ee40c5818a0d9416540c58e3a0c0417e840906321dcc037801b004a00843bd871d01a22a5c54d8bd30f36347471a83f11e0e1d6c3ae8763043643ac80c875f0e22103c0f280bb017205cc130825903de01b406281ab0f811ea671a87d71b2d1e6e79787818ac642623bdc02900dd1c7603780d1005200943d24657801e00145c640d180de034432b818b202a406400d802100521ca4294903510ba40742b1857f06d6001437181ed16e91b8e00985408dbf10641f846a3892a1dea32bc43f002600a42a0c00f1bc1034606885408cab086c448454183160b2e2b182ca88730d0417f40d180de062c1b280d10052110c21f8563213240542d190552032414c820817302ea069c0128e570efa10e2245c005181910f620483f28873395c4488e70875b087c05d434d801e36aa0f0c6a102e506b632b852b0ca904de1ed82fc81a320cc40b406f8c4204dc06881e110ba14a41a6900d030e06341d6806f043e04f40d781ad049101be42e901d00de10e421e8e351a1238cc1858017063e2e7a21ec01f0032347468d87ab16e110e601180271a1101be80a9019035e01bc85243ada06a10fc21c8443087a0eb43d28f1715362a5c00f836b118234741aa83a1035e122c2a0813c875b009c1b3c01d0f510d360f0856310ba14a480a894b206a41fc80c872902ea05cc858857f04ae069c0d7836f06d60d9c68d83ad003e1b8c71941e18ac6062c42e8529202a40744a5903520fe4064394817502e642c42bf8257034e06bc1b7836b06ce0eb4371834d03c10eb621f8439088610f41d6834d8046009c68640d1826e03441a68edf0bdb00446c742cb8a52405481a901905950d361a6843f0bda004c7b645ed803a2282165c7290afd04de06885630c420b2c09b85ed0d4606340c3885d0dbe403438e8f070f02087c3cd813c8e3b008c0138d191c621ba60d786cb843e04f2351c563026e17b42b186a30a524054197903520321ca417e83650afd17b621f84430bda1b2c36fc2190db917b621f8529202a40d480c872902e615fc0d7836505fa0cbc44287a4826f158c84c818b026e14a480a85a3087e110c81a90190e52414c0b9857f035e0d9442a82fd065e205400f873d1a750b2e068856321320b2c76e8eeb0dd217b4716821b0eea363a359c75b21d602ea2f6c6e9004e007c7708d1510160d9440242cb8ac60b2c1a6c8bf06990b2e0c5843f0a52405481a90190e5215fc1b2885505fa0cbc45642ad843e449a037c52920fe084442e894b201a1acc156813d0752086410e821304e21c7438d86df0fb6042c33e806f0bda048434687248493217429490eb129641fc05c80bb0be617c4108811f049213c408686890dbe0b2a3cdc21f034e1e8c42e478190ba14a480a901d201a252c83f9019061a08441ce83a70f02069c09e8177043208741098a8f15161e6a36ec85d2086403436e47818b3a19dc2f982190f011e8e80e894b0f460c3245cc39d0f3d1f563ab87ae8d47158c42e8529202a252c81a907f20321ca4108817502e615fc12b81a7035e0d9437188050d451e063ce8d188d47))))) (q (q (q (ReplayFast.packedGroup 6 0x148c290851b15e22bbc30288ab11fa10b4570841512520c441a148fd8aba1a5c34985890b0e0b7417388fb8722067a02ac37500aa24ec0d386970d26156c455839d00fa161c0c2836510a22bcc0f0c55903c1163e2c78abe8f23203c3c848f99276069c34b86930ab2107c28586a112c9214655f819b0b1f002c4f8433180aa0cc459d858f169e142458b80111481163e02a833106ea24ec0d386970d2621445798559202a40640b981850b1e0d9428588f5873a22ae34b86911265214602a8331157e2d44302852f0d2a0b9c17182d50ea22b6c4c8815f045e0534428433186ea14bc34a82e705c60b7442f8b3911ea2cdc30288f715d201343f98aa704062bec0fb88ab066226ec0b38153108d23de49d81a70ab2256247ac55d1276069c34b86930d2216e403e85870ca619440c2817906ca12244c08ae890bf170486c437586ea254c08347f38aba254c291851b0a2a25440288397097a0f1613d847086eb01544a98b310aba1a5c3498587072226944f3405580aa155c49d81a70d2e1a4c2ad837483c307841a9405390be014a155c93b0d2e1a4417382d50382156c1e2859480ab0154155804d0ac20c44848405380a60f2c3f948bb8ac224ec34b86930fa121e63a8815e90bf1a5c34a869310f20f2c3128917123614cc42f48798d261fc4435853310f2189c42c486b8d2a1a4c4be8627121d133e34a869112fe0f2c48e42ab8d2e1a442ad8595073a254c57385550d2e1a4c155434586121bd202ac34512a60154083cb0b00262a8202ac107068a01542978555099e2b8458a860510ba1c9c29f875120662b1a267c107068a015417382e305ba0b542678af10c0a289a267c55500aa171449d86970d2a1a4c34882e305ba40b4302893d127e14a4313873311f205e42c7820306ca22ac2e682f6820f041c49d816922450d16083893b224624ec34b86930ac2133c310895312761a5c349851b0a2a1584296858902f2188c25d83fb05fd01564a98055165a15543988aef202a1d7c4358345223121ae2b0893b0d2e1a4c267c7d1099d015602a87bb8b761dba02ac0550c42254c28d851505ba0b5425d87bb04fe188a3ddc0550c420b7416a827f099d1dbe2ad852c899f0f2c3498691099d0156310895312761a4c348851b0a2a158402a852d02f216ec25d86230796133a311c6930d2223d449b86271269133e47e862511f5041e026810712a6188449d86950d261a4416e82d50c46133c5738af10aaa181449e893f0c4e09fc3b744cf820e188c4a9893b034e1a5c34a86930d22155c398841f165e1a84302893d127e189c0b8855b099d188e4a986210a42146c28a86230e622cb428484bb08ba18fc3dd47318aae14a420f90350d4226ca31fc63f1631188e02686210a42146c28a8aef0a1212ec22e824b0f75041e02686230e62041c577476f834e1a5c34a869105ce0b8c16e82d511f223f447b885d0bce1dbc806813d117604fc56047318aae254c49d81a70b4614a420f8731206a1a844d98b0b165a25a434b86930b1e21ac1b2840905ed26ce2ab893b034e1a5c349817302ee06141e583450b1d188e02689530d2e1a443118b2f15e215544d9839d1265188e49d81a70d2a1a4c3488605127a24fc3118627083e1a840bb804d05ce0b8c16e82d515c2289e8518a2694371f6418649539436254a51fc6970d220b9c16a81c1077e1652077c2dd05aa021c077827c94430c741224a1b8abe281a439c5c110e5281e34b8691076e1652028c93b0d2e1a4c3e8805093fb105440b49f9882a0fba4fac5610a5927ae2b0819b02fd25960b9818512c927a681c86fe93a309ac82149cf89260fd24e5c4930d49270655f800f148126ce2949035083e1a8434b86930a160d5c1b283cb0f46163a4d6c5ef0f5a41524d3c3cb02e917de82781e4846317dc11849a580162a824cfca95000a26b24cbc27b0305264656d8b5104322c124c3c2ed0026132a4c2c02902b925ee84081e492eb189c842423185c60b54118497390ba1c9c29f497189261dda4b5d06106a525a60c2817292cb0d942c749638912257612b81ac92b7189481549598d2e1a4c2ae837492af2ca458c831d161525562af838706bd254e2af804d0d2e1a4c17382dd0b12161c1c3819e881f09ac20749518d2e1a4c2c34941928226f40a689a49283052c0a98ad292771a5c348855b0b2d24ce2ad8594925f157c1af492d89aa1302495c47f08ee0c5a493c32d05fd24962e084b70809246618c8546921b10fc186490b8022357a484c0fb03c9241e52b8a5505d5240e22183f091e7086409d48ef896e0312475c21b03d123a60088db091cf08640f248df87ca16d246dc18f2021234680a85290ebe429c18248cb8f5a1bb23bfc43f0efd1e8e0c281748f3f0e9c1a9479d875a395a3c3c49520610eb622183ac8efb10fc1854743a1de19f2374cf6d0dcb00446d6420587ce08120f0c1e10e9d1aee1d386ba8dbb069c0bb44cb8996001c0018d9489972f440088b82873f17042028403089a1f5a00ac77b002901be32d8651053619d200ac01500de0e7c26544e99e3600446cd44cb80de14a48538021005200946908f290f7238e2182c3a7060910ee00983ff801e37921cfc18b202a168c82a901920a641040ba8173034e0e7c0078dd703ee1df40f2439f8ac642640078e0e864f05d437281e6846f) (ReplayFast.packedGroup 6 0x21e457441178812148c28d80510d261a544a683950aaa142420f85a3202a1c8c350875f0b9e044457781db0ea2069c48f8ad68223155434b869106a61c341ce83cb021f1b742cd40f18d2a14c4029855506320144348810f01e22d1c02085bf163e17e418e8321086a2c444df82fd002e0d944058a0c81e30c64298805305260444025810f013a073434a86930d2226242aa83d500a2148c28d867920aa169439587a101e225341ca82ff0a1210242e78b4481e31d54028898f0d0e03c42e78b450a122c4419183690ef1044602886950d26148c28d839913da04444a6410785fa2c4204ec52f013a041a088c2fd06da2c42087c62100a21a54349851b0a2a2cd425d849312f9041e028813f011a2bb204ec5550a5e0274064c7a90b0102761b2836b05fa04fc570808d8aaa107c80a86a10ebe269c043c6970d2205cc04e835680ab1c8c2d14053820e0144595854f131a14c41ea862106321a5434886870a46146c28a80550aea1984331865f0ae6014c596889b07a2142482a82ff07322c9c25d90790812012c02e897f1046125c24780f507e242d4235871880ab0144595854f063214bc14985a30f260bf41b2858100a22cac17382e31542057c0c5875115cd014e0288b2b0a9e189432f8b2d0a122c9c82a9079087a0bfa028c6970d2624ec4a98053063201540648b29010e15840288b310b1205e409f84d305261b34313811680a3021c2b0852d12a60324043856100a202345978af91542015459480530d2a0b8c16e85b9165a080c30281f7027e22d442340878192254c57c89530192021c5978111166224ec0d3811d0b8222ac1ce827d051a2c640878acb061f086424d428da24624ea13ec0870192254c49d91230c7d047606489530222436459840878192254c0888b310aba021c13e830e8223254c0648ae70aae1a5c349811d0221093e1358176823b06144a980c915ce1f1c49d40c991560e7408e80c9049e2bcc2aa82952251093e064811d211623f4064c8ab019244a41c8836500aa0b9c171875102be093c1ce805306320e5c146800b13ad0a36029831911560e74127875100aa0b9c171815f22520d9449d855b072e1a5c349858902f20a4c269811d0ade053428588570aaa0a341548851009e034c13990b90e361f2c3ed86670a0e19f21cbc2e305aa2a0c2858555157e033c1178a9110922ada064c2e705c6093c064805305ba0b541cb90e5064a00744d14397a2520d942ad875111560e74285855500262b1c1cb8b16849f03244558055023a2bac3a88ad3155a0e7449d81a722520d941278747201a04e400e894085571564349869105550e5e89287f2866f053409c42ab8ca2194c244825720c90a4e18c86950d260fe429a85311101043e4a985230a2a0f1c2ad88868193013402a80531276069c34b86930ab622ac8948589073a0d940c281e10d160e44850405580a60c6408740538d2e1a4c17382dd00aa014c064804d0ab6162447d858680a7014c897424f8ac2254c594835306a215542448051168504462ad858880ab014c02a811115d6254c594811d91ea23e2088c93b034e044435488ab073a04740098a8314722a7208ec6a9161228e456341118d2a1a5c2a18337133e1a5434b8543066e004c00389a280ab254c34b86930a46146c2b085890b0e066c1cb405382220474238856112a6015404680510a5e04fc029858e827f0b9c1718878823b22ec088408d809a010428d85150976023425e411180aa254c28d8515123a156c155827d010e04445988ae7165a047449b8052823b254c49d86950d22047459385bf122604fc2fd411d810e254c598855704d624ec0d386970d2a1a4c34886af0bfe10d42c4818502e21bfc37e907f20820fc40f385cd0b96246a088c0550ab60aac13e80870a5e24ec0d3893f02220474127900700a5093e10688f715e5047613e8087123a1a5c34a86930d2217ec2ff85bf086a16242c3818506ca0474029824f05262cdc4b88aee85270a4c3988ae885271a5434984930526243c2e48910822324fc02a855b055609f4043891d0d2e1a543498691227604442fd85bf0b12061408e826b07960f3457481e30526093c02942938d2a1a4c34888af116225d4459411d9276069c1498af282230aac02a855b04fa021c044893f12760b9c16a8951027e047408881c092a30aac02a855b04fa021c49f8053138124fe02a855b055609f404389530a36145449bc4bb126b16fc296427d92a624ec0d386950d261a4416e82d504ae09fc13e85bd0ca217e42fd8489096e10d41069071164e2ba447bc5590de10aae16e82d5055609fc187c95305ce0b8c16e82d515f223dc56142ab80aa156c0438b05126a254c49d86950d22146c28a88ab126e0aac020813f09762bec2ff8af909260c3c3114937915601542ad8087160a24d429789531276148c28a82e705c60f1c0df815e926b021c4a9893b0d2a1a44291851b0a2a014c25d80410b7e17e422d88ab078e06fc123491d8ab6027a1bac51b0a2a0fdc25d4331967623b4582407d8d2a1a4c2db85d908122ba44768ade80ab24ec34a86930d220dd419880550aba23dc48e85b900fa194c32885d90bb6095c0bc8489081207ac8418ade923b2474171804d0a5e0b9c455875102be0b8c16a822f0622009c494c64f0c1924761ba833100aa23dc1f6852f0d2a)) (q (ReplayFast.packedGroup 6 0x145429585b70b7216ec22e901520321d7c2ca8597073a069c285835702ee15dc2bc83cb100e25ba03fc0470aa21a5c348807f0a56405480c817301eb069c2cb407f808e01fc284852d0aa2405480c8173034e154434b86910ac602342cd809d0f9d01fe34a86930bb21024023855100961a5c348901510ba023480c875f203a05cc0ba8087034e095c244859b035a0e74592850b060e027407a8806808f01345738051165601fc1ce8117165e1a5434982e705ba42442b18b31008e2cb432f860503422a840c58898808f012c58c8117165e0144595804d15ce154c42e901d0e4e01fc1ce81790d2e1a442cd80472122158c59881a70a521ccc80a90190d2a1a4c28d85150bb210240e880330ae615d417b83d102e22c2c17c82570796142425d862283a3069c5978b1903a2013457380511656154c58c86950d26148c28d830b02ee05cc31f86270aee14241ca894c808f011c29c81d18bca0c2a0bcc6970d2205ea08bc07f073a2c6402586970d22045c0bc817b8a5616520bcc6950d2222b42fc4117809a2b9c0288b2b0aa61f4a03fc04b009a2b9c0288b2b0aa6091458c404b8d2e1a44291851502f2012c2b185970b2a01fc1e340f9822e1bd2025c17900960c645988b2503b60c844e2805116961544592850b074e03e20bcc17b009607440208b5106320b8c16a8029004e08d435f817883b701445a5836505fa02720e8c04b02f62cec0288b4b166215440e8802700521d9a0e8cb0520aa41e420f871103ca07440138a5e83a307ac34a869303a22d3c2f085db081216dc1f8844316a107461748b0482f71a5c34885630b2e448c85b85bd06320b8c16a8751045e05e4013864e82f314bc17382e302be18320b3c52f00a6152a09fc1a7022f15643498691083e14a4350903502ee258c1ab410f8d261a4420f90550d4241e40bb896307e9042e02882e705c60b7416a8b4b1576062c5794107a272041c544818f13a9041e0c5819113b103e600b8a1281eb1424198405385ce0b8c02940df883e14a43509035010d0276598836b162d014e00e81d080970c6402886970d2a1a4c291851b0a2a18840298047013a153c07c86270c4a1984331865f01be012c07a8395128e12ec083902f07ae2cb2083c6970a46146c02883950a2a251c25d80470d2a1a441fd83750bf2250c2f2902f165d03d617f810701ea415483c840905da1424085843507de40bc593410b808e1a5c34a869112ce179407983f308d9041e310851b0a2a12ec28480f5a05e2cb2025c04700a21a5c34a85230a3614544bb89151292130407080e307320e54069881f107a012c17f82b309e203d41ba86d7226a25b44a78809015e042a06fc09d01f2197c02980470c4a189c31083190d2e1a541b2857901be25dc48a889505fa146c28a84bb05ba0b54083852d02f609fa083c6970d2a0fec2dd810f12c1037e07c809d0af2014c02386250c421a5c28d851505ba0b5406f80d309821fc4449828302f2076a06fc31900a60d9407c809d05fa153c02380df09de041c023895b1615041e04e852f0632014c1b280f905fa011c06f8679118a197c34a86930a42146c1b58957165a01042db842e81bf027418c836501f20bf408b813f08e60f3c33086870e32037c85a8106827f262c1b5898c822f0ca453641078c420c64029809d008e03e431286610cc6041c32f852f022e0c941b58957003a26e208bc51b0a2a12ec02386970d2a1a4c3488b0b16260dc42dd85d901ea0dd42fc881b0bca2312083c3650d2e207417e80f506e60dc458540df813a03e433084730d0e0f3c389894f0ef20d9432f8053008e189431083190d2e148428d8515020e045c25d87f105fa037c462883b0cf6179408589670156118208bc0f9013a0d9402980470c4a0c6434b85210a2a0b8c16a811701be038441d82b302160bf405588c50bce17944728967046a00a4232411786ca027407c865f00a6011c31286270c420c6434b86950d261fc417e88c50bca24141fe83750bb22404087c2ef1625041e3de87df008e178c30582c50cfd03e6029831907f2041c00e852f01f1041e18c83f90a5e0b9c17181670a46145400b80f181160f1c355409d80a60c6402886970d262cac2aa809d07f2051c08389790796245c31082dd05aa03c413f41078d261a5434b8053013a260c023862100a2146c28a84bb020e2d1c30285e5168a25bc2dd83750bb1041e28d851509760c6402886950d2201042df8b1f0bf20c741ba82ff162102760288b2b0aaa014c02386270c4a027457681070a6e03c2083c04d00a22cac2aa86210d2e1a5428d851512ee107c25d871100822d1c57f88eb004e296204ec6270aaa1a5c348895b083e0e74350810e80a7014c18c8535013a045c028813f15da080c1b28107163e0bf45888325003a26fa083c31900a20c7408342038aaa07362949035083e1a84088413f8a6215d432f8573027e189c312811d0c420b7416a827f0c42014434a85230a36145447f886b072a142425d413f8c420144291851b0a2a0b7416a83d1072a0474284827f0976133a08ec08d15dd045e08b85730aaa159c3e79090822f1554078c05103b61d440d3891f15a9027602985550a6214d431083190a5e014434a86930a46146c28a82e705c60a4c04e80f10aee25341ca82ff022e12ec4be8493083e4054350875f0222) (ReplayFast.packedGroup 6 0x1a5417382e30042008c00b804702ba151455640698d2e1a5429082e705c60b7416a80690042008c00f8017008e433c0ae85451282241c4de87f9018628ea034c1690d2e1a54291851505ce0b540a18029004e448c00e809d023202642a28941104a1f8c4228069000a264a0a1c04f0ab205a434b86950d22148c28a82e705c60b7416a8047078e022c84881a70382050488e81430a5605cc2a289070bf61be45058b1d168240743dc404f809e06fc0238b2902b226e40028aa0837f00a4027408f8b7a42da027c08f0046013a047c1bf034e2b2c34b8695009a2c640238b290a8a150c0a3831902721bbc853830b011e447452841bf80a22cac34b86950d2206fc0268b19008e2b9c59485530a860c642cd839d048906fe02786970d22072a0d1c56b132d05c634a869105c60b5411685fe811f10d42208447164e023c597404f959601445958a09009e2b9c2a9817116622be4135882082e3158c02782e705aa070434b86910b2d013e56586950d261a4417182d515f205c459890db009e033c2b585b90b8209ec4cb8b2f045e2cb459381ad034e0864244813d008a1bbc376907f20820fd41f981e50bca418a0b8c171004e01320b8caf91596294410b80511656153c09fc6970d22159c3a285968257197c3d9863c823b09ac378411784d6406a088c6cf0b2d042e2a99014820f0534079c551123d037e0a6891e817b12541f9409d85ce0b8c00e89848127014405e8b3c811b2d1c0c58ab6810f12d41b0407f87020d7a02fc1a100bd01f62a8850a808f012c29786970d220134023807f0aa2027403e808701be166c2ca81a70ac603cc1b28093011a2bcc50983a706121ce480c810b02e502362a8808d01eb0e9c122408d940602340c589fe81e71a4434b85950ac6166c0d38551009a03d407c8a0301e6284a07cc3a712d503d634886970b2a158c2cd81a70aa2013429781bf01ea03cc56d82e705c60b7416a820b123d03d617382e305ba0b545609009123d037e043807d013a011c03f8551009614bc2918515073a0f1c049836512d5024e02680510a46148417382dd05fa0d1c04981a100c5021e04e807d00fe011c29785230a42145437a80df06ca0bf41a380f5073a0f1c0438093164a018c0c2808c81eb1bd434b86910b2a158c592808d03162a7206fc6f5008e01fc2a886970d22037c2ca8563039a2c9206fc04700fe15443e740878d2e1a442b18597034e03e203ec07d00fe011c026804b00a21a5c34885230a360e6406f839d020e1bd44f0808706e2063c2b180f503c1041e2a8896b0d2e1a441b889d9020e27c42b1813f0b2d041e1b889d900a2041a06fc04d00a21a5c348859b0b2a069c2b180df06e20a444ec8107820e023206fc551009a037c4ec89f101e740548179019079605da06fc55101be197c46d8af281bf0b9c16e805103461a4c083888a810f013417382dd00a2068c34986f513c22c940c783710cbe222a03ec04700fe154403e80df0a5e148c29080f3068e011c03e809d00fe15441b2837113de01345778b210d261a4480a885d20321d7c80e8305141e024c0318185023a05d40438963169d03ce03e809d008e01fc2a8874101bf013457786970d22405428590190ebe0e7408885950ac62d3a04ec04700fe012c291851b00a20e54290852f06860134079836b022e2b842a886930d22405406f9019091205d412b83cb035a027208bc6970d260742079c05105ce0b740b8812a80ff014403e8b45008e0134576855900962bfc20f807f0e2228f421a804d00a22bb434a86930d2207e40f281e7041a095c13582690bfe2d2c539888d096e06b203fc04d00a22bb42ac8773163d01f6023804d00a201f458f8aed00fe142408b81db00a21a54348843501e622320edc0510a122cd434a8693100a0d9417c87770bb2124c2dc8b4a822f014403e807f0a12011c0268aed0ab20bfc204805115fe014459a88ed0a5222343ab407f80a201f45888011147901f6023804d009614bc02885230a42146c17382dd00fe045c03e839515c20d0c1b5812b8342222203ec6f5009a1a54349850915d204ac03e85d904961fba08bc07f0a5e1a5434985230a42145408b83430a1204ac2ec82f900fa117412581db0aea15dc4a2407d809a01f20edc6970d2a1a4c34885f9049625bc2bc894282570134290851b0a2a0b7416a85b70b7211741258af3097609fc222411780fe011c2a8804d0096045c284812b028e076c29e872710b9076e026857503b6007c88e808a83b7013457486f50d26148428a8a4b08be1104498412b8d2a1a4c09585750f3224f2095ca890d2e0b8c16e886702560804454411780a2148c28d839515c20dac0b8407f809614bc02886970d26148c290851b00fe045c2848395068605c40e8c5770af224e20b8c6970d2624842ba8922822f1a54349804b008e01fc08b85d90812154434881710bf210d43e981d111da0c2c58d41d186162bda0b8c04700fe045c34a869302e217620bcc43f102d05c608b84090aa2013434b86910a36145416e82d502e20e742cd9091034e158c25d827f202a14a480c875f20fe05dc0bc83cb022215dc3f841799676201c1f841718d2e1a440b8856301ea0aaa0b8c5150a4211742a8804d0d2e1a4c16e82d504fe4054285875f0aee15e41ab896f122e0f2c40341178aa21a5c34986910a42))) (q (q (ReplayFast.packedGroup 6 0x8c62b68180845f11044ed422b89c619c2105d0a70f1d08260dc8182840f13fc089420381760c34363873e840311dc0f0c4fb0111076e2ab89d0822b1a042fc40e3857213e4071811483a30a8488b41cd88f618720e5c45b0b7e100a0e3c2a504721c920e0c55302e506fe1bf892e8343054429f8791027505ee259836082ef06e44f5417187220bf20b3c5ab0b31059626b84dd0809057e032806103ba02620a1c55b072604462d5858a806700cc45e410f80660e7a084c0330fad03be01981c6818f00cc08440c180660d62044c0330a4d014601982ea809b0a1416682868087082416b8206808306540bf40338066424c1ce8515008215a44398521009a03bc503845d0112050c2dc80510d261a440218b1f15fe22345a2830d13b61cec244895d0181010e02680430aa601340448041006615a4077901520321a5c3488597034e424c1ce8a0700861a4c0bb8257035a12240638af7140a2c0a063c04100661a4c34885690d2e165c0d3804d011203bc80a9019008605dc12b81ad0972281c134810f14ea10fc535408980660134020856910e6010c02886970d261a4459a8afb0aa6405480c8597034e05dc12b8269035a12e453740438086031c37a4043808200cc2b4808909120b7416a86930d2206b41b1839d04ae050c2dc8aef05c60b9c561887315d2010c57885210a2a0c0c21f845d01821cec18640c18d2a1a4c820907903ce0fc42e580c0811300cc020856910e62ba402180c704961bd435c909280870104019856901dd00ce02089c1028614ac0268a0721220e7408883cb02ca1bd40198af10b7e2ba44ed804d02ca050c0198af10b7e2ba42958041140e1bd434b86910b2e28fc21a84410086292a019c041028614ac848804d02ca281c37a89c102220f2c1ce85e300662ba412589da8067050c2958041140e059437a9091009a057c4e081110c620f2c1ce86950d2616ec57780890cbe217425a8033203a25f42f2830c82cb04444e0826b02be18c40a1852b0d2e1a442cb81a7202a40640b9818b1521057e4e08111009a01448908aec8223050c29586970d22165c0d3804121220e74503804d1382014434a81110a860c640af8aed163e155c380817682bf27042a786970d2a04442a18319028614ac3488597034e217480a901d203205dc02081430a5642441ce8a070689044602081430a5642441ce8a07009a27040af854f02222a2437a885d203a0c2418c868b05fa0e0400589d88223057c4e0854f028614ac34b86910221057e0a1852b0d2e1a442cb81a7009a2704028866915d9057602a85d082b3122485e4143808205062b2852c827f41fc3d340f184d64112067c39d061103361c08854818f01042b28a0700810136020856d140e013204ec18f02e5024e20c907c8117170486d406b8b7a436a034d0ed0cf9014e25b80e6802b154400a404b8ad609ec0c0404782a204e2022d015215640640ba85790c79010e34a86910455010634b869505ce0b8c16e82d500860104022804d008e2b04575802101150116020804305ce0b8c16e82d50052009c560804502e20c5404e4045808200a40118a010a460b9c00e80990a2a0b5401381190d2e1a54171823515b2011418a83130a86014c569804b02ce134c30685e70fd90116020802905c60b54013823500860b741738ac10d2e1a54022854501260c4404e404580520b8c011801d0d2e1a441738165019a285a020c6970d2a1a4402085450a8601140118311142d011634b86950082150c18c8545028e04d4021804d0dea011400f8a4b009e091c578404f888e087c06340458d2a1a5c02085450a461454078404180860104026804715d5010609a8043009e148c290851505ce0b8c16a8027003a008c867811901320594020831906220c4c0b8823500d201144fb89931422054410f8827109a02bc3fd404585c60b5409a8171046a01142d3806b02a2270c10f899c80d720a4437806b0fc9011617182d5026a08d429090cf00a201140678a59133a29742a881510bd225ca067c21f016602c44e181510fe9011634b8695008a2354425853311ad011602286950fd21794578809d8ace4242034c2e305aa04d40b882350a2a046434a82e705ba282c4838b410bd6087c02287e70bca1fa2020c01d004e04d4021804f00a202740208171086a04fc5758b3d137a2ccc06785511686124c1fa875d0ebe0d54003836500d104fe09a8027013a05c418a82e705c600740b280230d2e1a4416a813f0c1a08c4296859b0ace070209fc6970d2a1a44106817b0bf5027617382e3026a00740b280270086013c16a82351252014417382e305ba0b545758b3d120e2d042a8821f027d024e569886115b1023610b81e4808705a416e82e700a20684021406985fa2c3a021c0430052011c0ac80690d2e1a54049808b8a8a0504045404382b201a40b486970d2a1a4417382e305aa070404e8435008615140498047004e05c411a808d10c20c442cd408d80a20232021c6970d2a0b9c171815d0086057a04ec15900d21a5c34a809d008e050c46680928087010c2a1409d82d20b9c16a81c10d2e1a44013801d013a050c2cd831521e611d20acc0690042008c00b804702871a5c34a82e705c6024c0ae854480d305a434b869500d205640a189ff0052448c00e809d1506268c2a281af155a054442241598d2e) (ReplayFast.packedGroup 6 0x80242bc00d10ad1fae08087ea90c300246cd4857802231e220dc39d0835196e340865a90a300246c9484b86fa01ba424c00b108f003c63848458016209241ec81d193920ee0078c6e9057003c63d481d80162072412c00f18e5208e20a8310903f1b344478310903b00246ca47d9888210543ec86cc9037206c00680091bdd206e66c80111901202e64c80091b2104ae2a7812a8ba71c8c2e94809801a004463541df83be16d2403c26b208d2006046905d0f651ffe741800f1af91fe606e86d50e1d1a2e0fc868a8fef111c10d82028fe7085c36d47f1835e447a3f7c7d71e091fb66f5800f1e411fae22380ba8bdb004c2f647e9802600446d047e78a9e411a3f2c00700222e423f1c4b906c51f7e2a985571ea91f6e00987d7801e37423e7c54f11e11e4637881010f211f2e301853e8c4b10fc10c862502751f262a9818b04d240f23e3cfb51d7e09a47e847bd8a9e14a23a9c85d20fa407420487528c4b189437747b9873a189a3d9c14d0f1d1ea62a986908f4f085c3cc47a18de202ec036813c87fb09b41fe479981761b0c875873b0eb6188a3c9d01d0de11e4686280708f1f085c09d423d816e02ec11e80ca8f171cfc3b186228ea71d4c17d477983ea17da3bbc26d0a9e41423b9c7110f911d9e19f82fa8eaf30740088b8c8eab365c0018bd28ea3003c6f84725800a1c923a2c0131bc51d060078b8e8e63003c0028b8e8e5f000c6ae4725801e2e42390c4410e411bd600280130de91c8624a89da8e2f11042a886a28e03001437ac00f17151bc6220830c882f105420b8df88c4f110431346dd8882425c18846d787020e7431383608d9f00446ae46cd88820c2a357c0130d5d14ae2958d1a8d7f003c67f46b98aea346c357c00f19f11aae27a892c8733197c1cc46a986c60d7c27984d7097d194632f854f0a29193e32785510ca11a5e32f863c8d2b10fc349c8e70b0341bc1f8437b86f616020e8c1d100c50a6e322829b0ce11a4613490508d1709a40f341e186c60fe40f044f9914620ac05787fe822713e408946878d0e20b405688008d0f02cc05887f68cd319a468281f51a8119fe0dc82848cf719dc2fd4679830a095c118466983ee07ec67b4667892a09a48414355892a0d52331c5710171174e30185d28cc3135426e83608ca3156469b464f9aa6154c69a4641843e04ec46588388c7f07dc4734631875e0dec1af46278912276a312d0a720fe188e186861d873a1fac1b14535863a14d2306d0cb07e10bae1f7819705d604522d3c5a703c917fe87580b8811b07dc04645eb8b9207a22f3c44108b9179669585e18926155483e45db9aa2153c6a645d1a08e33c22e7d0430b9304f412b81a70305169e10685fc848f083433b860082b30e740ac4197832e091a2d2c39d034e16722c7c26d092e41c22c0c385011115e60fb857784da125c8414575802614aa23ec47d062d15ce0078cfa8327064c0db817e855f1a24157454b8aa223020e3c289038d08e61958238898b047c390442f87b613121cbc37f072d058e2af842e82c3058c16f816086eb158c1ba4545867a0f320b3c55b02cd092e2b5824a8383063c0e0417b8ad205ea1f7c5bd217504562de811486a715641a942a18ada0d820eec2a103b90b0e16183ee85d30aec17445378ada060a29ac4150a671df421f87d88a63122421a84068a57004467840a186fe0282293c5ab0a89091e2b58246898b0f7417e44c3898a143c2614523888e0c2a290c4d90ce1146e14d86430ce114562d187230ba9142621f8804835b164c0d645078aba16ac29685050c82161a282c55b0b56165a278c5bf08b2101a277c3bf073d134e2af838706c1042e80c810a899f29840078a18891f08642fb4479892640ba194c54f06510c3e21f830e88eb0edc1cf42218f121c5c11044498a1a1cbc22444738ace027a236c43f0dbd017e17282db024a04a402f41d583aa0692233c78d0f15119626d81d088c7047c08d8441016d117618e8772888b159c2cc442b8ada0d7a0eec05d0521026e0ee809a885310a42158088885f0dfc1b042018ace08020cfc2a303aa067a1fec87f092e1b421fcc36107b60d8a1f7c5050d090f5e43b84b507ab14ac20343d187020d72037c56900dd08060de818282cb0f6c2e081650b8203141008404879b108c17f43cb882e0fca1cfc56506c50e662aa849307e642b431e4397837e13d41b04395865e151a1c9c75305f90dd6340859486e7110c83843718882085c3ba43698882085c83843598632051c2a44245863e09121a2c65f083a07ec2ea43318c22176a194c65f01910c96233851108c50c8e24b83f2862b136c25f43138aca0efc1af431188820fc2183c3e901310bae126805085d313dc326868485cf15b416082bb03050af6241848105fd0ad62b682bd056a060a171c1ad0cb616e433a42dd8536060216ac56d058b0b141af41d98b2a16740ec85b4858b0c041b082fd08fe13d426a83dd011109fe279827e8567197c2ea426189260982155c49307e50a4e2b3817e8523139407e428d89c203f209fc13f1061082e302820b0a7d09f6249827c850f12cc062428583060a5c0bf427f88f203ba13ec35721920fd213bc56b0372265a125c199048f09dc0c0423986fa0cb4044423589fe0462104c567037208d410482b9004a0462104c567041108d628185050b39)) (q (ReplayFast.packedGroup 6 0x4c1f680ab064a034c1768f310886086c2c083f111b2095c3ad90eb0176036406a88dd10261354216851108fe12f4463823105e21c0c467441792ea004c20b45a79e76156477f4417800e00745ee4331842e3bb20f5c01301561e9479940dd81ba1e040f542f585da006c3ab41eb83d6037420b801300520bd4191c5bd21b10bd679686071e5d07ae06e85bd082e004c008800705ea184419881eb06460dac2a8878704921d2c204904120f217742d38210864716f486c8ee883d716f410b8323092a085c0f5866b003a2f6a198c331042e36b2198c5bd092a07ac3358df706470dac2a8878704921d2c20490410df617720f5c947066210240f5897a85eb001c00980dd082e0bd419186d3803a2f2a368c01d17e10c8e10b80130b7a01ac1918607017a1d8c38881e904d2436477e4323800e4364356801d18910bd60098ee1042e004c06e84171e5e02f43b1871103d209a40358ef481bb1d640148759082e004c008800705ea0374191801d17350c8e24a832285eb105c00980bd0eb61d8c875900d0e22250c7778217016a07a40f2826304b607bc003852f027604f40e18157157a196206ec0111c36125413685550da20bd41aa874b0da6410483c80dd10fe07a2368c6d10b1e085c7754759882e004c4a18f3286471554191840904da1dca20bc417120e1d64009889d800e00745ea4759882e241c0098f268c27114430981148c77004450f4579801a327a2bbc01b17a5105e20b8577002238222bbc565013e255c00e80290aee10542bc4577876e034c2b285770daa1d8c31d826912d51b561db83f30cf712241cf463b8e2207a410b800717e915e60038c4e8aef0fb485e842b0d5212241b2831707e60c6444e8758882f09b424b84170af216dc36a83238c2216dc1368497064615dc3ae876303d642ac388833103d21974106867b0c751b5620487730a9a14b22bcc57900521b5420a801d000e30ea36ac26d06461d8c38881e9042e00740038bea8af33fcc20a857703f237c220bc565013e105c014801d004615e420a86d5042e25b236ac26d092e07a438786d5000e03740808b7a8af309b4191857711761d8c38881e9042e34cc0fc8cf2882f15e41368971042e07a4387907f082e0c8a4bac0131e5d25be0038be08af300844b784150af222ec68e49719dc215e47c147f98202085c3fc48bb84da125c45d47738b6e17744a381eb0cba079c3b9863c92df001c00d8c3092db001c5f846d1892e09b419187630e2207a405986d092d7001c6044969801a32b2198c5b70661259e10c86da92cb16ac2a14963873a286a48cd01d201a0c2448c81388fc30d8c32385948bff10543f0416d9b22085c09e816d03d1032e06585fe918315a446047e38ad21f8a179c44104360bcc4a7895f0d9a1c3c39d88eb0d86036405d49618632257630185488baf175c2c4411f8926421a05ac11b023e02d24adc3190d99256621f83f092af00446fe4953802625460088da4929f429c83f86cd05e60c424a6c15907e925262b2809e91eb23d4184493d927a11c426984d90a3524f62b6819b1279251e2db86110bb11a5e2a7869691ef41043e288f703cd21fe059887e91ef23dc31e47a59e621e9410d858e86e7086c1b949438aaa250a4a2c441102e217480e82f30d99250e24a907d05ea40ba49cc561127109d62b0819904ea06024a0c57107e105fe0bf8180927f16ac2a34919828e246249ec3870b1919160cd847109a60e1c322858c927711c44f58257034e417a2e4c5c920ad24e60cd83870b1524de10d844311c524c62ae9098916709a410c88b28187030c05c492f8c861632494c561013d050e0cd814292473cd42aa8f48924313642c34249892a09241aa491b84da3f223b4c49304d6426a225c769089515e620a85788b4f10d40f585a6922f36ec2aa8dae8fbb07dc2fb4771901e1722382c55303161dc233ec5651f1d183636584430c190416221821b20aa410c3619079075a03641fa410388860eb4365821f10fe17cc0818101020a04ec33e81c30fba1c140d947d5882a1f5248ac56906c50d7628c851307c612fc1ae45818886160447549139dda16dc775490f8b6e1772483c56921bd177630885dc920b07a4480c1a704ae14da47fc6110bf123f62b58182823b06bc08e45df83f20aca128c00d196907362ef85d904a2073247bc65d11ed23ee134826d1e0523e62b4908e91ef07ac2ef48f5873a0d9421548f183f23cba476c7070e4620c2472c0111b211b864f586e108e1236e10f8ddc91af00446da48d583f217da1e1c18b02e50ed61e183b50111233625c84d28ff31fe40f448cb835e0cda462d0730db5230625c8360917b0a8c32946ad892a1ab20bfc17f0dc3095c37047d58886086c3ea883891770404368c6d107e522d613487f0916706bc06d45eb8dde1c3c2f545cf842e173a15ac2b505ce1802303c5510c0d22c62a88816915f12542a89030915b10641f948ab802220f2303c36b0c0d22a60078d5a8e9b15443a6461f849a187a451c0171a210fae1d383eb03d9226e0078de2913309e40c14895902e10646cc48938aa2107a348c5590d21223e1a783f4911b1104108488b817603640f44889842e363a443c31d0d99181e24a8607017b105405e48818022003463b48798a9e3822439c013101121be0088d9890d70024653486784ae) (q (ReplayFast.packedGroup 6 0x422077c05301dd031e02980c68183014c060408980a60222028c05300a104a6029812706be0d8c17c835d062d04960298127024a419a093c32b06ee0bf2092c35d06c5048e1bf83008137016c04d40e58ab20d5a02fc37f0abe161a029c05300361432029c57705c20b4c116851d0a1a1264092812905b600fc17280670a2e1494093801d078e017c07283910cb2048c29c8101099e039c029848909be2abc53f8a99151a15441d383eb042e02bc40144df8a3a1264286801d05ca0b6c0728391001e137c51745398a3a1264092812905b600fc17280670a2e1494286801d078e196409185b9001e288c51785391455147624c812502520b6c01f851c8b7319640918a7f15322a3429cc3a7042e20ba02fc2db093203941c8805e85cb14e400b850c85b70b6c00585da85b70b8416d82e505a616e44e9451b8a361622072c129024a0182029c123024a014c0724687892608ba13ec55504f919fe0dc82928cd70e7443b46598aee28540078a448c77105450d4637842e05fa318c1bd0345181e0a681328bbb1a6409e45db801e27322dcc009143d163e39d87ad107116060c4903c8aef0064286453993e6003c4fd451d946a003c54f450d8a1a265400789a08a1b00140018a1e89f30dfc17e44df874e1a7481585551691131619782fe897b06bc48f41a18c0a068225dc9e902e5126624c8a93001e28b2072c5170246049428e80e701ca09ec25d4499802618ea141c2bb05050d0e1808342892309bc1358e80890b1c64396849c856328940078a84821b0ac4086404f82a20c84027447d9296403480e843f043221a43be41bb8d0e13e206dc1bb01b5118e2318e931d12124c7434463a1d2126424b8f3483c319840f0445d9d1a197c7474417851209043c442d985b2445a208c5bb0809103e2418618881701841f0807902bd0f662d583d38b16161c15184df0ce10e5e2dd84270805078623b81e086bb135423b84f3011109fe13f82fe86ab124c2aa863686630844864835484ff0c0413f84048637003c6d342f580263d72179c38105f905b62b2816c856b154c462416d8022004c17982b508821e2c4a2880f0e2205b2179c217056a253c15742b58022004c1768d97003a132a157c6ef0e1e241409e426389da0aba12dc3dd06b9090e2ab840e847b1fa43f6420f801a20720ffc5670cfd07ae2af8396838b159431841b78a9e3a4a065c48508f902f619980ee816f0e9c3904077836e02f42208077063a221c008881f0fb2257c39a87390e76104420582f30922125438f90bf0d864104006888b041e032c0098007016e008468f41b7817a11040658077063a221c22e8011103e1f644af87350e721cec208840b05e61224248871f217e1b0c820800d1116001c107802103d602dc62884d3003606dc5b940b788c6110408081c5016e08f41d184c507a614e4347850c83d7221c39d86c30e7242fc39a871f00220c7485e839d003607145b740778196006c003801100ee2e4a0e2c44102021e4403a80b7038a131484683d90a71032e05e844101960c74443801112be1cec36190410026222444540cb819602f20dbc55316f1040e0088c6c817b02f406ac01d130d02f605e800705e902f605e801301aa3c9c77a8ee104d2156426840d5817a004c0068f271dc2327c10b86e10d5a3cb205ec007002615dc0098ee10026001c05e80d51a3a22d477a40d5802e2f4a05ec01300ee02f406a8f2b0026040c3ea8f308207437479740d583d602f60088007017a241c06a40db836e014206ac013000e2f4c00b80db0206035420a88bb1e6503562b68ee1042e035405a8f330b6e055e2a78f50820734b42ed80dd842e02d206dc011002624a468e8dfd1176105479740d581a63ccc136858f01b610d40d38537050a0ad414040b5883e410c4078901027901de03b844101aa0034009800702060374003801301aa01dc010801b02ae2f7c05a8bcc82af11042b68bdf16e2086c080879881bb001c009800d01aa01dc22080dd0207040c0ab8bd5179a15643518021074e2dc20abcbd516ae22343ae875f115e05dc5ed41038036035206ec0d5003600844838007002601dc22080dd02020ff45f040dd800e004c5b840b585e602d206ac52f00ee032e2f680070022004c2208217129e1bbc387813d027607a40f281c304b609040ab86f70de62ac438a81ff10461f643ad831b019501de03b8029000e004403b80bd80362e3205ac2690b0101de06e80770026004400380bd01aa040c05a86d2846316e4082c5690a5902d6082854d2132086c221858f002202d41348dce816b008c10d84430b1e001c05a80db035e00745be4103800e004c25e40d58022004c86e8da30886086c2c78da4817b3cc4221821b0b1e1e046fe40b591d61c2438790eb201a252c83f810280ef03742978417082a03540098011000e08c405e8443043616041f8826304b609a43ad876321d640344a58711017202d40f2824300ee369a05ec4150bba02f43b18711066207a41348dcc817b02f400e8c3c8bbb36e410b8dcd04d207a4387907f0da912f600e8bde846310542978da30886086c2c083f104ae098c12d875b0ec643ac806894b0e2202ec05c80b503ca0404121823100ef17cc2f886cb02761a240e1865900ed08c61008d1481ab105c20a80dd015608cc00980d51e6216041348ef481ab) (ReplayFast.packedGroup 6 0x257a088c55b0221038e1c38312813713bc18983bf040206f407182930136020a33dc39d0cf525ee30289ac87f30fe41b08383011125e60048d968ebf04043af49778012363a4a7c94f1b2d25d665580091b4525ce1de808892e3363c0048c9692db00446d1496b994a00246ce496380062f3a4afc36506a5255e0048ca8929f002464f48c9a0e623224a2c00317c1250e0018bb49283085c10d8eec9267000c5ed492987020c4a487c3bb0111242e002800f171124260078dde920b00140058b5c9203003c6d748ff801e36da346c00f19ed182e22182108b43003c70340918a7e14f4346860b0b420242478c00f1bf1123e0fb848e91db0e04460432783160c9a45ac21911691b0636088ea8177110c10d80ba91bb106484148d980063072467c00317cd231e0058c588ee308648348771083d22ee10c814d116b416c44848af801e37b2455c00517f102a605483f0911b003c6f7488b801e36fa444c49f01110e4e2de839285d71054175407b896e01ea3c8c3b70f211f8620c871488f3155423c43d98ab60f62130c55504c10b560c982d48787154c1e1447f8b6e23fa058c47f01610a6e26c829a8327159c0c94209804208222ecc5650fc10a7e30885b70bb20a7c4874037a03a00dc18540b98ada01fa01bd00d21d602e401b813a910f15647c9424f8aae093a417c82f0312062c631487f8312064469b487d801e22aa1efc3df0b391a3e0078cf489f713ec34744bb8ab212ea13fcf2f04fe3baa434c0131ec100d64348fd9006a3c1a436c3bf0fc513565ef80031b45071e15281c68933135424c486990d207d40fb8df890d323c46cb438986760e2417e484d801e36f2425ce310e27003c6b146599e26003c6ee45db9e8e003c70840c582120312225c44b0e25054e2ed81530cb120c626b84f301111e9622c8316844f1e9425680888447089c1118050905f314c0c78d2490530dfc88a84f8904f16fc20345ed921639121a6c5ed069a3b7a3fec5130aca1ff22a1c32f0a86120426242bf89261a7211ac5bf0edd01ee13d81a301da01ec15f823482a7052c0a98db289ab054c26a481f9c7e38c40fc8d5c903b106420a8d649027002c63448038d1243da3fec3bb03b11fee2dc8d628feb2f4478e81511dbd1fb63e985228bb72e4c2ed8b8285730f3c26682b88e871a243a147e99dbe3b9c18e8ee08ce7052c0a68c0080d31a241548069082d160e27185830ce51f56289851f08bd103e1bb8088879b103c1e686188f97109c20841eb83d60b4c1d881be8f4b101c202879988a61196212808880ab0154418406180c2119403147918aca0c5c058835e8f13087c2e34787801e2e1a3b9c3b106bd0c46256863c82431b3418c887d062101c6090811b00e24314186435d8aaa0d722fec7cb0bf90ece1e083b28ebf110c4a083ac8ebb15541d3835c8eb310fc436830d1436172c48447578ab21544601473984d2426a2c5c55901e90f9e27984c081e3155c07843278aae09ac19341d383a602641f3858a8e6b1cd4008800d000e2d4a39ac7351716000463947358012000c5af472d8fca1c8661080031bc91c6e1d3829506010c1628f90f484e3429c81a8304838f0a240f181c70e3609c2020c561008104de19784590b7e0c5c2628137080d1c660078dc88e2b07e447688e68b230e4442a450393d624e42c8895481f7225c07d88ea89ff16fc2028403093e113c04443d7896a0e041bb837d0846022438184ff0a060f5a381c0ed01ce0a6414846fb89a6255427a838709f210bc180847f221e022237bc60512e519be10c88c88b671a042b1837503b216cc46f42558da60dfc18940eb81ce095407545978b320b042ca41a18432068205fc0bf01d90e4e25c88c10d02212a183c3d107020e741c941cf839e0c020ebc1d7060d143634085630b2d0fa62b4850c807b0fa401e809885bb19bc15182dc85830b04342448783ea07e4747419f8b0e067c2c542ef876e159409442b7809a0a0415b89ea857311bc17790f884ab0ae408c40b189ba0f8c044409b87ce026a057c48704aa186a056c0b1015a1ff405987fa815b02b4057884c816320a43fa80b1104d1bce37b86f31f7a064465e46f79e5a327c0c78ef48de7062c0c48cde8c7b16fc22a84068b9b410483c87c503ce0fcc2e6863c8dab16ac49946d3837e058c06084f88d87108c04441ad8fc6068c25c827b03591ab631681748d5715941c0822c8d471f4c3be4699843e111c05c43dd89060f74044468f89fa165232dce771c6e07dc72c46599b1e05446ce45db829a2e122dcc217043235c22bbc4fb09fa16721d9c3b3011114e674781f91ae914960498d928a3b368432f8d9e88cf119c78d8f45083a366a28bc00f1b191436252836089bf004c7d444d589aa07d40fd8fe089ab38540fb8dd885c31564827413789ea135421182e10112030409b44cfa11201fc2048962893310a45e78bdd03f22e0a214c429182e07ec5c4442983ee07d45cb43eb8b7a158c32d43b588061aac203437b8b76109c029435d892640aa17cc54b1e850bae1d38a1a85cb0e9c13e405380a6100a13fc7490271014e029827e81b7014c06d41e180a6078205ec05301790b8602983b485b7014c1bd42d580a60baa169c053085105960298164858b014c16a423980a608e2116c053058900ce0298032821f014c087410980a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c22c8e1f1d0a085c02b445780262392229c26b0c9911462dc88db0ff511366068217174d103e0028bc8880b23ec73f43f7842e0f521f1c0131ca10f563a4813a876f086446241898316062466643b1801e35ea1d7c5bf080a0784413439f873e0ebc48d8ea6875f09ac1348ed8873f3eb47f1826f1d690e6e6e2800f1df10e362e690548717173485743838bf2187c300437987aa021a1adc56506b60ebc487437584da079a1a4c3b112e50cee31c86d90af9032e28980ca85a710ac15084f5075e0b4a19ac42b01820a8218bc4230ecd089e2b2835f06c20ebc08940c5884a1e640628227076a0c5a199c4dd0d850cb6211811285df0e0438141cd88ee1192056c18f015a328a063c0c705e503462dd81cd09c60342168c38f04b60bfa165c38b05f90aae19582fe84b70cec04442399cae34ec0808eae84630df4207420798ee003c65041fd863205c20ddc4c70909064620482aa8253205c44186a2824f325c092c00f18d904261c688c2820b107428a40ef8b8202240848457080d035e20c81f90d3d035600982ca80670edc2b2803300fe030e00e80d50e02132a058c3f50ae2030a019c3b7073e041401983b70aca03bc09281bf06be035c1be80b08067041401983ed02520edc2b286a8824700240058001170504161db85650962129c1af801d0e6a02c61db8127024a08e4044831708a20dfc05840ef80660fb409483b70aca0c5c00e825b073e0d7c26b84bf0736041406540ad8322062c6604033803a00cc05687e481af13dc3fe40b182520edc2b280b107ca0b42023c04703fa14f2065c51109e60d2418b40b182520edc2b285990b2a260c16040ad85da04a41db856501ae11d4254835f015a007428f80cb09fe0ccc2b782d0815b0edc1cf84a90aca0d7c094811301de0f943d2859680670edc056803301ae02c409380cb065a044c1cf40d7876e24ac1cf84a907ee1e42058c129076e1594058851301ae1e94323835e81af0edc2b283e306bd02c601380cb01ae02c408983331cc1035e1db80270aca21dc71181291cd2008c20090bd06b61044229844d040e013430980bd1cca0224731865f09ca138c41b881901ae2442089c4a91111032e1db8565062e11341cf883106bd02c618c80270952127c27f80891cce113419a802908062e947228e550b7606847324033876e15941af80ad076e15940658033062e009c1f18e5f073e049411c84f703b100ce06580ad076e15940138e5f024e049425281d909fa00ca056c0b1015a08c4065c37f076e255443f40bd8706048a056c2ef017a15941db8877020a02ac0118029003a0e7c1af84a9093e044c1bc84ff011211340658403046616ec0b08043037602b424c87f485df0edc2b2892b073e0d7c33084a902470de404440bd85de048a058c375076e15941af8129076e1594359831707c60e7c25480bd016213fc168c2d103b11ace09483b70aca1164229844d073e20c4323c3e50b2d184e3e3861304de09ac7564613a1c63a821bac3b706ea0e7a252c125047213f43fe4375846204a41db856509ae0dd425884a5024e049411c808903b20c5c22882d185821a142cc82d111bd129600e872088c309ac3f843758462007426b8129097e13dc3fe81250e4108c61db856506bd04a606a83b70aca0d7c00e84610c2608c400e882f076e15941af8915094a12bc01388f906ea022409489268c270edc48a84a5095e009c47c856506be0dd40448129124e03541db8231003a37a42b7c9550e6911864aa837f0e6908c61db8915094a12bc01388f90aca0d7c1ba8089003a15bc118861308c210d418b82390d661cb422180110c8d1ace00186b288c30edc2b2835f122a1294257802711f20dd4044856f0c2608c400e8461000600245b583810d67261c61346138c2616ca230c01d130e118411883b7122a1294257802711f215941af8375011204a4493801d004e191e0018ba488c31e0406a8231076e245447c84890fc6008c00e802908c20494467872d043e0fd43ad90eb018630945de8b7508321d7a230c56f076e009c47c856506be245425783750c8d08c62b783b7122a12bc2b2835f11f20074013802901aa1acc18b80bd047216cc6b28de51bda08c422184608d670edc48a84a5095e009c47c856506be0dd4044848900521f8c011843508a226240928dab1aca379467c8d7d1bda0fd4080821f0d6526262b2864783b2191c296498598ce002c6ae46419b1e002c63644619b5635945c58de71bda37ac0a8864086eb147c1f283e306ea118418b487f841e3352417c003184517d643e820f18dd17667d48d39035e3d8229ec1510a7910b64178c5510fe345a094c3b71256159447c81290cc21e042164105876e059c36a85ab130617d416085d9020917d61db86d5130615941cf835f0ede02f42fa896493070edc27b839e824b0cbc17f8565076e04924c0c1af008d07ae1bf882902c60c0488781eb0861174e2a685f90ba6168a4bfc1312089213e10c82ae83db10fc0f6458f843e111c2c7884e904b004c412497d8aaa107a25ec14d09790106020805091eb003c63a4821863e17fa399c3a70c6919362ab8820823b155c10c811c8b0b10fc3c542f7896e13c2151c1f7064d0816853873311ea0bda02dc05b04090756151858503a9111669b826b1a7d0a0e32684450505257e0b38111073a) (ReplayFast.packedGroup 6 0x42743d243959d123a042df802706f6387c747852d042e153434f438d8712014c21284230112115431e838389ee0e0a14fc08f009105f60be865d009212c4047829f05c30b3c28b42df800a2eea14fc17d0962012432e808f07da3a4c2318555053e39fc2398394853f3a040478e930aaa124414f838d1d1d0a7e74085b7038e0d9442a82aa82fb197402482df0d260b7c04784b10b7e14b4057829f07ce4154820800f1af607dc0468d5b0b7e072c22d817c85bf023c2588e931d1215542df8d751d020a7c74784870ede3a3422e84850bee1cac10b85d51c3e0b5e20481ca853f16fc2968427053e251c2c18300838f1554248870d0e9641e421e88f683531a4c74440cb88b216fc27883b5080624b400e80ca82fb102426b8406825305340c585a3202a247c2e39053203206a430381c721a1034600987fe8093012404bce7d001e35da024c639025219741708049096205f404b82d70aaa1dfc06842d79d723b1c76a8219087e11f40a683d50eb6223c42e4097896200740028bc31792025c5dd417d85ae145c16f843f02f90b7e2aa89ca82fb00140be8bbe85af007428b800517762e040fa88e70e1e41fc4e78443004e2e72167c479106a17820bec703087103261b2885480b70014064404985c204a432e804900b612c4361885d083e403438883b1043204ec0a68d850f9a3b4a068c00f1afd03260078b80815f1dbc36c405b8cba04a417080490962016c7678ec91d62025e2aa873680b704a432e82e101a20126258859500923b3c7668eb10aaa123a024c4b100920d042a140498a2e15544be87110d42203c2a188550a8a0d941d882190276051c2a48547015e186c1f2801900920b3c16f82d7002e016c140813d012e069c2c8817d0d3603243304597828e25722cac4b106f63b3c75885550d51150e20785550a862eec5e38b81043223522a1c5550ae208641d843e7801e3622064c5550a5240d4064870c85c304a42588e9305c215541f387011d090f9e00e82aa872b3a3c0498d7484a70e5483a854304a50b860948e930962155432e8e8104321acc1bd8e8881a3109c1cb87cb01a20f9a155c9431ae904a62ca861f0556165425887810252165a105d041090904a6258865d0b2a0aac2fc878121b2190c09485d3041605343c888b50e41082e0058c9282530b84325814d025222d41058319001605c46474129887e3aa42ac81288c87197486c84b10b2a0aac3c0801d0c8e1de40a685d30c8622d4482464785c2053432386030ab21d240fe86f68c8f3adc5e38ea9043215642b842e19d4a0b8432345f98556165425887810c9a43642cbc5f90b2e053445a83b08b2f3b442cb8eb28bf33b4c76b85f91d6d1de60028bc28c9b17047648ecd11763ac2155c5950556187a2e9c3910b310aae32e859509620aac2e987c70f021de421c84090fa219342a88485208218fc3bf8eae8c9b3b0c75a843f0c991f467628ed7087e22c23e3c01d0ef31de43e38005178a165c5dd47c79dae2f1c75b85510af91de686e85ef002a180a2f7c00f1b0d174e49885d30bde10e42c884090ef208643c881f711c624dc00c843f1c491e460058c948ef316443904775927e210c4b245ef800a2f1c5dd863f04321c24806894b0bdd1d9e21f853c8ba700741978643000a2eec2e988b48e93156420f87110c7e1c860058c8e8c8700145e342ab89621dec0028bc105563b2c3c08ecd090a410431f8eb085570d040b8800b1921043e155810e8b2b19742588e910e4216543218e888e5b1d6c44746439d161cb474680151cfe4374321472d9262190e74786431d011c8674884b10b2a3a2474082190e423a1421f872d1d1a154425f472d887e3a044988e8f0eea35d2390ce8104321c847468551002a17dc73f90dd0a711c8600e8bb5065e05c40008c8a8d5b174c47945959d22217c2ca465d8cba1ffa064c18b0d5a0322381c4090bc11c0621f89ca86d70dac3cf46d98aaa154476c46c38aaa145a359c69f1d1d1aa610c87791b051a7e46a8d748c0700145dc45ef827a04ec0d381470a0a149c33b86030bdd198620f87110cc11a6e76b8e29011a3ad2330ce9f04321982349c00f1b0519867548e9f0f9a35e22cac08b0b2919760098874869f0d3c34d464d83ee1a4a325cea31d8a3abc2ac848e8b2f08642cb84848a3f0d9428f46479d6618fc76946438fc235d231cce910c3f003c6c546138aa2171a2fcc2190aa21c2a2cac5951cfd174e0a3893e8abb16ac2ae86490c861f4428245998aba066c49784708b2f41044484595802a3a322bec14b0432171a2b8c14b0b8d0486853907f024115be220853d8722201228fc1850221145632e86388a27110442044ff8882085c471420b84161df2279c8830ef9139642d902289c710fc41044d78ba613dc325892c86b34074806830b06b204ea25fc41f20aa217440787ad203a04ec2f8830b028e2582258ce87001e360210ac9650daa180c10a44a7894e15540478e92894f415483c84a70dbe35d2253c34b07da10d42538d7501260fbc23144a7a0aa41041068e810f9a35d2252c43f0ed9127e0038bb489330e7402344858aa2415212dc33f04b511de0048d74889f154c16342d19d0610e41688e8b1d0610d474882ff06320c2c740873b0432014c3d685bb10723a3a168c44f08aa0b44232cd750012322a02bc151086a)) (q (ReplayFast.packedGroup 6 0xf5419c82ad116601bc4838974855b241c1564585994e00246cf42ad885e0ce40378569101614fc4ba419f83f2368a03bc42f067201bc2b48077033e161415689070b65161603780770ad216142fe40779a3601dc0038d0900322dc22fec06f0ad2067c04785b28bf32f6c2f7c0191c7916ce7918e41000e00645ef45858432161429f86c71de6345c3f5852b800e14aa2cdcf23001a32aa29fc53f109d10be217859b0b5315a41ca459b80de253c00e8122885f01bc217859580663c5a217c33900de01dc003842f17a6009c5cf4583806634722bec033193d15260478f308a2f00cc77a442f803a006471a433980de15a4069842f0a2e0ce403c8f04867301bc00b83388247048c5ab800318d5151e2a985438a5214fe83f90a7087e188a295ce2f00322f32217c51700de15a41ca852b0ad2145c1ca806f1e0a14fc0378f0b00de15a40038bcf003238c4080842f21be3c4a29fc51700de14e67838569072a3c1400e83388a2f01bc20d44fd8aa6063e0c782c689e7023c79144dd90c2328a260c00d1935106e4288c9a87ab314c1dec00919e10d8e25984ee85b715a41de835f06c612bc16d43bd877a0d2416d83e880df23e41ea806f0ad2004c00780051bca106c5c8442f8b0a1b1c1d643d580de0f542b480d3085e01e426044d7802e2e2a217c06f0ad2034c21783d50ad213063ed8013001e13042c286250432130e38886b0855b161438882ac80f30e0403f807906c110be1c0807f085e0d841f4806109860b660af82d90131130e2b4841a88ab004c445410b88aa042c73144559cc6115468644c1811e37b211bc1af0dfe0f0a037c00b0982002c03783d5109220940078237011e31fa037c00b00de130600788f918f101be1ea806f001620ec2b490df001e31c463f84ef04d21224843431382c606fc244839d140904c618983bf0b6501be1ea813108c6002c26088490986003c0028c7b00de135c47c8b6480df1ecc03786ee89af23e400c8c868987003c2b4808f18f605343128c7e8983002c2b490df0982135c007800509ba33ac2618b6a89bb0864157806fa14e01bc63c44d79996130c48244c1801615a486f8847001e31fc11bc84f214e41fc0e6406f896617040bd806f046d067e22081010f4d04c609884b082df023c6324131833e11a40d7800b10560cdc37586ed203241040d7800f18e209a40b7813103cd12c6005800f18a1118e0098844850f1d8c39f81cd89e625620cfc0130ad2073423188c721be002c62b8c6504321c140cf8c62839b11a40e68287001615a486f8005098212c4261c5c110aa01bc21c44c199d622cc66542878ad2073486f846907aa0014005828709632d744598b6a850f21541a0837f050e22cc255c3b519d90a1e6678ccd087e154c42041cd88d2004c2b4800b198a22cc86f8cd6833f15a41bf819e80df0ddc26e837f09661f2c14381cd09fa01ba253c5530efd128610f87ea87ab00cc1ea448f8016003c0028b52890f04b41634469801620ea231c00b18a911766ec8d011b8e22cc70b4455835e0f0a1eac005001e0f5421ec01717190f56009800f07aa0e0a20dc38106c20fa4257840f84b60bca1eac569072a37821dac18b089d0ec61c0833505e50e7e2b4864480f301e403042e18ad20e041704395870201fc1b080c105f90e361c68fd8833f16ac0cf8506871b3ffc7df88b31a9d0e0e00588f485c31dcc15083e905fa12bc19e8088850707140c983bf09de08040de85b50506166a11ccfdb04721e7216fcfc70afa2ffa168c00b19950aae0058cc0853f10941ad425d837a0a4a057c43f08fa086439683d4808b011400d80ae847f003c40941c78882272a0d4c26b012d05f62d5858882971b24294413b88820b9204bc41f0d4225fc0ba4091873a0c6410a40578aaa16a40724049812241f2022c09700ae197402484b1008a0a7c17081a88253124c2f08091881240ec180404da01a40743408563027604e410681a707de106c2ce4045809211cc02b84b10092178c32e817d0b6e052c3c083ed098614b42a685c5055601140a6885d20aa403439390790ede01340e38129092617844e7840908d20bfc47b8319073e09ac12e82650a7e04ec158823f012104a653b8a791db204a475541c79d3e12f4451404d829a01340b0840f0926216416f826b0c050116296854d07da12c47408e9308c639fc0e3826b0ede011474642ab9d823b547528eb3092609ac1b48e270ede007c155414b8092015c0be801d02c211cc00e85b70a5a15341f684b10f02130c0a582d110ba403401382df001e1ecc6ad42d1809a130c5da8e9308c639fc0a8849110b1052e0268e8b17863b547528eb30296124c135885885573b0476a8ed1057e344a0d4c4a71d1d02be02d82aa80af06a41ca817d0cba012425885bf076a0a7c057805707063a047428e930b461c8c74785bf05da0e3422e82d1081214e42ea42d185a2100a02bc4b10b7e02bc02b838390ca0ec425885bf015e10f40e5845b084a108c20383830981015e2df8e8b1d023a145da815100ae0c8442e85c70e4e08342fe443d829a171c10b88a8876b0dec32e43958cba01241ca869302fa197402483b507cf0dec22c85bf09e2100c211838312590ed6024865d072a16fc25890d9076a15442f743b58cba01242df8459096213c420184890956128421180890656) (ReplayFast.packedGroup 6 0x626400818885a33f547eb814d0aa20b4211cc6e3092a0014069823905b60b8c7fd8c331ffe200400c8e7285c7001414183f508860b8c61688bb18610b8e00c8e6d117639c216dc00f05b637ea170c0db1132014216dc495000a0a0c1fa83f308861024498830106ca40bc2a88c2f003239ba11cc0051faa30347ed814d003208e42728e5685a340ac2d2891e847f12542b1800500161b8c29687810b7a08fc1558b61186230cc2e9863f041630ba155c4950016215421c8365081209241f985510506338c2c88ffc85071d8c388875b201a23cc09788e6847f331c606859110aa3f5c1b2904884071a042de856307d6194c26c86748313154424a902f20aa41f481583c906de41e420683a908960fd2085c5510d6901a605d8005001e01a40858781011e06241018559097a1172101c203003a301a101c01d0ce622d460241898312156425e801d1825062600e8bf68217158c0c485e30b7a027c3b7810b0406156425e8ff90f523fda101c49505622b8c7dd8fbf1f7a20042428551209241e483e902b07920dbc108840d0752112a0c4c00f021637042ac88b3097a3fea085cfd502163eaa034c0bb0ac600140349099031214b43d5801d098a16f41b2840904a609242d587568313158c86f80050026062400e8bf91166309a0c4c0050026007460540698ac60014007800b0026378429687810b7a0e340c481f700d2102421c8bfb116630ca034c4950cce0fcc83780688313331c7d58c0d1fb6164400a8fd68177158c002801300720624101823f01761e040358005003a303c61b8c3d117630ea05dc0051fde30a47e980191cd604043d988010dde3fcc362809f01763fd211fd0c30b7a08fc00e84c5004e30f4204875f175108fe6148ff508720064204875f1cd5062601c81c11f6e158c86f818884073f9400e8c1e83830014007801d171d06267fa88b31fa505960b287ab003a0e445b1416599b616446144131800a1e1a086c00f1b81042e2ac84bc81033fc400e8c3880ef15441b5406f84321722034cfab1f7e18fc7e0405d843223cc82b88e70be60524034403991f201bc01c8081031201bc01c805d0102042c134810d00ee038c0988f431e8e154c834410d80ee020416d806f007205940868f1a831321b47444165867a0bca086c03900de020400b88d2821701bc01c8f0a8143028465140e9876e3d1a050c00d1e35017603780391df201dc0cb839f0102017414182e1002e1f9478d4081807201bc03b8569072a13a203cc017013501de01c84dd00df01dc436807706c601ba02ec4b911821f8c02e81ac80df01dc03780390ad2004c75e800b00f2324203bc8f9007201bc03b808111820e0421d40818ad2004c1ca8ebc80ef00e403b87e3118212e40b280810016317a040c039002601dc0d680a1010212e43f188c102ca15a40d7800b19aa0dfc67483c30df240344b380d1a1be33aa050c4b90fc623040b282aa810312e43f188c102ca0b4203bc06f047d00e6068886d00ee00e405080d111820e043f1839d031202047798d1b1e0a06bc18784f2810300e404080e902da1b3a074c0390f29020600c898680ef00e405080d111820e043f180770772007c78b8f0702da38d203bc0390142034446083810b2a00e40688077014223041c0808102da0d9c71a4081807214e405040778142034401c88c1070201dc0138f1680ef00e400c8007004e2f4a01cc0a101a201dc0e0886d0071017613d81a30096020402e80e8807323041c087e3073a23342b4834b0c4204d40c482e300260e141de810b0882085c11786dd085e080c27584c7035e043401c849c877b39542ec8fcd0de220341e143859ca23ea4220821707ee130c3c542e3831223041c088cd0032004c455800516ea0ed461141c1814203444608381002600cc2a0418991820e1425c88cd0fc615a40cb827b0346164c17140d1814201dc2b480d10312070403c8e82838301dc0688189002e127a0c4c0a10ad20e5403b887b01a302842b480d100f20622060c0c105e5062605085a901a301dc06840a1814221b40c4807708c90286050818900ee15a42fe84750382314c64581af0fc623041ce837f19360c3c2578caa838306241de85fd08ee23041bf87e3073a11d40508189035e00040e0830f09fa23041bf8569095e3d4a0e0cf0f179e070400c86f90f2638c223bc18900ee11da23ac18908ea06b4405447580ee062405085691cfe3a0429f89071d210ab622082170f160abc363880f214e1e820eac217093502860c482ad014212e40c48475129d02862fe81d5031201dc6878e85191600045da80a109fa3a322fec189067107560c481d5035a145a0eac07703123a146458001003a2ed20c4c18910da0752255c00f1ac1026e00f809a889f11041fb440f84321d620c4c40f001607543f188c1035a0e74231837f107606242b490df089e318c2538c64889f06bc18784aa8313315c0c4844f199912be04f8392885f085c220849a881f00cc2318077047e002c460837f035a337c3798cbd089e316a0d6c8c1034606b402541d580ee08fa0d6c1d5035901de03783ed00ee103c00b84ca881f0fb403b840f01a615a403c440f87da01dc037801702450ce6404883c855b008c4a740778ad210bc03b82ad070201fc1b0839d09122814037856907020d8425783e9120e103c26a42ad80de))) (q (q (ReplayFast.packedGroup 6 0x1f42b5807b21be384203ec3a700f90326007800b01a20b441d3807d00f6032203ec005001e2e1c00788550b220d9403e8dc881a30424637856b00f603240684109997e01ec67240ab800a188405581af022a15342ac855321be052408490030b2230f2084c2830212259a0a4c00b13ca278c0ea40ab800a003c101814901560e9c0d882390ad60f1486f81d3189508e600281cd811e301a0d8c855087200642c8836508121b7403e8d6c81570c0c09a81b1015600ac2b1836a82930a0c21f81490399080e002800b04060e9c11c82490ad6068c86f81a716d600642178c88849300140058cc316b6437c42a854d052908e621f890d0293429c0a442038016188465f89e513c615ac0d190df034e07560628ce680970204002800f002602bc01c8069008a012c10181af1bc637945c583a711de006421a81d51ac9080e00780131b7e01ec6f2404b801e004c01c804b037704542ac8de2818b0a0c10c843f061e25641fa85dd07460eac23781ba809702bc040800f0016004c01c8069008a03146398de31bda36fc1d3827b0346012c1e281a70405031600780130072378c0628dbe81ff378c6df8551078a37a2062c1a3074e069c1874081800a003c00580af007208e407f824901020edc16f80c517190b7e007801d07790926002800f007201a4022824905be03160628b9085bf2fec03d8c2a8493003c00e877b1be508e6002800b007203fc11c8081022905960478c32810315642a98165010108e607f8005001e08e41248b8700d62e62139cbfb00d630ca124c01d1b8201ac6fd4239815e0014007828304722e3426280270812240c5bf4239887210244818019049107c62ac8115835e045207fc00f002608e46f040ed887e086425f40c9874e178c18180ed034e068c1ed8fc50aa2142c06482de81db0e9c10c813d113e1bbc07f90351b8a09ec076848906a20d940028855172106c60478e79000a006461e414984321884377870f0f5e23cc09e88e720ae17cc0a481a7036207c434481a304e60ac485c8416886f33ec00e8b6e85a3370c03d8dfe846f2e3c00e8df080f709ec25b807b11dd02be0078cf7007201a402287db000a003c00582d102d237546388b890ab200746e9823707be02ba11bc5590b2209c411b8dda85a31f6c002800f001637546de8c71171215ac0d183c5003200740d38ddb1ba6154413890df0dde114409e42038b7a1a0416885630b7a1a0445e820286a7156405f4173874e16ac0d7855912321be43a381730a3e0d4a1f9c43f05d502fe3e981ec80f702fc03d43db8a0a059c283868307b60f1a1f2c08f17310f7e13886ee87930e442cc876e878704bc2fb43bd811e37ea084ca31039903be2e083890212014c21180ee877333bc67b87b31a010e966828d01100233ba087c005183d03162e08137065e043c213842304a603141f287aa873f158c34083df0a190e5e407871100dd0e166e38dbf1ac2053440083f71b9610d41cb430b803a3782124c01d1acd01a63bd8068815f36f44658dd880d3003c03480af19fd065e10b8612815f01a40578196842310fc1418210832f001441940af861601a4007800b002600e40cb86af070a15ac67e8495049202bc00c816f071b1544024416f9a0615bc67740af938e31844e4814d015e0ae445a816e815f02bc0b74249892a002c42a843906ca102486f824907e615441418c650b22355a1c2c6af001e002c1c2836f19e90e1662e8d3504d2025c327853d011e10fc6aa42ab803a215421c82ab06ca10242de852d0a9a09221b7c55904d2025a185c0690d190ae6817902b10ba41f41e483a5203a133415c830b086e43e20cbc069001e007467d4069800a003c034819717210b6e10c86e10b8e154461f41d38aa223420cbc1d300d2003c01c81971bfe0e9c00c8d6b02021fdc0478e1085a3184423f860f0bf5074e00780691bad04b637786ff221204b486a4197801e00746f94115890e247a034c005001600e40348115032e0e9c24a8a0503120b442b5808f05b62dac0c9869d1896066c1c881d300c50b6e00780191ae107666b881d913090b460348197092a0b441d38a05001e023c6e642d1874e06bc1684197807200140078b8f0072065c00782db06cd0dae29684390f0216f420490051cf207dc27f43678ad6437c70342db80d200e408a82db087e0a0c1f884090872006410c800f1c0235a43d9885b0fd5065e01c800f05b6065c45985631c0e16f404f90d91c0a1ea470142db801e00e46ea4197801e065a126c00f1b85065e01c8dc2822b003c005801305b602ec1d3849513b6281421a83671b7e15ac6f6811507de0934639819705aa036c44c4367835e1ce216dc0131f960e9c24a8a051f9e3f2c191869d1f990b4625d80e5025a1d1c806910883130e9c11740bb801e1d12034c0bb092a01a40c482390f0208fc168801d05b601ac19ec00505c7003c5cc42db800a0a0c1fa8443004e2ebc45d8baa85a31e0424a8563000a14b43d5801d098a16f41b2840904a609241f985ab0aa20a0c625423f800a003c00e8b88847300140078013003a2e2a0c4c069017612542b18005007208fc11c85e30b7a1a0404f89f505a20b6c0ec8c2d186226c44d78189185d07662de89f50ac6027c34081970326080c00c827905aa1f542da81d909f60f1a16dc00b13ba337466f89df19c2) (ReplayFast.packedGroup 6 0x7662b382031e4a07647914203842e003c4228ded072e1b844498de8836307bc00980111b2600440098203037606c41db8d908407004400985671b46085c00988730dc206cc3b841f3915e3c8a0f8c567227907be014834c83c7159c0ecc39712f9070e2d5825281bf070c15382890482037a0eac5590aaa3ed20e6c21f0aaa1c2a0ddc5590aaa3c0a0d9c5510aaa3d5204ec1af013906c67208f5b08c23c020cbc5510aaa3f8a0a7c3971a31041e12984c5020e16bc0a7410784a616bc083416f9eae197c7a940cb87ce032a0b5cedf06f63baa0b2c0151a4905762f4815c82a70cd417e40ad82d202b20a7c4230f31053625a82ee8293157c1fc412d896a0de2085c37d0601042610d88d51b1d041e83387ab07820ccc26240ff83ea36aa076c2a31b6903a61ec840081470224251840109c203aa027c04f00962a8c31080a31df23c2c0478f4704321e047a280a50aa23d0c00e86e1015f2f5c0008ca2814b08642fb90430eda25ec2e381f303de0aa4276814f0e85028e02585591e16028c690808f01d1028e011804f809613a40258f0b1e52023c7a380a31df2013c69080a50157074c7a140a580963c2c7a382190dc21372051c04b0ab2028c69083df12cd028e025804f802e2f5c027801f1c71020601c804b1e1101ee1cb8ef480e3110c0264069800600745eb404d814a238c1f880a30cc5012e0268005001e02bc0a4804a809b001400780710096013400b801f16fe005c002800f0026200426b837b172d0136002800f009a012c00b8b90809b012c01c804d01fe0bb40348017015603b4083814d001e002c002801f0102085c22087b300f6171a040c99913362d540de8201034627ac12b804501022eb2083c0ab009601a400b804d015e002c0028b67003e2eac10b86e102163112076c0ab009601a400b804d00160014011801f16c2113437086b50aa230ba034c04d0096003c00280ab01da01a402e40ed8156001402680af009604b42ac801f002e03b45d54081892a154482882b880f70fdc1a786ee80d30534034404d809600e4083804d002e001448281090046122c22081bd034627ac022874d1829013608380af009600e4002808100f615640a987c3029a1e2400b804d1831054e0028017004630320a4c017172504b600b8c008213001404041078096041c00b80051745041e00f804a81e709ec02240ed842e1ad206fc29d036503160078e04815f02bc0628631009503163bd804b002e1c94038804b002e00e406280df000a1d042ac80ed001e0f9206fc04b000a005c007802317190316062804a815f012c01c80af01be022c07940ff8096005c37a40f38ad60014005801721be2d9461a8c11188608643708c3f0aa20f0c16d40df815e00e4022804b0ef6001400b8bff186a30443488781188103260058cc8815f00e4022804b00e200140558495015e0324108836f002e007c0e6856b21be2ec4068c86706d103260118495000a0aac00f8ba7019209cc141860a819309a41b98164815f00e402280ab092a0014007801300e2012c057821106de03245fc8c2701a23094100832304ae308c2a8905081a326a44d585c51262308c2a882b88193005c02540c5800a003c02e40af800a003c009804b0616008c60e40ab800a003c01c804b002e2e3a038c04b001e00140384081802e303a03dc01717ed01c600b8b8880bb005c5c3404b807202bc0078005009601743578cfd16de10dc00c8cef00e20ee41d2880f06f61afc449816e80e30d042c8877b1a0633fc2a8851280d3156404b891f0b46171c0f1816b20a6181a02ec4b1009702bc01c8069008a012c038805d00f6001400781f1171e00646ff8e011ad2249421388011c0901ee038803900d20114057804b00ba020400782d1000a003c0558019172201ec5c340ab874e00e4055800f0026031403d8384818b003c705839b1ad60f143d98e0d0dde154413840ab801e002c055800f0016032463b40ab98f201ec637408180ba01c402580af007201a40228081000a003c11b8559076e02ac5c88b8d05ee2e62055c019003a37cc6fa8d67124a109c4008df880bb01c400280af007201a4310805d035e02ac08a85590aa6034406f89b7136a03140478c3c81bf003c00c8e030ade35a2068c621011e0522055c05d000a003c01c81f1046d017605783ed0096003c01c8069008a188404080ab01a20e9c02e80df03460f140d3842f01fe0014007813502a603cc5ca40ff860600e400c81d881bf02bc040803900d2011402580d1000a003c5c383a70032037a026c04d10b9037e6e38d61029a113a068c00f1b86068c0d3800f0c4228dc51980c506cd02ae002800f0016188463b83a700ba02ac0d181a7085e03440478b6a81a3002c00c808f191102ae0478cc2810302bc0258005001e00e40348045010208dc05581a3078a069c002800f026a0344013801d16fe054c0cb8b9481a3003c6fa81071bed02ae002800f170e00746e04081800a003c0058c75003a2d4a03ec43505a901c60078013007206ec025800f002600e4034804508c636fc0d181a7001e004c6f380ff01bd01761d3843f03da2814038873b0e7e123482087ad101e0172025c005001e002c057803900d20114040804b015601f40648c77022a154c3bd8c350b224002064c1af0ab209c4096407d801e002c06882d10192)) (q (ReplayFast.packedGroup 6 0x1e0408081ff186a30e404785530efe30f20ffc563000a002c460839307020e945b4854716d5038613b873106060384091410182022ff20e8c3d9060106b685387ad012106761d3814b0a6240aa048c43f121a02443be410191820e040d6800b16b5016e107805b020206740988005001e0dbc5c7419d8262001400787c90dea057e3698b94828b0b640e8815e826704442c3819d0a4104060128029001e00140ea81230dea2dfc5c08567041206e433f81ff0326060c0c2825702020dec5cb842920961c2438390eb20a6075c099833d028e0512080c1d5001e00145bf810100520c0c392844107fa2e6c3c08043085220b40478324828b088c0a241e18aca0e520c8d07f032223da096c5bb03c21042063c381096a04b41c780c707a103862b68381017203841b08087039e084419640e18ada0e0405c801b062a0d8420580e1037214da18ac56d070202e400d8361081613d418a449f86fe23020b2c08f02c9115e0fc87608053127c014845689470074098449f8052006c32b449d803607ba24dc017041d12660028b9a821b028c08640fb81f6390a247c00f1c05123600e8122891720547834487917208ba233c4410a52205c853846684e709cc3b143a5800a0e9223fc7511e4d11de21f81790bee172c3b544758ab24332237c26b0315119e204895b05fd0b26220804c8317062c16444658016003c640428985123c52231c10d1de911760078dfc816311040584247a0aa410413681e9048e1ed222cc44120aa18a483c861c88af006c3aa416582ca34a2228c4670bc1113e0088ede889b054c1c0894e87cf0f9c5ea42ab85563c9a225c0610541110e3e68d98853715b425a83ae8453158414d4225848a2f620cac6e110ad01461068225045205fc0ca8050865315b42a141d784361faa031c39102e2066c4f581d700c5098613084090e3504ae0958679065110ee2b6853e880f364446a8efe83c3078420344379e421e340bc442f8ab2234220bc9571b41100e22d882687f323bc6d243f79e7e047479e438b89260e2a1f8c5cd0e950f9e0008ca082f70dfc0bd43e584d23a4a1edc4190bbd0f5e4a28da484ab006409140479e123b7402380391e2a153c78782550f2d0a6e14d8470864300045e743078a060762020c0db0081030600c8be0808f3c1c784856507ae3c3476e80471e0a179c2d18529083e38c438f90a7101e030400c8bce808f3c3476e80471b25030619083da808f107c40785a30e3e15940608d19077e005c5e78321008d030629490a700ce002464d807f01820c1a14dc38709a6066c14d858c87c314a483f84410c5219ec1fa43d79e161e5c6c980090006326c5e7822787020c5c113427b896a21dc043839d07ae09ec18643df8012314a1edc49906110f1600c8e30878725bc79243c19b4a0ef60048cac87730d9419443b3979a000c6c84085810a018a1d5c43520cd0b8e1d5804b05c615541d9800f1c390ece2a885550ab2001410c804b003a302462686e100162db2171c3b3000a0b8a1d9c73d07550b8e00e82e28757001400e80290afd0e161c28bd6874b002c5b2406980d2366a1c2c0031b35015620c805486f3002c0078c7680e30864038405583f201521b5c9011dc50d9e6cc834f8012328219ac7bf03cd013e027804b1e810cae722804b1c650c2e79e8f371e1219bc5ea42ef86320bba17ec54b1dd10bde2ab888685df107c407821f2046165c3b542df801e357a16ec26b04d238aa160c16705821b5207bc67701ed0b6e0dd8ef685a3258c6c942cb8006369a051c02301450ae60068c8c854f16fc86140a380660a9c05182ab803a0aa68698bd4854f00cc05181c0822f155c08b41a98aae06a2151c9691e490a7644e8f18852b003c704428980163342141c00f1a0d09ee21a840084e71c44345425380262232124c88119a6002c78c42419a5e012c68f423f9c6e012c724423990de3c62044c2cb011108de22b813684230f84030420f841e2e240028d92841f003c4b1416182c231b2091c48f0245080e101800f03f23baa101cd8f03ee36da051c77b014507ce0f9801312d904de4458ef281973b7c0058cb08147007405140a5911a3c92051c34b014a07bc09b80cb08b216fc01384f10806128c256842301460cac1d987a483df1bd426541e3930e2f9c0008cb0814b009c05241d990fa21cc1078c72814b007405281d583aa20cc5b841d5800a000c67841cd930e302c0018dd082d7000c6dc416180022e12081c00d02050296052884b02c205ac00e81b18e5e2e7a0b5c00502d6155400e8bb282d7003c39e8d7082c305840148e2c82c3007400280291741042601488a0820f254479240a583620dec0838109014a058478a8f131e1a155410f85c702a200745e7416186f6041c002801d1832306c0e68c12814b04d4119837b020e085c0b5816115723d6c7ac8f4f014a06cc0dd86e1003a05be656800117c105861bd8107042e04d42aa846103aa00740b081d90ace1b840f1816f05ba3d345ef815110a5076677d88c91799075640581e3195600740008bde82d70dec0838005003a05ac6238801189d05ae10b85550d690426084823f00523b72084c1b106f60bb401481d502d63bbc776855502110756002800f1b7236ec2aa821b0fba1b420d8c1ef03621fbc0ec81d51e4a118477941d583aa222c23083b71fd9) (q (ReplayFast.packedGroup 6 0x3a32074c057007603a47808f5b0aaa07fa07bc19f06e903a601d82370ede16ec074814303b103a608b80e9043200ec02b80f7046d03a63b785bb0076015c11b8025014603a40a184c081f3059c28283bb05ce1a1207bc0f7060e0864370824881ef0e9c2aa8f4f063a1edc0d389eb12d103a678a8555008d033e2d583870266134a02bc1170076046c2b382630b76015c7828f231e4a3c8410c80cf1e3e197c42e9015201a1ca4855813d034e0a4c0c1818504ae0cea067c0571e46045c782803b0446046a02bc263004a00ec08b811b019e03a402b8f3d1e2616cc4a080b480af16ec0749055208203dc07c8219016a16ec02b40f98422111c17787ec81ef03a442e900d0146011c10c80b506163cec79b858f041103a62949035074e01dc0a582451ea6111c2fc40cf84c616ec012803b022e046c07480cf1e7a24f42cd40cf8b76028c07b81430982086442e85c7203a40340a3813d127e069c18c80cf02cd03de023821910ba403409e81a7016a3cec07b8f3681d3098c2dd803b022e046c1d38a2101d23d340a1814d0a1503a61d38a2104c616ec01d81170236028c07482250696159c2d580f906ca04442c38199035903e63cf80f90e8e0c6480686ac828716ac2b384710336050c28d427d912e09de1cb873e844b0e9c51082250d76006471d40e9874e3c340a5902b0a1610d4244836501d1098e01d81172186046a130c5031079088e10c86e10671082600c8e3683ff3cf4281859a82373bc47808219023616ec20340f7944225ec1ce80f682373bcc08d81411ded046e1d3854b0ede3bf208bc025069903663358e7c807707fc01280d9011e00ea06cc025007616fc06c811b035e082408b81411e7d08260a08f088237036401d85bf02823b8a06cc0d9074e08240d7811b022e3c942a58f5482370e9c08d40d9846a00ee051803b1dc23cc406c8f33043f00e47938559076e3c1a06cc0a31dc201d608e8f06807700ec06c821f007211d411180751e11088e01c84750b82067210fceed1dd2005447c8ee281b300ec06c81751e263c3c15a821f042338c400c81cc82eb05a409d80b282373c142a58f0e81b305a401d813b1dde3b74776826b083e1c444758e2d0032229a01dc85f007501d61db8f3c8077156c01d8075227a03642ab8eef1eb63c547ac821912ce1bb482087cd1b4903662d5855b202a217480c80d9035e02cc85289191e2a3c24335849081b3405485590190b56156c7778edd04d6045c0ba81a7030a14142c486770a2901d601d855b02d2028c02380750aae05dc7778f251eb63d3c0d7821911660c74749866b0f6d01d601d80a3008e01d4059c1af076e045c7ad40758a52429c0518edf0fd23b8c184839d12aa040a01dc559007605cc7778edd04d614a480d9015206a069c80c87a312bd00ee2ac83a701460fb40a5850b202a107c294902b09ce132485f9019101e429c56e87e9079e11ac0d7891f058e429409e80750476072414582a502360364059842100762ad408e8a8e84130bf476f41ff81461e120f4ce39014638d20ebc0bf0d463c6418e8f36838f15540e341cf9b2e3cbc0dcc493012506b6338850f0a320f1c16040918e7e1ec404841ab8a5206b482a415f9b92153c6e74025804a006c1074025804a006c0ea4025804a12720a6c36d195505165108f4c81fb3bcc2ac80bf1e4503ee4688f3e80b70e9c130405788863cea014c47500ae3bda012c01b00520c0c01280fb0246016c1c881710f76156c180842307b20f4c2d6834680b7016c07d80fd023200a446882a8823306cc79f854f1e7103f60128029060615940918381038a01fc1b0832d039d03ae1bf876f10520c0421283fb06b5021e2b284b510ee021c1dd814d06fa03ac08c82cd01f904ee3ef8f030a9e3bf207dc77b0049015e23a85511df9009602d8385004a016c0a2815f024603ec0bb80290276000c0dc83a703fe390c5218e2f04fa124c135876901ca015c0d5874b0e9e410435081e903ce05d414782628373016c6cc40fb8052016c03181b90ace00940c1813b04ae000c07d8d99074e06cc0eb809f03fe390c1c58e3e83ff0e9c220827d07ad075e7ad86871c8103ee2b381b90306095c0128d99074e1ccc07d415f83c2048a0a2c05b070a00940148123028a016c0af8391011e0c0428484091e7a39041d386dc82bf00a402d8781024605140af808f03ae00a402d808f03fe000c514877f09a907fe5ed8bdf002a2f320ebcef71e763cf471b8475043611da0afc0290246051402d806304ee06e40478025008a23f412b81d7074e1254502815f0e2e39020ebcf3d1c6e1b040eb417783760b6c2ab8f3e82772f845ea813b173d05161c081c511820fa40a2415f80b6023c7a9405b8036016a080c38909f220a41bf834302260a7a070ce07123a381202dc1d5041e1bd402d80e1000a003c01481010ef62e6c2aa88d08203048c063873081c31bd40af80e1000a003c02d8029020205dc0b883190b162e1a080c3a7000a002c1d2810104ee023c5ad835316d5057e0708029004a057c002800f0e4a2e6c09d8b7e82bf016c13b808f000a003c5ca8b87002a0cf2080c35d16d9038607086d30e61038602d802901c204043988005001e002c014856503fe057c04f820907021c94284833c84132db42378b5a83ff10a45ca8b87064e2e6a080c0e1000a) (ReplayFast.packedGroup 6 0x78420f8c9b0d423b74778809d1e1d033e0458f151e1e0afc784408b8606022a03bc03b1e1501d601d8075019e13a403b8143039a0f841e2407789d2030408c8529206a3c3c03b8f08819f01d42b3803b1e16088c0f08143193611647188019064102867ac875d1e7501d601d8025014201d411484c11e0901d6784803b00ea3c2a060cf250eba3c6205ec3a7205502861818f0b011701d402381ad1e1101d63ae8f1480db00ec012808b00ea01b405080bd018204ec21f80cf13fa0362067c13b086d02f609d90150e5214a485383030696011c29785651dca3c6c5518f451e923d1c7a18ef90cbe0ad41638117042608740c3818d073a0e8c859835f06ca15ea050c06d004a0c0c03a834b008e1594045803b019e166c0508091101e06ac05e812b026604e676d85571ddd04ce21f85ff063224fc0a391090be904ae77f85571eb102f679285571de501b6012830300ea0d2c023808b007602f409580c11e0a01b406c8eef1dd204cc3de40c18aca3d6c7a9854f08b216ca036c43f1e0a036427181330dde14a431d839d217a12244fc875b21d60304365806d075904ce21f90a720fe24340ac89f881b3159406c854282573c6c7a28f491e8e3d0c2a787bd214e045c1ce90bd085612241b2812a822f091444b8bd701f3006471c40bd845203e40d38117073a02f40a3859b060600ec01280a1087e2434048873b101e41e409c827f0eca3b7a05ec3bb0b561594293893f09060f7405e89210291045e85e82c109ee1b5203ac08b0076045c08c8529206a01d47918f3d00ee3d4a03ac1190a5240d4099907f00ea10fc05f87651e3104ce78d8f3500ee3d0a08bc03b1e16045c0458025060600ec03a843f02663c6402385ff09c60c645ea87750a220c141604133887e1ccc1758f24815b06ac0eb408b804a00ec0458eef1dca3bb43998ee303c225c2045c08b004a0c0c01d8133069615940238395035a04ec05681531ea63c040c78caa82a706b409d877e815b3d0c77c80ad058d04ce045803b026605dc03a8153087e02fc44a415391a23cd2099cf47022f3cf4053c75d1eb501d603a8f3a81173c4c01d80250606022c1a580470ace0e5405340d982ae3d62053c1ad09ba0ca42c2854f0781022e01d8f0b1e1201ee78a87331e2501d67a287331eb100ee01280a30076029c7708075084e022c01c8931124a158c0478f271e5a3a1479885511e0e22cc03d841e8117028c2138ee107da3ccc045847303963bd40f484611e0d022e0518ee1022e16ec0518f331e6204748618ef480eb028c01280a71dc201d40458ef50a92028c10f408b811601d201acf07043200d406c81e504163cb203ac0a3014e3cbc0128ee107da3ccc08b80751dea155c08e846104d63cc40f490a5046a100c37e81331e5901d60538075022e028c7998f2f02a63cc414d82351d0a3cb413687e71b2d054e0518025014e3b8403a8f33022e08640518f2f1b2e002464f82291e5a153c46a411781463c1a03ac0a701463ccc79780251dc20fb408b8ef5035e01d479882351e5a3c1c230826b049e07a437e840302671f14244869680eb028c03a4117854e029c0518f331e4e155479780251dc23cc4783821911aa365a06ccf0704321b844a740a7822e23e408b8565227a24d40e880a7027600940db80d91db63bbc77588071b1d036605381b701b203de78084531eb5036601d8117036e074406c80c704aa021a06cc13b076e101483440a7836e00940e881170aca029c7768ee91dde3bac6c782030f7a197c2a788d5214e411c0ae826d01b20c32053c1b703a2045c01d80a71ea63d6c6d1854f0012107c6558711018e03da053c1170076029c0a9854506ee08c4089811b877642f2053c1170aca06dc10c817f109e429c0e8803b016a04cc053827b0235029e0e881b70432010c08b803b02a60f340ee8225014e36943e78d9e814f18140fc8715014e2042112cf590f9e3d420e8c1170da600ea07bc0f71d2104060518100836f045c01d81e1083506b61bf81d0822f00940d681b7022e08941538ee30ef63cf408c85670ee1089608b803b0ef6084208bc77b004a08d40db81ad022e3b8c79e82191b321b841a74117846a06dc01281ad044a045c2aa8f5b0432369437083bc81ef3d6c07b8f56848f07e41ba41b7836e00ea112c8d10075088e7848211823223420dbc77b1e1223442aa8f14835b00ec01281ad036e023c0db85bf0ede00a44688ee303e73bdc2298f3e836f06dc3bd817703e607fe1fb8ef683e707cc0598f011dfe364410c87cd04e21c3a0f9c4270e3506de76d842f1dc506b601d8f09085e3bc20cfc17711a1066611489790af905362b582e08077028c01d878481d300e41a64057867224ec0f9403b8ef603a401d814d12a2015c074803b0a9a046409d83af0912050c0a6829b023600942a7826d1dd21fe400385f8829b3c942a78f1e8077015c2df803b004a053476f8f251de6159c0cc829b1d060ebc2448f0504da091c268845b1c6506662df819d1e31053602b85bf0282015c43785bf0339045e77785551dc503a611a80578076015c0748f251de6153c2aa8f1f04c23c62074c057022e03a40a68f5b0a9e3d4a0a6c14302760464003884f0d8a030409d81190a9a09f4250839d10ee046a060c5f90a9e030472141439e2a153c78741339e96153c7a7411b836e))))) (q (q (q (ReplayFast.packedGroup 6 0x14400680331e0d01b60288f09006601b40288025008e07840068f331dea155c0d686f3058d01b60288f0900660034226405180a20034036806f853a3c9a036c00d00663c5c0b68e3500321e6a028c00d00a207cc019851708a63cca028c00d0ace0144793801d00de3cdc036811901160f9a037c00d1e4e007479f8f3b004e38dc31b818507ce018c3d583b91e7101b600e8bd502a2171c10b80271c6d014600680331e6601442a786d31e5901460068f2f20aa1cac02881991e59014600683db1b2d003601d802500a200343c08ee51e1613a47a4806d1e6a248c13886ef0dfe1c3c03d8ef90ace11cc0378f4680f706bc127406d92923d1c08e8ef912923d1c10c8565055e429c03683190612148c1ce8e3900fe0064057406d85e61372006c0510f02003402880251dde01b477787330b8a244c249876f0d3a3ba2036c025001a01440368eed1dc60d3401283131dd2153c3bf406d92923b8a006c051001a1e04036807b08e602141a5819e810b1d74083406d874e01b40538733061e02140d78f02810b159c13b81ec80b7155402d406d88e60d2c0bb88d101090036006878100a100360288303004a01b4055800d015a011c78485650a5a3c547788f130aae02d42d58091101e1a848848863028e06142eb8526815b07fc05680b309a62554244839d140a03da059c2a30b3604742fa40ad8aca04ec0ba85431e01003618180b3008e3c242b38f051e26003464d80ad016b050c2a140b38ace02cc79f8f3d087e08641cb87630f620fd42f9862f0c66410a059c567055a10ec2d940ad8b5624e2055c05100da252411c4077841a17aa03ad07f214e2534186406d80a201b403a80771e12159478a8ef11e26155c2a1407780ea014403681ff0da604ec3bf813b01663c0203ac05100da01d47848f1306520c4c0a140758ace014403680c1076210ec4ba406d88e625240f98f0880a300ec012806d00ea01447728f1b00723cd41d3804f00ee3d1c2a58f4302e63be47858219032901de77280391e6a0e9c78d832305f10146028802500ea0d32028c07500da00e40558051011e03f403b85590b4e0fcc7804077815a0e9c0148077017e152c79140ad815a02d40b98f0080a301d4028879680ef3d4c78f83f31ea1014605583a700a201d4067801100ed033e790840f1e4502d61d380bf028a3c8a028c0ab074e01b401c8075004a02d40c489db086a0fbc10683a70ac617ac853903515ba0d5c1a882f10aa20cac78f824b00a102d6244849501e60faa055c06d007201d478c803910dd01d6036803b004a01d477280391e6a013c05581731df200ec1e484dc80eb009403a80cf1db602d477680e506a63b8a072c313094e3ba2067c02500ea01b406780251dc6023c776843f017e1544774853d12e1033e2b1808f1dda10fc4bb8c970dae02e203ac0e5019e01b401c80751e1202d4468855900521d9c78040e580da00e403a8f09019e074c1e48f0e81b3156477840cf80da00e403a8f09016a25d421f81ed0e7641e478886df1b2502d6047806c80eb01d41d3806d007202d404780cf11a101d603a80b500da00e477b81af011e3cf421f8219076e17740fe8474819f15642d3840f1e0102d60368075019e023c46885510ac60f2405a8f52819f00e42b1808f01833cf405ac397050d01d60368075074e023c05a800900ed02d6654840f195501de6d0840f1b4501d6036803906cd01b601d802500da01d40608077004a0d3403b807500da033c042c0b5010a0a8a067c06d00ee01d40678f2502da0f0c00c8e42819f114c779816d0a5501de03a806d0076009403b80c19dca3d242298ef880ef01d4036802500ee05dc0608edb1dde3bac771826b074e124c1f880e4810b05dc29480b50d6e40d47818f3f035e0b1c1d3879f00e606141b28084818305dc07d80b588a61d7477b407780ea009403b89770142325a03bc07500ee02862b283810da601fc1b0813b073a12243a9407780da01d44058453078101d603b803b09d201dc03a8567004a028411480b51dbe3bbc7758ee9082a1ef42a7820508b20c7c06040b580ee01d42b3806d055a02d4067801100323572067c0191c6502d603b81ee81430ce403bc07503c2028403a8567004a01dc05a8ee91dde325c2a7800108b203065e580191c5902d603680a100ea159c156806d014201dc20b8123078202d42a785ee816b0f0482a872b016a0f6c43540b580322612050c07503c200ec03a8f49004a3b9403680771e86153c05a821701f202ba03bc6d300eb01b401d802500ea01dc79a8ee31e763cfc12480cf0ace066c31b8e371e32001c04ec01917a901de1d3807701820d744a840779e36248c510854b0a163d047a1836506da04440cd8ca280eb01b403a80a100ee3cfc04e80cf82323ce482a872b07b6366204ec567011601dc0128ee300ea01b42b38ca100022f541048217024217aa03bc2110ace01dc045c39108e2066c18080650b1a138414c867080ef01d41d3835d078101d6012803b00da01d42f185671dca2a945518f3512460e9c285814b0a52107c81584c909ce429c4078add079e11ac2e7844880eb170c861406d8076009403685e300ea01dc7858edd1e0a2a3c5458f111e2a3bc40d785570a52107c48f901b058e41fc407825f04ce072441186db0476088203bc075004a01dc045813b019e) (ReplayFast.packedGroup 6 0x16f40544029809600342a8854d069600a412e81bd04020a140d1825704f2011424a90871ea61a0428680690b3a16c41ce81a500fa276a049c09302a6004c0d9415381260d2c0a9801302ed054e0a98092822305f4115811080c7018c342850482a70bb42aa8013001a054c12e40938aaa0d2c0b28159001e024a0acc54d0aaa15441a5807502b236920b2c2190aa215541a580930016003c03a8e190dc23202049c00d1e0604640de89eb0125055e007815682c7008c00641599c3a37bc2328e19013e01ea0abc04b0931054e0cd881a82a311f443840a99e0210fc23e87090eb602a447341178832045a0a7c01717e505260058cba828f32bc0048da6828b2d640048b848287000c0b041418f82009209fcf1700963f9a099c0130f0504ae02580391df6156479b41299dea012c7e141218026003208dc1a9023504760fc8f628237155c067411783f604fc236410b83f20cd2083c00b190903f616f8e2c81f715b400f839481f3007407bc00517c903d6007864081e710f467d40e5887e256429980d794361d6c18c839d12960852067c0d70936033a06bc49b0d1a0032067c1150019032e02582828183003c00640bf8b76050205ac1fb0ca1024e23283c080c30b1403083770666024a04ac55110f101de853807680c312a408d4021a112108c063802107020d241e8832d012a0182059cd6900062ea2058c5570aa63862057cb8d000231d2056cc29000637c2055c28d05220c02053c00900062d82044c25b011102864c388d91bc1024e18082ff067e08c2048c2170591022e5bf801f16dd017e1bf882909f20c0421885190cda0d1c2d5805e810f124c4564085842e02c203acdcf0aaa370a039ccd10aaa3322037c1971fba153c7ef406d9a96005c616406b874e142c17880f480d314341cf81de80af085c02b406382ce14042824057855e110403a4051818e021a023c49f072500ee1bc8366806b0cf426a402f8206032a013c4691015009600a8ee480431094085401580420092006c00d005e009c00a89311a490056006802f002a345c01380251a2a00e412085510ac6027c69487711a31005600680251a2a00bc01c80150481009e006802f004e00d401d800d005e009c68c8035004a34540478056806b00940068d15005e00e41208d271a4a15446788d1911aa086401a4027808e00340138d2110be00ba023c025001a345401780390482059468b4015802a00d60478d28805f00340138d21006a345c0f8802e806b003435c800d1a56155c01780271a42009468a84271a3209ac83484d1006900be0068cf1005e345c0238d1f1a56014411483de80a300340138d210ace349c0128d151a4a153c32f841f20aa1cac68c80dd1a1233c40fc83970baa0b5c6944047801a34ac0178d17008e014468d807b07a901460068574808f15540068d27004a34540138d211a4a197c242872b1a3233c40fc88d50baa085c10c8409006b34240e58d28805f0034695800d1a4e155c68c826b0ba1009e00686b9001a009c017803500770f241ea4035804a003468a802700720904017856b1a4a154420f8035029e34a201ac02700d600ba013c02f004a003468a8567006a009c01d8d1f1a3210ec04f8d288077003469580270aaa00d40178567013e1c046944027801a009c68e4035801a1ae4006803b1a3e009401a830319e2349c20c8d2b00a234940d68163008e12240fc80d7012618ac8414051801a349c6788d2b0a9e168c39183db1a3100ee0068cf11a4e10642f24035801a34ac2c18d1f19e2349c20c85e0805f003435c800d006a00bc68e8cf10076023c694800900a100ee0068d17004a345401a803902ca090201ac025001a34540178d1d1a2e34ac01a803b1a3e15944a48d291a3210fc1898219099e10b4121403b801a345c6958557007501463b38c52807700340948d2a806b0034695802f1a3a349c67880351a3e02841ef4035801a345c2ab81b8805f0034013c01d03a90036013803b001a01a47944027804a009c00688a11dc1009e006802f004e1e046cb8f33006a014479387850012327c844838105a501462b384931e0e1e144a7809f1e6208641c686e11e5900d67998ef5006a3c9c2b28f07023a027c79840359dea155c0d784931e0e09ac08e824f1e621bfc37e85b70321009e0178781006601b400e81ef004e00cc00e803502321554031816e806b007409483d6804f00bc3c0801d041e0f5c1d9802708c206c2017c02f00de003401c80511e4e00d42a4406f801a014477a81af005e3cbc6cb87550832006471a860d0a910146061802f00720144036c00d0555014624680510aa21564017806d00de00744998d9e80df0074031406d80723bf42d3801d1de20c8c0b88bcd03863c0418c81a11df5014601780510ad60074047841f041e0e5c26a4051803a009c20f880f041e0ecc3f981b0805f0144006802f00da00ec228406d9e6600741e1402f80a201b403781bb010a3c0c00e8be1035e107c407891f0a521adc4c0802f1e9e01cc197839d07562102042c05100de06ec094406f80de01b400e83d680f71584045406f80da01bc00e88be80df01b4028806f0aaa124c292406f8ace123404585670aaa124c1ae841f20aa024c83e83a907420e5c3e285cd143a1474206841304ca200c1aa406d80a200347998555039d0146036800d00de)) (q (ReplayFast.packedGroup 6 0x106039806f014a011c2a68065008a09d4064804101b6056c29386170222066c01d40c9808e01bc031800d00e61534007803b08e2066c4f586e104ae18dc0d3821901920cdc376904120960382064c0191ce90106020818280cb034c031800d00de0294023803b08e2066c15b829900ca0e4405d407380c60034037873100e6018c006855502ad02e6052800f122d01ce00a806f014a03945f5406f80de011c281807301be0762039c063008e01bc28186d30e6901be031800d014a01bc2a7846500de153c031800d0026003c052854d008e00546dd8157006637bc6fe8381017202c4150839d0032384c244822f1ae501be031800d0016003c63e8063001a003c0098033008e15345ca8de91bee0e0405c80b100320a841ce8e0d0c4e35b2031c0e9008e02940de807300de27ac03185550511018e02381bd014a03a4039806f13d6032478440418a0a0aec020815b00c501ce0748103014a011c03981bd023227ac1b340638a4e18540314073808e03a40de80a50016003c03989eb0129040e02381bd002a02940b485550aa200a47778fa313d60522039c0e9014a01cc0238015014a05a41038555005232ea074c0170136011a072c55517e9025604a8e030aaa3862052c015014a23e402380a5007203a403c800d0f8200340528033014a00e4023854d001e03d45c28dad0702006403f82a10f72357a06fc6d3015207aa052c04702d2039402580df014904060048cb281cb011c00a807501b20f2409380090c81036600a834c80eb005403a81b50aa22402052cbd500522f3a040c55100523c3a03acee90aa23b8a023c04700ea012c05280d9014a011c0408074814b011c03a8039009602942ac8bd501bf012c06bc01700190296025803900863bda03ac075014a23940098075814a037c06b807481bf029409b80df0276003c0af40df8df6009a06bc00f02ed014600c801700a102c60e2838106c20c5c08940a581ca02c42ab80a5002600340718968814b039406f80b10aae011c06b85570152029206fc0df01cb05dc2ac85570529037e058855701be039479281eb001903962ab80df01ca1bec23240e58aae223206fc55712a5035e0ab8be0816304ec00780b0808f005406f85590aa6011c17b8beb1f1a039406b85590aa63e3419182f681af3e247c880d7087e040206bc54d2132035a080c01d1ef5035e00c8f8f1f223e247248101003a024c7bd8f6f10461f6420a80d682033e247248f8f1f223e2c302801d1eca08cc7bd8325043614d44708f6f057a1862072c5590aa63e3442f82f6808f037c2a985570a9a040402380e50216040c47c8bec8207040c0908e9501523a62090c8f9093e3dc2085c8f91f2d040e0818e990966134c15c410391f2233412840e597ea3e747d18e9d015221dc7bc83bf0241011e08080df0aa6155c1f68103008e3de47d181eb0da5011e06f85530202040c02380e51ee623b474d40e5919a042a023c0df0202040c02380e50217042c74a40e5893e00ba023c5531ee63a6c3c0804701ca3e82081c5530aae04ac46b80330aae040c4aa84d300320e742448135119a3a5c1178e20826b3e1c1178e4e82570bb45fa8bef176e23340f14101820203be07789868203040406f855302563dcc2a985571f4603944838fa081cb154c0198f81087e153426780e5196d04ae080803301be155c095893112923de47c383131f4d04ae08080df02163dd40198f6d0aae3de40478f771ec236ac139846c821715341bf822c8203037c2a985570a9a04ac0858135227a04047d2817b1ee90406080813591f23e8a080c5c511f22fd47bc81ad0201042e2a985571ee23e745f68f970ede1e041bf85bd1f320c0442a8f671f3610247ca82690c0a042c6d8412b91d2037c2ab877b17ea03be00b812081cb00246da40df97c6005c0608da681530dfc42a8100812710e41a0896509021dd2033c0151db50176024813100522344024802d001e017467a4049808600a478180671df2124c024905520f23bcc1e58d9080cf08dc014800d1b220dec77f88d5042e007c7174043809600a40218069150e0ac40068067011e3c0410c90690bee171c42e900d01be04f2034c56300d224d4025800d0402095c834800d002e00d203bc369003e3902034c04b069600340de81a3008a024c034820104ae158c29686490b3a0e74834902b092a3d1a034c04b001a080413c8563037a0a1412e85bd0d021434034859d0b620e740d2814d05aa185421a85fb00ee0c32049c04b001a09740cd820104ae41a405440438052010c03ec04b001a080412b8023011e41a47984043809600343108023025100a62aa80930052010c094804b02c5010e025800d0aa21554021807d00460f244a7407d80960034011825d027e066c2bc4043801a008c796402981261544014804b001a367c001801717b500a60148093009600342a6813500fa0974100819b01ca023c095896b009e24c4021812312ea105c1e680ef04320e5c30282330f6222942f88447103d04ae2ae852c81cb012c006825d0336076203ec0290126012c42f8ef88053024c025854d005201f40a8812b21320c8c77f8d911e0210640724151809600341a5825d037a08040cd81a304ae011424a9087009602a6047897480fb024c014804b001a01f412e82010336095c0a8832312e901f6025876f1b22) (ReplayFast.packedGroup 6 0x39f424a80c1003e1104716404f809e01ac4bb404f80b201ac22780e100b21064035802f06d6013c0068ee9040218c412b839902b1013e027807b192d01661a6806f00b20562037c06b007e15ac86f806f1dd901ce06f8d5e80d700fc017836b000a003c5c28019002e357c02184410285016601f802f06d61d740e38043003e357a01fc8b7003a1c74084403d814622dc01f8081007900fe3bd8063005e0dac03e90c304ba080414b81bd0ace16fc01f839d0b3a0aec17482c30502039c0418059015500fe853830d0b7e00f400f80fd088e05aa01ec02f06d6017c03e803f1b5600bc1b5805f008600f407080618b7604fa01ec02f06d600fc02f80430ace01f401e80d3017a050c49a87111eee3d8409081f903ce18b409c405f802e2e1400b800f179500fe01f804305da005c453403f805e01ac1b5403d82b2170409f402f80e600f401f8061002a23e40ac802f017e038408190410e56017c6da8e9b048e3daa02fc05f1aee36a43bb8d8e80bf01fc02f83451db901fe74a82471ec101ce01e856d007e018400a88f902b200bc25a8877025a05141ce80e100c6429c039830d086a100420480131ee602d46d54073802a00f447c8159014600bc7c08dad01123db201fc03f002a00f41a68055818e010201fc01500e500f601e803e805f00f4017803f804a00543e0402f802a03ac281802e807b0054049834d0ada005403c8005001e03d403f819307020eec1b0848900aa0bec1c08361007a00fc26d825b170901a60148d06800301a400041698e4a0e120b3c453019d059632b875482c31b8c3c2415588c2033a0a7c14b002e010a0a4c015116d0496135814902490516277800c823b0dec08e4135802a3b72094c26d024d047607280e080933bdc0248ef080eb04a441a8074822f00541b54111829633ba082c21901b504060fa811881f300547164099801e2612049c0790019024622084970181022632f811d02090156204811080a716fc0298dad02aa0c4421184251b5a0224080404f80aa00a40278065802e07ba02ac015069a013e0478055002a127c032836b01220b8c027859e8123015400a8065009e03e47b1405580ca013c047877b002a3b740128ee11dda363c3c081c301c201547734065809600a43188151009600a402780650046365a032c08f009600a4027806500463cc2032c04f0f02012c0328f2f003a0962032c2190241013e047877b002a127c032802900961e043188151009e02646cc8f3b1e7a10640fc8694809f0194014804b0c621dec3c08151011e013c00f80910b7236846d181350ece36740498122812302440048e410ece320a027c7810096013c049838480cb0054032893101c101960328015093e0dac047877b022e3d9c7cd810320821954725801f00f9045e00a849f06d601f40328015011e00140a2841900ea053a032c0150ef6023c24f836b00ca1e04049888480cb1e0407080650136045c391901d1dba00340128ee71dda115c21f883f0289045e3c088ff022e3e547b48f9f00fa044c06d813d04ae086c2448664822f1e0447f8103029641040218161000a045a0b0cf671f36001432a8bed0032392a08bc145022e053a0a2c017170902be03e836a80e701cc0a240a7814e02ba0afc21b0241042e220810a82bb033c426415b801e359a0accdbb001e3bba0a9c0cf1ec505460678ef080fb052c0214001800201f2034c00100d101560008054819f000406740bd800202f206ec00101b905360008542829700044684149800216020a1c001029504fe000819c827b0004353413b80020f8209cc00102b904560008114812f000404b4137800212f209ac001094904ae0008570820b0004082412980020cc2093c00109a1048600088d4823300042fb411380024142088c00120f9042e00088168207000482a40e980021af2072c001208d038e00090428163038c65c8db70696000c33e80b117e1038e0048db681c323fc77540df8002119a06dc0010fb9034e000841e80bf107402f40c98bf6180423d857708bd030600086a48173000439e40a58002171a035c00100d5026e000885c80eb00040bc406f80021dfa032c0010b45018e000852880bf07e43284047801a003c6824043818233ca014c04b001900060148007002a017c0218029005a000c0b0804700520014021800107923b7a023c029000a011c2aa80431ddd017e023855900860b2c0144047802a011c032804300be018c09c405f800201bc0bd805e80df00a4021808080cb011c0218029000601d2023c06300ca011a021c029000a00a4016800d0002010c07183bf037e1cd2021c06f0086011c2aa806f1b4902667c4804b1e6902560948f5e8087012c6cc85590086364a02fc001005200b4019878100bd020601688a680eb36bc2ac8da680e700b40a1406f800600a2000c029000a0002020c09b038a064c1c0809908950006020800100cb00a4016809b0019000600a80650aa601040148005000e0004039806f1ee501ce0208039027501be3558cb680cb00a40328005027501960208039005200140334063800a00a2020c0750082012c23a80810096011e8698028808300a4001809480530294014806f00c60034007809480530194020804702d200a42aa8063001a029448440418082019600a806f00c602e400640418082018c006806f0865))) (q (q (ReplayFast.packedGroup 6 0x10c0108053008a013c02880ca8043011401080430052014c003805d1a7e356469b8445012d01760298021000e1c64028c043022a014a021c053008a005400380ef0016001402e805100863d746578be300fa0182028c053001e00540108db48087014c02e800b002a0114021805f02b2062c13780d902960dac38e8051044e323202fc5c100ba0054022804311f2017a02ec053001e005402e4061844e0daa02ec0a31b59013e23780ce808b005c027402b800e04c2010c02b00220084041402b8042001c0a88134804300ac02280cf0042001c26f40458056008402280130ede001c2dd85bf1f6204147d940458056046c010877b04a500ae0158015004221a43bd8159002603fc078402b802a008400382f480430054022802101520dac0a7802a808b014c3bd8045019e00440078097022a09ac00f8d06808b00ac0108053000e2134054800700ba0932015c015004202240304021802a014c051804f005622dc0518021022a15ca015c08b009e0054029800700de00ac022408b809e0054029800700c20574037c0eb015d013e00a8053000e013c0ae80f680a70054003805300de3b74044c0190021020e00f800c80df2214003805382a20034027c01f00210116022804b06f619a4007800501e22e6a022c0070d1d00ae08a8130802300540084021800e0432008c04f002200840298039000e01ec015812707ca0112029c4b500f60512022cf030057085c09481db1cfd0086008802112e200ac47c81588057049400381468043008400b801111f20564006802b001e0d341bd80eb01da02c2015c0070635008600880a300560084453401180de01140518083009e36b40088f6d06f60384029815f1f0901be02280a3010601bc74b82691b5a004408e8f6c810701bc022804f0106012c0518005001e03cc0aa8dfc81070114051804180820032037c045000e028c7af80a3000e3bd402782170202370202fc13f06d50116022804f00be01bc03d800d0106005c5ee4083801a085c09080171705017e022834d06d6052c02f8042808b013c022802d000a2212022c005000e085c04180490006026c093803704d210d41fc80448107076c0958048809f022402780830165022600a80890106028c0154089800e022c0448e2e8117020c05f83630aca0efc43b80d505ba022c73281131c65022e04189290245022600384aa8107022c1bd8089009e0054041823f0cb603c473d40838112022c00a8017044e0034083800f0105022e00a85ed0112005c0068029002639a40b38d0c8113013c0038e531c5e0f8c0038227004d013e0448007002a0d2c255804e81130224007806f01161dec721408b903e03c2044c0151abe3574041c04b035235ca037c06f06f600540418013001e0d34044804b035237ba044c0cf1ec1020e006837b00c902060678edc80df0dec003823680d704cc7d74061800e028c0a98faa809f001c0248eda807b013c6b7400780d6001c0418061011200f411e406b80de00f4023837b00d6003c03f8cf880df007c037806b000a003c00b8b7e807b00f4035806f0e260064485403d80d60224040808b002600f4017408b811202040358103208207dc04180070b7e04fc0f3801304ae080467c408980d60014007808300de001c0448b7f002e0442044c019010601bc003814b0115020e035800500de028c0ad808100322e32040c00f00d501fe009806a80eb080412b80e280df01ac009802f014601bc00b807500f634e40b08007028604fc22385bf1f9d01d6017806f002e01ac03a807b842e046409780a480eb01ac0078007014633dc0a58dd280df01ac0078005005e07bc1bd8b9702064104046820e80d700bc006820104ae015400b801f024e06c202ac49b0019010600b8164800f001c049800700aa01ac42480c7008101ae02a87da8083089c0204055800e00bc0358055044e006406e809880ab001c0358055024501ae003801300b700bc00280dd001e2e2c00c8d64809f00645cb4007800e004c003804f06f6226a027c00700b601bc017800f1c0a38044008005009e35a202dc05b000e123c037802f000e012c035840903e2040c39580c5052a07dc159406b800e1cc421c889a80b7001c02d806b0026001a037c433000d01ae01780070096226c03d803a800f0034784820104ae001c1bd8d9901ca3cea003cf19005e003410082571e12049c003809d1c6d016e1bd80ba80b300bc0028b8f003a37c46ea81032082026c70080591ad2023410b84411c0a18441ac4059800a013e00c8b8e807f03ec12a403d817237b2017c015005e013c1a6878100b60562017c059009e00fc017836b007a010c00683a700d600145f9863500dd01ae2b3809f009d00f60358059009e171401f8303007a00bc1b580751dba159c3188201037a056400f8257092638b4220837301d241c477689130cee0834064407580d6016401f802f06d6007c2b38631040206f40ac825705be124c220848701d101ae027806b00df1e040ac405b80b200fc017805b06d501ae0358059009e00fc017836b008a159c03a806e80b7005c02d804280eb016401f802f06d6005c00c8043016e03f2037c8a7013e2fcc21f807480d700bc1b580590926013c0028045001a3b742b3809f003e09b477683731c59013e0278059807a0502027c04f00d600fc017836b001a) (ReplayFast.packedGroup 5 0x4061400b800200b400d87d68003001c01680010a76002c0008033001200b4389809b203a004c017804b0276042c366840906320bec1b2800f086611e46ef400b80020064107400180260004239803b002600bc0198009005a010402b800b002615b40078079072a00fc6334041807600cc00480d30dce004c017802d0002159c007804103ee044c12b8201030206143038059059e052c0344041800a003c017807b007900ee009802d0072001c01780d30e2200140078b911c1e00640468d6a8073004c23980008067001c00e8169006600b4009802f003a0b3c0ab403380660704016c001001a000c014c0230011000e0038013001a005c2b3808f0402007c04f82570006366c78580e51e89000e009802f0052000c78a8da51c860dc47ac4029802600bc00680791e12366471b83711e75000e24982d1002600bc006820104ae0da46ae8e3f103e2372000c0010cb20004009802f000600a4015c00f00f635c2014c0030002006419e4003805200240018001002600bc0068e9100f218c41008f3d1eb6095c24980768053058c019800105c61682001c001000e176a000c007000218240018013017200ba001c013005e086403a800c8003004c0178029017200340008017003e000c0388b9e8053004c017820f0052005c025800f003a33dc6ef80090e66159c0a684328053004c0068e8100f23c242b38631004608040de8f150012095c2498635087e22e40744001805e00340148d990002008c1008da50012095c08f4029805e00cc21d8008804f006c00c8c248043071c0d8401b80fe004e003839b0042004c00d80668043004c0b1401b8012004c0a88049001a364400b8145179a122400f80851c5d004e01380070736115425180090026052c00786ab1b85004e22a84a30012037c347801f095500461a6800f000a0044004801d1709004600880190e3900460078073000e1f02004c00702c200440098fb900120054167809480270524020811b02920104025845c8013002405680130696002435580a680270d2c05080098026002423f801b0022118a00dc02d00363cac08a806c803700e400d811b01ad006e7998137002e3542004c117002a1b947b68dad00121aac65940138036004c00a86e88027005c006801b0042004c00681151a85008600d801100d5006e00b800d0036008401580cd005100ae1c1800c805300447db836b1a920ed47f8402190aa0dfc2c8803a8023010440a8041001e00bc02085670022027c05c8dfa8023122c01780410042036c00282170082003c0088b8c804323c402040118032359a003c02100a6001c42680110032008401580528043)) (q (ReplayFast.packedGroup 4 0x3e40e3836a8027001c00d8003001a00140058017003e008c004808f0d56004c01083d6802700040678bd51c6e3cfc10b8441006e1c24880400b801a005c0914005800a058c004400581ae000400a8081000e00340028169006a007c10c843f01a606c402686c7101e1e3c34c80311705001600a8884800701940064001800a003401480010016004c24a8005001a005c001813d0069004e002800d002e0aa40098093000b004c017804b004e003c0168005003201ec6b94005801e004c017802d003a00242b38005004e02e40058001092e09b40898369007a006404f802a805b004c007802f0ace001401380b90002055c01a826d013e044c5cb402780aa003c009802f0096002c000820f1bbe006400e8d6301220022005c0070c12001c005801b801a005c0b4400b802600bc003800f00f61c9400c8d6a8003001c000801b00160ffc016400b801600cc004400b804e00b400580130036000402d4027804e00b401d801b0002397400c810e804f004c017802d0096006c0008027007200fc3ae888c807f018c83f8d47010e33e201cc001005a004c01780270076012c00d801f1cd220742f040278072006c000803b1cca00040168005004d00ee01c800b002600bc000802d0096006c02b82170882036c7f48feb05ca124c06880468067) (q (ReplayFast.packedGroup 1 0x26002800900d2007c6b94009800a012c0014007800a033c0004005802a0044001c0070006003400280150026009404780231dde0024005801f0d56) (ReplayFast.packedGroup 0 0x380050002000c0058097001e09ac08a80088017001c002807b0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31913 : (runProg 6 (evenMask 217) (s31913,get4 s31913 0) p31913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h67 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s31913 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4985,Z7798,(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6120,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6823,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3051 u115 115),(R Z7266 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z346,Z5415,Z346,Z346⟩,⟨(R Z1515 u89 89),(R Z6351 u82 82),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),(R Z6916 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3248 119),(R (R Z7400 u82 82) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z735,Z5734,Z735,Z735⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6524 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2435 112),(R Z7047 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3525,(R Z7510 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5868,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1957,(R Z6749 u74 74),Z1957,Z1957⟩,⟨(R Z2759 u50 50),(R Z7194 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3767,Z7600,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5189,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1383,(R Z6181 u74 74),Z1383,Z1383⟩,⟨Z2162,Z6841,Z2162,Z2162⟩,⟨Z3105,Z7294,Z3105,Z3105⟩⟩,⟨⟨Z472,Z5586,Z472,Z472⟩,⟨(R u96 Z1559 96),(R Z6372 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,(R Z6951 u82 82),Z2327,Z2327⟩,⟨Z3328,Z7424,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5757,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z6592,Z1828,Z1828⟩,⟨(R u112 Z2482 112),(R Z7088 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3613,(R Z7528 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z1143 u82 82),(R Z5974 u82 82),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1981,Z6766,Z1981,Z1981⟩,⟨Z2853,(R (R Z7212 u74 74) u82 82),Z2853,Z2853⟩,⟨Z3831,Z7625,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5311,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1424 32),(R Z6232 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2204,Z6866,Z2204,Z2204⟩,⟨Z3132,(R Z7318 u82 82),Z3132,Z3132⟩⟩,⟨⟨(R u67 Z558 67),Z5660,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1607 96),Z6402,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,Z6975,Z2345,Z2345⟩,⟨Z3424,Z7455,Z3424,Z3424⟩⟩,⟨⟨(R u67 Z968 67),Z5788,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1860,Z6668,Z1860,Z1860⟩,⟨Z2673,(R Z7125 u89 89),Z2673,Z2673⟩,⟨Z3652,(R Z7546 u82 82),Z3652,Z3652⟩⟩,⟨⟨Z1195,Z6020,Z1195,Z1195⟩,⟨(R u119 Z2020 119),Z6786,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2936 113),(R Z7229 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3868,Z7658,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5372,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1477,(R Z6294 u82 82),Z1477,Z1477⟩,⟨Z2238,Z6895,Z2238,Z2238⟩,⟨Z3166,Z7356,Z3166,Z3166⟩⟩,⟨⟨Z654,Z5695,Z654,Z654⟩,⟨(R u96 Z1653 96),Z6456,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z7006,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3467,(R Z7492 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z1038 u82 82),Z5847,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6722,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2714 113),(R Z7176 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3704,(R Z7578 u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u96 Z1247 96),Z6068,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),(R Z6805 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),(R Z7248 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3886,(R Z7720 u89 89),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5051,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6140,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2136,Z6828,Z2136,Z2136⟩,⟨Z3061,(R Z7271 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z366,Z5464,Z366,Z366⟩,⟨(R u32 Z1520 32),(R Z6356 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6930,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7404 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z742,Z5741,Z742,Z742⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6536,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z7054 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3555,(R (R Z7514 u82 82) u89 89),Z3555,Z3555⟩⟩,⟨⟨Z1101,Z5872,Z1101,Z1101⟩,⟨Z1962,(R (R Z6753 u74 74) u89 89),Z1962,Z1962⟩,⟨(R Z2782 u114 114),(R Z7199 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3774,Z7605,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5202,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1405,(R Z6188 u74 74),Z1405,Z1405⟩,⟨Z2176,Z6848,Z2176,Z2176⟩,⟨Z3113,Z7302,Z3113,Z3113⟩⟩,⟨⟨(R u2 Z479 2),Z5613,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1576 32),(R Z6377 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R Z6956 u82 82),Z2332,Z2332⟩,⟨Z3335,Z7431,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5771,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,Z6608,Z1844,Z1844⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7093 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3617,(R Z7532 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1149,Z5989,Z1149,Z1149⟩,⟨Z1992,Z6771,Z1992,Z1992⟩,⟨Z2866,(R (R Z7216 u74 74) u89 89),Z2866,Z2866⟩,⟨Z3852,(R Z7633 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5353,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1432 32),Z6244,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,Z6875,Z2212,Z2212⟩,⟨Z3144,Z7324,Z3144,Z3144⟩⟩,⟨⟨Z590,Z5668,Z590,Z590⟩,⟨(R u32 Z1636 32),Z6416,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R Z6984 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7468,Z3433,Z3433⟩⟩,⟨⟨Z990,Z5811,Z990,Z990⟩,⟨Z1870,Z6686,Z1870,Z1870⟩,⟨(R (R Z2678 u114 114) u115 115),Z7137,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3665,(R Z7551 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1212 32),Z6031,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6792,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,(R Z7233 u74 74),Z2959,Z2959⟩,⟨Z3872,Z7681,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z308,Z5380,Z308,Z308⟩,⟨Z1483,Z6312,Z1483,Z1483⟩,⟨(R u48 Z2243 48),(R Z6902 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3184,Z7361,Z3184,Z3184⟩⟩,⟨⟨(R Z668 u69 69),Z5700,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1657 96),Z6468,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z7017,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R Z7496 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z1042,Z5855,Z1042,Z1042⟩,⟨Z1929,Z6726,Z1929,Z1929⟩,⟨(R u113 Z2724 113),(R Z7180 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3716,(R Z7582 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6076,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6809,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R Z7252 u74 74),Z3009,Z3009⟩,⟨Z4846,Z7745,Z4846,Z4846⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5124,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1364,Z6164,Z1364,Z1364⟩,⟨Z2141,(R Z6832 u89 89),Z2141,Z2141⟩,⟨Z3080,(R Z7276 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z379,Z5496,Z379,Z379⟩,⟨(R u32 Z1532 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z6939,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7409 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z761,Z5745,Z761,Z761⟩,⟨(R u67 Z1798 67),Z6552,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2473 112),(R Z7071 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3561,(R (R Z7519 u82 82) u89 89),Z3561,Z3561⟩⟩,⟨⟨Z1114,Z5956,Z1114,Z1114⟩,⟨Z1969,(R Z6757 u74 74),Z1969,Z1969⟩,⟨(R u119 Z2823 119),(R (R Z7203 u74 74) u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3800,Z7610,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z5252,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R Z1409 u89 89),(R Z6200 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2185 u74 74),Z6853,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3120,(R (R Z7309 u82 82) u89 89),Z3120,Z3120⟩⟩,⟨⟨Z522,Z5645,Z522,Z522⟩,⟨(R u32 Z1580 32),(R Z6384 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,Z6961,Z2336,Z2336⟩,⟨Z3373,(R Z7437 u89 89),Z3373,Z3373⟩⟩,⟨⟨(R u2 Z900 2),Z5777,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1848,Z6628,Z1848,Z1848⟩,⟨Z2645,Z7100,Z2645,Z2645⟩,⟨Z3632,(R Z7537 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z1165,Z5995,Z1165,Z1165⟩,⟨Z2007,Z6777,Z2007,Z2007⟩,⟨(R u119 Z2873 119),(R Z7220 u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3857,Z7649,Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z261,Z5360,Z261,Z261⟩,⟨(R u96 Z1452 96),Z6264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R Z6884 u74 74),Z2223,Z2223⟩,⟨Z3152,Z7333,Z3152,Z3152⟩⟩,⟨⟨(R Z617 u74 74),Z5679,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1645 96),Z6427,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6991 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,Z7474,Z3445,Z3445⟩⟩,⟨⟨Z999,Z5816,Z999,Z999⟩,⟨(R (R Z1893 u5 5) u33 33),Z6712,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2687 49),Z7144,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3672,(R Z7558 u82 82),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1219 32),Z6040,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R Z6796 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7238 u74 74) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3876,(R Z7696 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5393,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1489,Z6328,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,Z7367,Z3207,Z3207⟩⟩,⟨⟨Z676,Z5706,Z676,Z676⟩,⟨(R u2 Z1725 2),Z6488,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2411 48),(R (R Z7039 u74 74) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R (R Z7501 u82 82) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R Z1064 u17 17),Z5859,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1934,(R Z6734 u82 82),Z1934,Z1934⟩,⟨Z2738,(R Z7186 u74 74),Z2738,Z2738⟩,⟨Z3756,Z7590,Z3756,Z3756⟩⟩,⟨⟨Z1312,Z6100,Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6815,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7257 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4900,Z7771,Z4900,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5146,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1375,(R Z6174 u74 74),Z1375,Z1375⟩,⟨Z2146,(R Z6837 u89 89),Z2146,Z2146⟩,⟨Z3099,(R Z7286 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z404,Z5506,Z404,Z404⟩,⟨(R u96 Z1548 96),(R Z6366 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,(R Z6947 u82 82),Z2315,Z2315⟩,⟨Z3320,Z7416,Z3320,Z3320⟩⟩,⟨⟨Z775,Z5749,Z775,Z775⟩,⟨Z1818,Z6572,Z1818,Z1818⟩,⟨(R u112 Z2478 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3589,(R Z7523 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1130,Z5965,Z1130,Z1130⟩,⟨Z1974,(R Z6762 u74 74),Z1974,Z1974⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7207 u74 74) u82 82),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3827,Z7615,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5274,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u32 Z1414 32),(R Z6208 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2192,Z6858,Z2192,Z2192⟩,⟨(R Z3127 u57 57),(R Z7313 u82 82),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5652,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R Z6397 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z6968,Z2341,Z2341⟩,⟨Z3393,(R Z7443 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5784,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z6648,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7118 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3645,(R Z7541 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u119 Z1187 119),Z6000,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2016,Z6781,Z2016,Z2016⟩,⟨(R u113 Z2924 113),(R Z7225 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3861,Z7653,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z287,Z5368,Z287,Z287⟩,⟨Z1471,Z6276,Z1471,Z1471⟩,⟨Z2229,Z6891,Z2229,Z2229⟩,⟨Z3156,(R Z7345 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z634,Z5687,Z634,Z634⟩,⟨(R u96 Z1649 96),Z6444,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),Z7000,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,Z7482,Z3452,Z3452⟩⟩,⟨⟨Z1025,Z5834,Z1025,Z1025⟩,⟨Z1899,Z6718,Z1899,Z1899⟩,⟨(R u49 Z2700 49),Z7166,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3697,(R Z7565 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u96 Z1236 96),Z6056,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6800 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),(R (R Z7242 u74 74) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3881,(R Z7702 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5410,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1507,Z6347,Z1507,Z1507⟩,⟨(R u112 Z2273 112),(R Z6910 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3223,Z7375,Z3223,Z3223⟩⟩,⟨⟨(R Z720 u74 74),Z5714,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1749,(R Z6504 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R Z7043 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3519,(R Z7505 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1070,Z5864,Z1070,Z1070⟩,⟨Z1953,Z6743,Z1953,Z1953⟩,⟨Z2754,(R Z7190 u74 74),Z2754,Z2754⟩,⟨Z3762,Z7596,Z3762,Z3762⟩⟩,⟨⟨Z1317,(R Z6113 u82 82),Z1317,Z1317⟩,⟨Z2112,Z6819,Z2112,Z2112⟩,⟨(R Z3046 u115 115),(R Z7262 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4937,Z7784,Z4937,Z4937⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4994,Z7810,(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1355 u82 82) u89 89),Z6124,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6824,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3052,(R Z7267 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z350 u69 69),Z5416,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1516,(R Z6352 u82 82),Z1516,Z1516⟩,⟨(R u112 Z2285 112),(R Z6918 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3251 119),(R Z7401 u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z736,Z5738,Z736,Z736⟩,⟨Z1765,(R Z6528 u89 89),Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z7048 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3536,(R Z7511 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5869,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1958,(R (R Z6750 u74 74) u82 82),Z1958,Z1958⟩,⟨Z2768,(R Z7195 u74 74),Z2768,Z2768⟩,⟨Z3769,Z7602,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5191,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1395,(R Z6182 u74 74),Z1395,Z1395⟩,⟨Z2164,Z6843,Z2164,Z2164⟩,⟨Z3107,Z7297,Z3107,Z3107⟩⟩,⟨⟨(R u2 Z473 2),Z5592,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1560 96),(R Z6373 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,(R Z6952 u82 82),Z2328,Z2328⟩,⟨Z3329,Z7425,Z3329,Z3329⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5759,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1832,Z6596,Z1832,Z1832⟩,⟨(R u112 Z2484 112),(R Z7089 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,(R Z7529 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1145,(R Z5976 u82 82),Z1145,Z1145⟩,⟨Z1984,(R Z6768 u89 89),Z1984,Z1984⟩,⟨(R Z2862 u55 55),(R (R Z7213 u74 74) u82 82),(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3842,Z7626,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5312,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u32 Z1425 32),(R Z6237 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,Z6867,Z2205,Z2205⟩,⟨Z3138,(R Z7319 u82 82),Z3138,Z3138⟩⟩,⟨⟨Z567,Z5661,Z567,Z567⟩,⟨(R u96 Z1608 96),Z6404,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2346,Z6980,Z2346,Z2346⟩,⟨Z3427,Z7456,Z3427,Z3427⟩⟩,⟨⟨(R u67 Z979 67),Z5803,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1865,Z6672,Z1865,Z1865⟩,⟨(R (R Z2675 u114 114) u115 115),Z7128,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3653,(R Z7547 u82 82),Z3653,Z3653⟩⟩,⟨⟨(R u32 Z1206 32),Z6024,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z6787,Z2021,Z2021⟩,⟨(R Z2942 u89 89),(R Z7230 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3869,Z7659,Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5374,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1478,Z6300,Z1478,Z1478⟩,⟨Z2239,Z6896,Z2239,Z2239⟩,⟨Z3167,Z7357,Z3167,Z3167⟩⟩,⟨⟨Z660,Z5697,Z660,Z660⟩,⟨(R u96 Z1654 96),Z6459,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z7007,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3488,(R Z7493 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z1039 u82 82),Z5849,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6723,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7177 u74 74) u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3706,(R Z7579 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z1255,Z6069,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z6806,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,(R Z7249 u74 74),Z2999,Z2999⟩,⟨Z4784,(R Z7726 u89 89),Z4784,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5053,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1359 u74 74) u82 82),Z6148,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2138,(R Z6829 u89 89),Z2138,Z2138⟩,⟨Z3075,(R Z7272 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z374,Z5479,Z374,Z374⟩,⟨(R u32 Z1521 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2300,(R Z6932 u82 82),Z2300,Z2300⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7405 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z747,Z5742,Z747,Z747⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6540,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z7055,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3557,(R (R Z7515 u82 82) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z1102,Z5914,Z1102,Z1102⟩,⟨Z1963,(R Z6754 u74 74),Z1963,Z1963⟩,⟨(R Z2783 u114 114),(R Z7200 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3793,Z7606,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5235,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1406,(R (R Z6190 u74 74) u89 89),Z1406,Z1406⟩,⟨Z2179,Z6849,Z2179,Z2179⟩,⟨Z3114,Z7306,Z3114,Z3114⟩⟩,⟨⟨Z512,Z5614,Z512,Z512⟩,⟨(R u32 Z1577 32),(R Z6379 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,(R Z6957 u82 82),Z2333,Z2333⟩,⟨Z3337,Z7433,Z3337,Z3337⟩⟩,⟨⟨Z894,Z5774,Z894,Z894⟩,⟨Z1845,Z6612,Z1845,Z1845⟩,⟨(R u113 Z2515 113),(R Z7094 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7533 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1151,Z5991,Z1151,Z1151⟩,⟨Z1995,Z6773,Z1995,Z1995⟩,⟨(R u119 Z2867 119),(R Z7217 u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3854,(R Z7634 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,Z5355,Z247,Z247⟩,⟨(R u96 Z1444 96),Z6248,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z6876,Z2214,Z2214⟩,⟨Z3145,Z7325,Z3145,Z3145⟩⟩,⟨⟨Z591,Z5669,Z591,Z591⟩,⟨(R u32 Z1642 32),Z6420,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6985 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,Z7469,Z3434,Z3434⟩⟩,⟨⟨Z992,Z5813,Z992,Z992⟩,⟨Z1871,Z6688,Z1871,Z1871⟩,⟨(R Z2680 u114 114),Z7139,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3666,(R Z7552 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u32 Z1215 32),Z6032,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z6793 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,(R Z7235 u74 74),Z2962,Z2962⟩,⟨Z3873,(R Z7689 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z309,Z5381,Z309,Z309⟩,⟨Z1484,Z6316,Z1484,Z1484⟩,⟨(R u48 Z2247 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3189,Z7362,Z3189,Z3189⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5702,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z6472,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z7020,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3501,(R Z7498 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z1044,Z5856,Z1044,Z1044⟩,⟨Z1930,Z6729,Z1930,Z1930⟩,⟨(R u113 Z2725 113),(R Z7181 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3719,(R Z7583 u89 89),Z3719,Z3719⟩⟩,⟨⟨Z1307,Z6080,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z6810,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z7254 u74 74),Z3018,Z3018⟩,⟨Z4848,Z7767,Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5132,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1369,Z6168,Z1369,Z1369⟩,⟨Z2142,(R Z6833 u89 89),Z2142,Z2142⟩,⟨Z3086,(R Z7277 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z380,Z5499,Z380,Z380⟩,⟨(R u32 Z1534 32),(R Z6362 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z6940,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7410 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z772,Z5746,Z772,Z772⟩,⟨(R u67 Z1800 67),Z6560,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2474 112),Z7076,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3563,(R (R Z7520 u82 82) u89 89),Z3563,Z3563⟩⟩,⟨⟨Z1124,Z5960,Z1124,Z1124⟩,⟨Z1970,(R Z6758 u74 74),Z1970,Z1970⟩,⟨(R u119 Z2833 119),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3810,Z7611,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z158,Z5255,Z158,Z158⟩,⟨(R Z1410 u89 89),(R Z6201 u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2188 u74 74),Z6854,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3121,(R Z7310 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z531,Z5646,Z531,Z531⟩,⟨(R u32 Z1582 32),(R Z6392 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6962,Z2338,Z2338⟩,⟨Z3384,(R Z7438 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5778,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1852,Z6632,Z1852,Z1852⟩,⟨Z2646,Z7104,Z2646,Z2646⟩,⟨Z3639,(R Z7538 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R Z1172 u55 55),Z5996,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u119 Z2009 119),Z6778,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2876 119),(R Z7221 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3858,Z7650,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z262,Z5361,Z262,Z262⟩,⟨(R u96 Z1457 96),Z6268,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,(R Z6887 u82 82),Z2226,Z2226⟩,⟨Z3153,Z7335,Z3153,Z3153⟩⟩,⟨⟨Z618,Z5681,Z618,Z618⟩,⟨(R u96 Z1646 96),Z6428,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6993,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3446,Z7476,Z3446,Z3446⟩⟩,⟨⟨Z1005,Z5825,Z1005,Z1005⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6714 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2688 49),Z7147,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3675,(R Z7559 u82 82),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1221 32),(R Z6046 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6797 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7239 u74 74) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3877,(R Z7697 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5394,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1490,Z6332,Z1490,Z1490⟩,⟨(R u48 Z2259 48),(R Z6907 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3208,Z7368,Z3208,Z3208⟩⟩,⟨⟨Z694,Z5707,Z694,Z694⟩,⟨(R u2 Z1727 2),Z6492,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2428 112),(R Z7040 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3509,(R Z7502 u82 82),Z3509,Z3509⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5860,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1943,Z6736,Z1943,Z1943⟩,⟨Z2748,(R Z7187 u74 74),Z2748,Z2748⟩,⟨Z3758,Z7592,Z3758,Z3758⟩⟩,⟨⟨Z1314,(R Z6102 u74 74),Z1314,Z1314⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6816,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7258 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4903,Z7773,Z4903,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5179,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1376,(R Z6176 u74 74),Z1376,Z1376⟩,⟨Z2155,(R Z6838 u89 89),Z2155,Z2155⟩,⟨Z3101,(R Z7291 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z405,Z5507,Z405,Z405⟩,⟨(R u96 Z1549 96),(R Z6367 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2318,(R (R Z6948 u82 82) u89 89),Z2318,Z2318⟩,⟨Z3322,Z7418,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5750,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1820,Z6576,Z1820,Z1820⟩,⟨(R u112 Z2479 112),(R Z7085 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3591,(R Z7524 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z1131,Z5967,Z1131,Z1131⟩,⟨Z1976,(R Z6763 u74 74),Z1976,Z1976⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7208 u74 74) u82 82),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3828,Z7616,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5303,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u32 Z1418 32),(R Z6212 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2197,Z6860,Z2197,Z2197⟩,⟨(R Z3128 u57 57),(R Z7314 u82 82),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5653,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R Z6398 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z6970,Z2342,Z2342⟩,⟨Z3394,Z7444,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5785,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1857,Z6652,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7119 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3647,(R Z7543 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u119 Z1189 119),Z6004,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2017 119),(R Z6782 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2927 113),(R Z7226 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3862,Z7654,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z289,Z5369,Z289,Z289⟩,⟨Z1472,Z6284,Z1472,Z1472⟩,⟨Z2231,Z6892,Z2231,Z2231⟩,⟨Z3157,Z7353,Z3157,Z3157⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5692,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),Z6448,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z7001,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,(R Z7489 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z1035,Z5836,Z1035,Z1035⟩,⟨(R Z1918 u97 97),Z6719,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7173 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3699,(R Z7566 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u96 Z1238 96),(R Z6060 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6801 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R (R Z7243 u74 74) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3882,(R Z7703 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5411,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1512,Z6348,Z1512,Z1512⟩,⟨(R u112 Z2274 112),(R Z6911 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3224,Z7376,Z3224,Z3224⟩⟩,⟨⟨Z721,Z5715,Z721,Z721⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6508 u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2432 112),(R Z7044 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3521,(R Z7506 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z1077,Z5865,Z1077,Z1077⟩,⟨Z1954,Z6745,Z1954,Z1954⟩,⟨(R Z2755 u50 50),(R (R Z7191 u74 74) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3763,Z7597,Z3763,Z3763⟩⟩,⟨⟨Z1327,(R Z6114 u82 82),Z1327,Z1327⟩,⟨Z2115,Z6820,Z2115,Z2115⟩,⟨(R Z3047 u115 115),(R Z7263 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4940,Z7785,Z4940,Z4940⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5001,Z7815,(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6128 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6826,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3054,(R Z7269 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z353,Z5417,Z353,Z353⟩,⟨(R Z1517 u89 89),(R Z6353 u82 82),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2286 112),Z6919,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,(R Z7402 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z737,Z5739,Z737,Z737⟩,⟨Z1770,(R Z6532 u89 89),Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z7050 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3540,(R (R Z7512 u82 82) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z1095,Z5870,Z1095,Z1095⟩,⟨Z1959,(R Z6751 u74 74),Z1959,Z1959⟩,⟨Z2780,(R Z7196 u74 74),Z2780,Z2780⟩,⟨Z3771,Z7603,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5193,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1396,(R Z6185 u74 74),Z1396,Z1396⟩,⟨Z2167,Z6845,Z2167,Z2167⟩,⟨Z3108,Z7298,Z3108,Z3108⟩⟩,⟨⟨(R u2 Z474 2),Z5595,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1573 32),(R Z6375 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,(R Z6953 u82 82),Z2329,Z2329⟩,⟨Z3331,Z7428,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5764,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,Z6600,Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z7090 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,(R Z7530 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R Z1147 u82 82),Z5980,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1988,Z6769,Z1988,Z1988⟩,⟨(R Z2864 u55 55),(R (R Z7214 u74 74) u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3847,Z7631,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z186,Z5313,Z186,Z186⟩,⟨(R u32 Z1426 32),(R Z6238 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,Z6869,Z2208,Z2208⟩,⟨Z3141,Z7322,Z3141,Z3141⟩⟩,⟨⟨Z574,Z5662,Z574,Z574⟩,⟨(R u32 Z1628 32),(R Z6408 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2347,(R Z6982 u89 89),Z2347,Z2347⟩,⟨Z3428,Z7458,Z3428,Z3428⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5805,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1866,Z6680,Z1866,Z1866⟩,⟨(R (R Z2676 u114 114) u115 115),Z7130,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3656,(R Z7549 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1209 32),Z6028,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2022 119),Z6788,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2946,(R Z7231 u74 74),Z2946,Z2946⟩,⟨Z3870,Z7668,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5376,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1479,Z6304,Z1479,Z1479⟩,⟨Z2240,Z6899,Z2240,Z2240⟩,⟨Z3181,Z7359,Z3181,Z3181⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5698,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6460,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z7009,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3489,(R Z7494 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z1040,Z5852,Z1040,Z1040⟩,⟨Z1924,Z6724,Z1924,Z1924⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7178 u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3708,(R Z7580 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6071,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6807 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R Z7250 u74 74),Z3005,Z3005⟩,⟨Z4793,Z7733,Z4793,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5056,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1360,Z6152,Z1360,Z1360⟩,⟨Z2139,(R Z6830 u89 89),Z2139,Z2139⟩,⟨Z3077,(R Z7273 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z377,Z5480,Z377,Z377⟩,⟨(R u32 Z1523 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2306,Z6933,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7406 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z748,Z5743,Z748,Z748⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6544,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z7058,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3559,(R (R Z7516 u82 82) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1104,Z5922,Z1104,Z1104⟩,⟨Z1967,(R Z6755 u74 74),Z1967,Z1967⟩,⟨(R Z2785 u114 114),(R Z7201 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3794,Z7607,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,Z5241,Z141,Z141⟩,⟨(R Z1407 u89 89),(R Z6194 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2183,Z6850,Z2183,Z2183⟩,⟨Z3115,(R Z7307 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z518,Z5624,Z518,Z518⟩,⟨(R u32 Z1578 32),(R Z6380 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,(R Z6958 u82 82),Z2334,Z2334⟩,⟨Z3339,(R Z7434 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u2 Z895 2),Z5775,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1846,Z6620,Z1846,Z1846⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7098,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3619,(R Z7534 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1159,Z5992,Z1159,Z1159⟩,⟨(R Z2002 u55 55),Z6774,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2869 119),(R Z7218 u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3855,(R Z7638 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5357,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1446 96),(R Z6252 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z6877,Z2217,Z2217⟩,⟨Z3147,Z7326,Z3147,Z3147⟩⟩,⟨⟨(R Z614 u74 74),Z5671,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1643 96),Z6424,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),(R Z6987 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,Z7471,Z3436,Z3436⟩⟩,⟨⟨Z993,Z5814,Z993,Z993⟩,⟨Z1873,Z6704,Z1873,Z1873⟩,⟨Z2681,Z7140,Z2681,Z2681⟩,⟨Z3668,(R Z7555 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1216 32),(R Z6034 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),(R Z6794 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R Z7236 u74 74),Z2965,Z2965⟩,⟨Z3874,(R Z7692 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z320,Z5389,Z320,Z320⟩,⟨Z1485,Z6320,Z1485,Z1485⟩,⟨(R u48 Z2248 48),(R Z6904 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3192,Z7364,Z3192,Z3192⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5704,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z7029,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,(R Z7499 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z1057,Z5857,Z1057,Z1057⟩,⟨Z1931,Z6730,Z1931,Z1931⟩,⟨(R u113 Z2726 113),(R Z7183 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3735,Z7588,Z3735,Z3735⟩⟩,⟨⟨Z1309,Z6084,Z1309,Z1309⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7255 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4865,Z7768,Z4865,Z4865⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z61 2),Z5135,(R u2 Z61 2),(R u2 Z61 2)⟩,⟨Z1373,(R Z6170 u74 74),Z1373,Z1373⟩,⟨Z2144,(R Z6834 u89 89),Z2144,Z2144⟩,⟨Z3087,(R Z7280 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z383,Z5503,Z383,Z383⟩,⟨(R u32 Z1535 32),(R Z6364 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z6943,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7413,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z773,Z5747,Z773,Z773⟩,⟨(R u67 Z1809 67),Z6564,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2475 112),(R Z7082 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,(R (R Z7521 u82 82) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1125,(R Z5962 u74 74),Z1125,Z1125⟩,⟨Z1971,(R Z6759 u74 74),Z1971,Z1971⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7205 u74 74) u82 82),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3813,Z7612,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z159,Z5257,Z159,Z159⟩,⟨Z1411,(R Z6202 u74 74),Z1411,Z1411⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,⟨Z3125,(R Z7311 u82 82),Z3125,Z3125⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5647,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6395 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6964,Z2339,Z2339⟩,⟨Z3385,(R Z7439 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z936,Z5781,Z936,Z936⟩,⟨Z1853,Z6636,Z1853,Z1853⟩,⟨Z2647,Z7110,Z2647,Z2647⟩,⟨Z3642,(R Z7539 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R Z1173 u55 55),Z5997,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2010,(R Z6779 u82 82),Z2010,Z2010⟩,⟨Z2892,(R Z7222 u74 74),Z2892,Z2892⟩,⟨Z3859,Z7651,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,Z5362,Z267,Z267⟩,⟨(R u96 Z1458 96),Z6270,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,Z6889,Z2227,Z2227⟩,⟨Z3154,(R Z7343 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z621,Z5683,Z621,Z621⟩,⟨(R u96 Z1647 96),Z6432,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),Z6994,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3447,Z7478,Z3447,Z3447⟩⟩,⟨⟨Z1014,Z5827,Z1014,Z1014⟩,⟨(R (R Z1896 u5 5) u33 33),Z6715,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),Z7150,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3677,(R Z7560 u82 82),Z3677,Z3677⟩⟩,⟨⟨(R u96 Z1229 96),(R Z6048 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z6798 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7240 u74 74) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3879,(R Z7699 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5404,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1500,Z6344,Z1500,Z1500⟩,⟨(R u48 Z2261 48),(R Z6908 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,Z7371,Z3210,Z3210⟩⟩,⟨⟨Z695,Z5712,Z695,Z695⟩,⟨(R u2 Z1730 2),(R Z6496 u89 89),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2429 112),(R Z7041 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,(R Z7503 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5862,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1950,Z6738,Z1950,Z1950⟩,⟨Z2749,(R (R Z7188 u74 74) u82 82),Z2749,Z2749⟩,⟨Z3759,Z7594,Z3759,Z3759⟩⟩,⟨⟨Z1315,(R Z6104 u74 74),Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6817,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R Z7259 u74 74),Z3026,Z3026⟩,⟨Z4921,Z7774,Z4921,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5183,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1378,(R (R Z6177 u74 74) u82 82),Z1378,Z1378⟩,⟨Z2156,Z6839,Z2156,Z2156⟩,⟨Z3103,(R Z7292 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u2 Z470 2),Z5508,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1556 96),(R Z6368 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,(R Z6949 u82 82),Z2319,Z2319⟩,⟨Z3324,Z7422,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1821,Z6580,Z1821,Z1821⟩,⟨(R u112 Z2480 112),(R Z7086 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3595,(R Z7525 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z1141,Z5968,Z1141,Z1141⟩,⟨Z1977,Z6764,Z1977,Z1977⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7209 u74 74) u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3829,Z7617,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5307,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1419 32),(R Z6216 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,Z6861,Z2201,Z2201⟩,⟨(R Z3130 u57 57),(R Z7315 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u67 Z543 67),Z5657,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1603 96),(R Z6399 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z6973,Z2343,Z2343⟩,⟨Z3395,Z7446,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5786,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z6656,Z1858,Z1858⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7122 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3649,(R Z7544 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u119 Z1190 119),Z6008,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2018,Z6783,Z2018,Z2018⟩,⟨(R u113 Z2930 113),(R (R Z7227 u74 74) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3863,Z7655,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z293,Z5370,Z293,Z293⟩,⟨Z1473,Z6288,Z1473,Z1473⟩,⟨Z2236,Z6893,Z2236,Z2236⟩,⟨Z3158,Z7354,Z3158,Z3158⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5693,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),(R Z6450 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z7003,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,(R (R Z7490 u82 82) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z1036 u82 82),Z5837,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6720 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z7174 u74 74) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3701,Z7568,Z3701,Z3701⟩⟩,⟨⟨(R u96 Z1241 96),Z6065,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6803 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),(R (R Z7246 u74 74) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3884,(R Z7707 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5413,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R Z1513 u89 89),(R Z6349 u82 82),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2275 112),(R Z6912 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3235 u55 55),(R Z7398 u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z723 u74 74),Z5716,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6512 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2433 112),(R Z7045 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3522,(R Z7507 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5866,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1955,Z6747,Z1955,Z1955⟩,⟨(R Z2756 u50 50),(R Z7192 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3764,Z7598,Z3764,Z3764⟩⟩,⟨⟨Z1330,(R Z6115 u82 82),Z1330,Z1330⟩,⟨Z2121,Z6821,Z2121,Z2121⟩,⟨(R Z3049 u115 115),(R Z7264 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4946,Z7789,Z4946,Z4946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5028,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z6136,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6827,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3060,(R Z7270 u74 74),Z3060,Z3060⟩⟩,⟨⟨Z354,Z5453,Z354,Z354⟩,⟨(R Z1518 u89 89),(R Z6355 u82 82),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2287 112),Z6925,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R Z7403 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z739,Z5740,Z739,Z739⟩,⟨(R (R Z1787 u3 3) u33 33),Z6533,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2456 48),(R Z7052 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3553,(R (R Z7513 u82 82) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1099,Z5871,Z1099,Z1099⟩,⟨Z1960,(R Z6752 u74 74),Z1960,Z1960⟩,⟨(R Z2781 u114 114),(R Z7197 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3773,Z7604,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5196,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1404,(R Z6186 u74 74),Z1404,Z1404⟩,⟨Z2170,Z6846,Z2170,Z2170⟩,⟨Z3109,Z7301,Z3109,Z3109⟩⟩,⟨⟨(R u2 Z477 2),Z5597,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1574 32),(R Z6376 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,(R Z6954 u82 82),Z2330,Z2330⟩,⟨Z3333,Z7429,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5765,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1840,Z6604,Z1840,Z1840⟩,⟨(R u112 Z2487 112),(R Z7092 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R Z7531 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1148,(R Z5988 u89 89),Z1148,Z1148⟩,⟨Z1990,Z6770,Z1990,Z1990⟩,⟨(R Z2865 u55 55),(R Z7215 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3848,Z7632,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z187,Z5349,Z187,Z187⟩,⟨(R u32 Z1431 32),(R Z6240 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6873,Z2209,Z2209⟩,⟨Z3143,Z7323,Z3143,Z3143⟩⟩,⟨⟨Z588,Z5666,Z588,Z588⟩,⟨(R u32 Z1633 32),Z6412,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R Z6983 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3430,Z7460,Z3430,Z3430⟩⟩,⟨⟨Z989,Z5807,Z989,Z989⟩,⟨Z1869,Z6684,Z1869,Z1869⟩,⟨(R (R Z2677 u114 114) u115 115),Z7136,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3663,(R Z7550 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u32 Z1210 32),Z6029,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,Z6790,Z2025,Z2025⟩,⟨Z2958,(R Z7232 u74 74),Z2958,Z2958⟩,⟨Z3871,Z7671,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z300,Z5378,Z300,Z300⟩,⟨Z1481,(R Z6308 u89 89),Z1481,Z1481⟩,⟨Z2241,(R Z6901 u74 74),Z2241,Z2241⟩,⟨Z3182,Z7360,Z3182,Z3182⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5699,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z6464,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z7014,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3496,(R Z7495 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z1041 u82 82),Z5853,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1927,Z6725,Z1927,Z1927⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7179 u74 74),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3710,(R Z7581 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6072,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z6808,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R Z7251 u74 74),Z3006,Z3006⟩,⟨Z4843,Z7740,Z4843,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5096,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1363,Z6160,Z1363,Z1363⟩,⟨Z2140,(R Z6831 u89 89),Z2140,Z2140⟩,⟨Z3078,(R Z7275 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z378,Z5488,Z378,Z378⟩,⟨(R u32 Z1530 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2307,(R Z6935 u89 89),Z2307,Z2307⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7408 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z749,Z5744,Z749,Z749⟩,⟨Z1796,Z6548,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R Z7068 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3560,(R (R Z7517 u82 82) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z1105,Z5934,Z1105,Z1105⟩,⟨Z1968,(R Z6756 u74 74),Z1968,Z1968⟩,⟨(R Z2786 u114 114),(R (R Z7202 u74 74) u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3799,Z7609,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5250,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R Z1408 u89 89),(R Z6198 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2184 u74 74),Z6851,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3119,(R Z7308 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z519,Z5644,Z519,Z519⟩,⟨(R u32 Z1579 32),(R Z6382 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z6959,Z2335,Z2335⟩,⟨Z3341,(R Z7435 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u2 Z897 2),Z5776,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1847,Z6624,Z1847,Z1847⟩,⟨Z2628,Z7099,Z2628,Z2628⟩,⟨Z3620,(R Z7536 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1160,Z5993,Z1160,Z1160⟩,⟨(R u119 Z2006 119),Z6776,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2872 119),(R Z7219 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3856,Z7643,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5359,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1450 96),Z6260,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z6882,Z2218,Z2218⟩,⟨Z3151,Z7331,Z3151,Z3151⟩⟩,⟨⟨Z616,Z5674,Z616,Z616⟩,⟨(R u96 Z1644 96),Z6425,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R Z6990 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7473,Z3437,Z3437⟩⟩,⟨⟨Z996,Z5815,Z996,Z996⟩,⟨Z1885,Z6708,Z1885,Z1885⟩,⟨(R u49 Z2686 49),Z7142,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3670,(R Z7556 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1218 32),(R Z6036 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7237 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3875,(R Z7695 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5391,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1486,Z6324,Z1486,Z1486⟩,⟨(R u48 Z2253 48),(R Z6905 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3206,Z7365,Z3206,Z3206⟩⟩,⟨⟨Z671,Z5705,Z671,Z671⟩,⟨Z1723,Z6484,Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R Z7037 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3505,(R Z7500 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5858,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1932,(R Z6731 u74 74),Z1932,Z1932⟩,⟨Z2734,(R Z7185 u74 74),Z2734,Z2734⟩,⟨Z3741,Z7589,Z3741,Z3741⟩⟩,⟨⟨Z1311,Z6092,Z1311,Z1311⟩,⟨(R (R Z2105 u9 9) u33 33),Z6813,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7256 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4875,Z7770,Z4875,Z4875⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5137,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1374,(R Z6172 u74 74),Z1374,Z1374⟩,⟨Z2145,(R Z6836 u89 89),Z2145,Z2145⟩,⟨Z3093,(R Z7281 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z403,Z5505,Z403,Z403⟩,⟨(R u96 Z1547 96),(R Z6365 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,(R Z6946 u82 82),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7414,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z5748,Z774,Z774⟩,⟨(R (R Z1812 u97 97) u115 115),Z6568,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R Z7083 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,(R Z7522 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z1129,(R Z5964 u74 74),Z1129,Z1129⟩,⟨Z1972,(R Z6761 u74 74),Z1972,Z1972⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7206 u74 74) u82 82),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z161,Z5266,Z161,Z161⟩,⟨(R Z1412 u89 89),(R Z6203 u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2191,Z6857,Z2191,Z2191⟩,⟨(R Z3126 u57 57),(R Z7312 u82 82),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5649,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6396 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z6966,Z2340,Z2340⟩,⟨Z3388,(R Z7441 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z941,Z5782,Z941,Z941⟩,⟨Z1854,Z6644,Z1854,Z1854⟩,⟨Z2648,Z7113,Z2648,Z2648⟩,⟨Z3644,(R Z7540 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u119 Z1178 119),Z5999,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2015 119),Z6780,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2921 113),(R Z7224 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3860,Z7652,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5363,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1466,Z6272,Z1466,Z1466⟩,⟨Z2228,(R Z6890 u89 89),Z2228,Z2228⟩,⟨Z3155,(R Z7344 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z622,Z5684,Z622,Z622⟩,⟨(R u96 Z1648 96),Z6440,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z6999,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,Z7480,Z3451,Z3451⟩⟩,⟨⟨Z1015,Z5832,Z1015,Z1015⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6717 u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),Z7165,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3680,(R Z7564 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z1235 96),Z6052,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z6799 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2973,(R (R Z7241 u74 74) u89 89),Z2973,Z2973⟩,⟨Z3880,(R Z7700 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5405,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1501,Z6345,Z1501,Z1501⟩,⟨(R u112 Z2269 112),(R Z6909 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z7374,Z3211,Z3211⟩⟩,⟨⟨Z697,Z5713,Z697,Z697⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6500 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3514,(R Z7504 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5863,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1951,Z6741,Z1951,Z1951⟩,⟨Z2750,(R Z7189 u74 74),Z2750,Z2750⟩,⟨Z3760,Z7595,Z3760,Z3760⟩⟩,⟨⟨Z1316,Z6108,Z1316,Z1316⟩,⟨Z2110,(R Z6818 u89 89),Z2110,Z2110⟩,⟨Z3041,(R Z7260 u74 74),Z3041,Z3041⟩,⟨Z4924,Z7782,Z4924,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5187,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1380,(R (R Z6178 u74 74) u82 82),Z1380,Z1380⟩,⟨Z2159,Z6840,Z2159,Z2159⟩,⟨Z3104,(R Z7293 u82 82),Z3104,Z3104⟩⟩,⟨⟨Z471,Z5583,Z471,Z471⟩,⟨(R u96 Z1558 96),(R Z6370 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,(R Z6950 u82 82),Z2326,Z2326⟩,⟨Z3326,(R Z7423 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5752,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z6584,Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z7087 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3596,(R Z7526 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R Z1142 u82 82),Z5972,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1978,(R Z6765 u82 82),Z1978,Z1978⟩,⟨Z2840,(R (R Z7210 u74 74) u82 82),Z2840,Z2840⟩,⟨Z3830,Z7621,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5309,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u32 Z1420 32),(R Z6224 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6864,Z2203,Z2203⟩,⟨(R Z3131 u57 57),(R Z7317 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u67 Z556 67),Z5658,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1606 96),(R Z6400 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,Z6974,Z2344,Z2344⟩,⟨Z3397,Z7452,Z3397,Z3397⟩⟩,⟨⟨Z967,Z5787,Z967,Z967⟩,⟨Z1859,Z6664,Z1859,Z1859⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7123 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3651,(R Z7545 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u119 Z1193 119),Z6012,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2019 119),Z6784,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2933 113),(R Z7228 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3866,Z7657,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5371,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1475,Z6292,Z1475,Z1475⟩,⟨Z2237,Z6894,Z2237,Z2237⟩,⟨Z3163,Z7355,Z3163,Z3163⟩⟩,⟨⟨Z647,Z5694,Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z6452 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z7004,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,(R Z7491 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z1037 u82 82),Z5839,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6721,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R Z7175 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3703,Z7569,Z3703,Z3703⟩⟩,⟨⟨(R u96 Z1242 96),Z6067,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6804 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),(R (R Z7247 u74 74) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3885,(R Z7711 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5414,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R Z1514 u89 89),(R Z6350 u82 82),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2279 112),(R Z6915 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3236 u55 55),(R Z7399 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z724,Z5722,Z724,Z724⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6516 u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7046 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3524,(R Z7509 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5867,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1956,(R Z6748 u74 74),Z1956,Z1956⟩,⟨(R Z2757 u50 50),(R Z7193 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3765,Z7599,Z3765,Z3765⟩⟩,⟨⟨Z1333,(R Z6116 u82 82),Z1333,Z1333⟩,⟨(R Z2130 u97 97),Z6822,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3050 u115 115),(R Z7265 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4979,Z7794,Z4979,Z4979⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31913 ok31913)
